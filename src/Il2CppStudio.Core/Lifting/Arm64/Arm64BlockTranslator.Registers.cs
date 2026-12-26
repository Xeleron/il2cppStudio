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
    private Expr GetReg(in Arm64RegisterOperand rop)
    {
        if (rop.IsZeroRegister) return new ConstExpr(0, rop.Value.Kind == Arm64RegisterKind.W ? ValueKind.I4 : ValueKind.I8);
        return NarrowIfW(rop, GetRegRaw(Arm64Lifter.RegKey(rop)));
    }

    private Expr GetRegRaw(int key)
    {
        if (key < 0) return new ConstExpr(0, ValueKind.I8);
        if (_regs.TryGetValue(key, out var e)) return e;
        return new NativeExpr(key >= 32 ? $"v{key - 32}" : $"x{key}");
    }

    private Expr NarrowIfW(in Arm64RegisterOperand rop, Expr e)
    {
        if (rop.Value.Kind == Arm64RegisterKind.W && e is StructChunkExpr sc && sc.Source.Type is not null
            && _mem.TypeDefOf(sc.Source.Type) is >= 0 and var scTd
            && _mem.StructField(sc.Source, scTd, sc.Offset, desiredSize: 4) is { } scField
            && (scField.Type is null || _mem.ValueSize(scField.Type) <= 4))
            return scField;
        if (rop.Value.Kind == Arm64RegisterKind.W && e.Kind == ValueKind.Struct && e.Type is not null
            && _mem.TypeDefOf(e.Type) is >= 0 and var std && _mem.StructField(e, std, 0, desiredSize: 4) is { } f0
            && (f0.Type is null || _mem.ValueSize(f0.Type) <= 4))
            return f0;
        if (rop.Value.Kind != Arm64RegisterKind.W || e.Kind != ValueKind.I8 || e is StructChunkExpr) return e;
        if (e is ConstExpr c) return new ConstExpr(unchecked((int)c.Value), ValueKind.I4, c.FromFloatBits);
        return new ConvExpr(e, _f.Int32);
    }

    private void SetReg(int key, Expr value)
    {
        if (key < 0 || key == 99) return;
        _regs[key] = value;
        if (value is MarkerExpr or ArgExpr) _lastRemat[key] = value; else _lastRemat.Remove(key);
    }

    private Expr ReadOpOrImm(in Arm64Instruction ins, int idx)
    {
        var op = ins.GetOperand(idx);
        if (op.Kind == Arm64OperandKind.Register) return GetReg((Arm64RegisterOperand)op);
        if (op.Kind == Arm64OperandKind.Immediate)
        {
            var imm = (Arm64ImmediateOperand)op;
            return imm.IsFloat ? new FloatExpr(imm.ValueAsFloat, true) : new ConstExpr(imm.Value, ValueKind.I4);
        }
        return new ConstExpr(0, ValueKind.I4);
    }

    private Expr ReadShifted(in Arm64Instruction ins, int idx)
    {
        var baseVal = ReadOpOrImm(ins, idx);
        if (ins.OperandCount > idx + 1)
        {
            var extra = ins.GetOperand(idx + 1);
            if (extra.Kind == Arm64OperandKind.Shift)
            {
                var sh = (Arm64ShiftOperand)extra;
                if (sh.Amount > 0)
                {
                    if (sh.ShiftKind == Arm64ShiftKind.LSR
                        && baseVal is UnaryExpr { Op.Code: CilCode.Not, Operand: var notInner }
                        && ((sh.Amount == 31 && notInner.Kind == ValueKind.I4) || (sh.Amount == 63 && notInner.Kind == ValueKind.I8)))
                        return new CompareExpr(Condition.Ge, notInner, ZeroLike(notInner));
                    if (baseVal is ConstExpr c)
                        return new ConstExpr(sh.ShiftKind == Arm64ShiftKind.LSL ? c.Value << sh.Amount
                            : sh.ShiftKind == Arm64ShiftKind.ASR ? c.Value >> sh.Amount
                            : unchecked((long)((ulong)c.Value >>> sh.Amount)), c.Kind);
                    var k = baseVal.Kind == ValueKind.I8 ? ValueKind.I8 : ValueKind.I4;
                    var cilShift = sh.ShiftKind == Arm64ShiftKind.LSL ? CilOpCodes.Shl
                        : sh.ShiftKind == Arm64ShiftKind.ASR ? CilOpCodes.Shr
                        : CilOpCodes.Shr_Un;
                    return new BinaryExpr(cilShift, baseVal, new ConstExpr(sh.Amount, ValueKind.I4), k);
                }
            }
            else if (extra.Kind == Arm64OperandKind.Extend)
            {
                var ext = (Arm64ExtendOperand)extra;
                if (ext.Amount > 0)
                {
                    if (baseVal is ConstExpr c)
                        return new ConstExpr(c.Value << ext.Amount, ValueKind.I8);
                    var extended = baseVal.Kind == ValueKind.I8 ? baseVal : new ConvExpr(baseVal, _f.Int64);
                    return new BinaryExpr(CilOpCodes.Shl, extended, new ConstExpr(ext.Amount, ValueKind.I4), ValueKind.I8);
                }
            }
        }
        return baseVal;
    }

    private static int RegOp(in Arm64Instruction ins, int idx) => Arm64Lifter.RegKey((Arm64RegisterOperand)ins.GetOperand(idx));

    private static long ImmOp(in Arm64Instruction ins, int idx) => ((Arm64ImmediateOperand)ins.GetOperand(idx)).Value;

    private static Expr ZeroLike(Expr e) => e.Kind is ValueKind.R4 or ValueKind.R8 ? new FloatExpr(0, e.Kind == ValueKind.R4) : new ConstExpr(0, e.Kind == ValueKind.I8 ? ValueKind.I8 : ValueKind.I4);

    private static bool IsBranch(in Arm64Instruction ins) => ins.Mnemonic is Arm64Mnemonic.B or Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ or Arm64Mnemonic.BR;

    private static int LoadStoreSize(Arm64Mnemonic m, in Arm64RegisterOperand rop) => m switch
    {
        Arm64Mnemonic.LDRB or Arm64Mnemonic.LDRSB or Arm64Mnemonic.STRB or Arm64Mnemonic.LDURB or Arm64Mnemonic.LDURSB or Arm64Mnemonic.STURB => 1,
        Arm64Mnemonic.LDRH or Arm64Mnemonic.LDRSH or Arm64Mnemonic.STRH or Arm64Mnemonic.LDURH or Arm64Mnemonic.LDURSH or Arm64Mnemonic.STURH => 2,
        Arm64Mnemonic.LDRSW or Arm64Mnemonic.LDURSW => 4,
        _ when rop.Value.Kind == Arm64RegisterKind.W => 4,
        _ when rop.Value.Kind >= Arm64RegisterKind.VScalar => rop.Value.VKind switch
        {
            Arm64RegisterVKind.B => 1,
            Arm64RegisterVKind.H => 2,
            Arm64RegisterVKind.S => 4,
            Arm64RegisterVKind.Q => 16,
            _ => 8,
        },
        _ => 8,
    };

    private bool IsPrologueCalleeSaveStore(in Arm64MemoryAccessorAny acc, in Arm64RegisterOperand reg, int extraDisp)
    {
        if (!_inPrologue || acc.BaseRegister.Kind != Arm64RegisterKind.SP || acc.HasIndexRegister) return false;
        var isCalleeReg = (reg.Value.Kind == Arm64RegisterKind.X && reg.Value.Index is >= 19 and <= 30)
            || (reg.Value.Kind == Arm64RegisterKind.VScalar && reg.Value.VKind == Arm64RegisterVKind.D && reg.Value.Index is >= 8 and <= 15);
        if (!isCalleeReg) return false;
        var key = Arm64Lifter.RegKey(reg);
        if (_regs.ContainsKey(key)) return false;
        // Slot key against the pre-instruction SP delta, matching the
        // epilogue load's key: a pre-index store addresses SP+immediate,
        // and the writeback moves SP only after the store.
        var disp = (long)acc.Immediate + extraDisp;
        _calleeSaveSlots.Add((disp - _spDelta, key));
        return true;
    }

    private bool IsEpilogueCalleeSaveLoad(in Arm64MemoryAccessorAny acc, in Arm64RegisterOperand reg, int extraDisp)
    {
        if (acc.BaseRegister.Kind != Arm64RegisterKind.SP || acc.HasIndexRegister) return false;
        if (reg.Value.Kind == Arm64RegisterKind.X && reg.Value.Index is 29 or 30) return true;
        var isCalleeReg = (reg.Value.Kind == Arm64RegisterKind.X && reg.Value.Index is >= 19 and <= 30)
            || (reg.Value.Kind == Arm64RegisterKind.VScalar && reg.Value.VKind == Arm64RegisterVKind.D && reg.Value.Index is >= 8 and <= 15);
        if (!isCalleeReg) return false;
        var key = Arm64Lifter.RegKey(reg);
        var slot = (long)acc.Immediate + extraDisp - _spDelta;
        return _calleeSaveSlots.Contains((slot, key));
    }

    private bool TryEmitVTableCall(EmitContext ctx, Expr targetExpr, bool multiPred)
    {
        if (targetExpr is not MarkerExpr { Marker: MarkerKind.VTableEntry, Base: { } obj } mkt)
        {
            Counter($"arm64-call:indirect:not-vtable:expr{targetExpr.GetType().Name}:marker{(targetExpr is MarkerExpr mm ? mm.Marker.ToString() : "-")}:kind{targetExpr.Kind}");
            if (targetExpr is MarkerExpr { Marker: MarkerKind.Klass, Base: { } kobj } km)
            {
                Counter($"arm64-call:indirect:klass-target:obj{kobj.GetType().Name}/{kobj.Kind}:td{(km.Index >= 0 ? "yes" : "no")}:x0same{(ReferenceEquals(GetRegRaw(0), kobj) ? "yes" : "no")}");
            }
            if (targetExpr is FieldExpr fe)
            {
                Counter($"arm64-call:indirect:field-target:field{(fe.Field.Name.ToString() is var fn && fn is "method_ptr" or "invoke_impl" or "method" or "m_target" ? fn : "other")}:inst{fe.Instance.GetType().Name}");
                var rx0 = GetRegRaw(0);
                Counter($"arm64-call:indirect:delegate-x0:{rx0.GetType().Name}{(rx0 is FieldExpr rfe ? "/" + (rfe.Field.Name.ToString() is var rfn && rfn is "m_target" or "method_ptr" or "invoke_impl" ? rfn : "other") + ":sameInst" + (SameValue(rfe.Instance, fe.Instance) ? "yes" : "no") : "")}:x1{GetRegRaw(1).GetType().Name}");
            }
            return false;
        }
        var curX0 = GetRegRaw(0);
        if (multiPred && curX0 is not NativeExpr && curX0.Kind == ValueKind.Ref && !ReferenceEquals(curX0, obj))
            obj = curX0;
        var td = _mem.TypeDefOf(obj.Type);
        if (td < 0 && mkt.Base?.Type is { } bt) td = _mem.TypeDefOf(bt);
        // The klass marker the entry was loaded through carries the
        // receiver's declared type even when the object expression lost
        // its type (join, spill): that identity is the slot's proof base.
        if (td < 0 && mkt.Usage is { Kind: MetadataUsageKind.TypeInfo, Index: >= 0 } usageTd)
            td = usageTd.Index;
        var vtCount = td >= 0 && td < _sym.Metadata.TypeDefinitions.Length ? _sym.Metadata.TypeDefinitions[td].VtableCount : -1;
        // Encoded entries with no usage tag (interface-region slots of a
        // declared base) resolve through the hierarchy slot search: a
        // method carrying exactly this slot, never a neighbouring one.
        var resolved = td >= 0 ? VTableResolver.Resolve(_sym.Metadata, td, mkt.Index, _sym.Registration, _sym.Names) : null;
        if (!Arm64NamedCall.SlotProven(mkt.Index, vtCount, resolved is not null))
            resolved = null;
        if (resolved is null && td >= 0 && td < _sym.Metadata.TypeDefinitions.Length)
        {
            var tdef = _sym.Metadata.TypeDefinitions[td];
            var enc = mkt.Index >= 0 && mkt.Index < tdef.VtableCount ? _sym.Metadata.VTableMethods[tdef.VtableStart + mkt.Index] : 0;
            Counter($"arm64-call:indirect:vtable-decline-fallback:{(VTableResolver.Resolve(_sym.Metadata, td, mkt.Index, _sym.Registration, _sym.Names) is null ? "no" : "yes")}");
            Counter($"arm64-call:indirect:vtable-decline:iface{(tdef.IsInterface ? "yes" : "no")}:enc{(enc == 0 ? "zero" : $"usage{(enc >> 29) & 7}")}:slotBucket{(mkt.Index <= 8 ? mkt.Index.ToString() : "large")}");
        }
        Counter($"arm64-call:indirect:vtable:td{(td >= 0 ? "yes" : "no")}:slotIn{(mkt.Index >= 0 && mkt.Index < vtCount ? "yes" : "no")}:resolved{(resolved is null ? "no" : "yes")}:obj{obj.GetType().Name}/{obj.Kind}:usageTd{(mkt.Usage is { Index: >= 0 } ? "yes" : "no")}");
        if (resolved is not { } vt) return false;
        var emitted = EmitManagedCall(ctx, vt.MethodIndex, vt.SpecIndex, obj);
        if (!emitted) Counter("arm64-call:indirect:vtable-emit-fail");
        return emitted;
    }

    private (int MethodIndex, int SpecIndex) ResolveInterfaceSlotMethod(int ifaceTd, int slot)
    {
        if ((uint)ifaceTd >= (uint)_sym.Metadata.TypeDefinitions.Length) return (-1, -1);
        var def = _sym.Metadata.TypeDefinitions[ifaceTd];
        // Only an interface's own slot table proves dispatch identity; a
        // positional guess (method start + slot) on a slot mismatch would
        // name a method the binary never proved. Exactly one method may
        // carry the slot: a second claimant is ambiguity, not a tie to
        // break by order.
        if (!def.IsInterface || slot < 0 || slot >= def.MethodCount) return (-1, -1);
        var found = -1;
        for (var m = 0; m < def.MethodCount; m++)
        {
            var mi = def.MethodStart + m;
            if ((uint)mi >= (uint)_sym.Metadata.Methods.Length || _sym.Metadata.Methods[mi].Slot != slot)
                continue;
            if (found >= 0) return (-1, -1);
            found = mi;
        }
        return (found, -1);
    }

    /// <summary>
    /// Emit a collapsed interface-offset diamond as the managed interface
    /// call it proves. The collapse established the dispatch shape and
    /// slot; emission re-proves the remaining legs against live register
    /// state: the compare register still carries the interface klass
    /// marker, a restored receiver is a typed reference (never a native
    /// or marker value), and a generic interface's instantiation is
    /// proven by the marker's type usage or by the receiver's type.
    /// Any leg missing declines to the caller's visible residue.
    /// </summary>
    private bool TryEmitInterfaceDiamondCall(EmitContext ctx, Arm64Block? curBlock, int callReg)
    {
        if (curBlock?.InterfaceCall is not { } ic || callReg != ic.CallReg) return false;
        var markerExpr = curBlock is not null && _interfaceMarkers.TryGetValue(curBlock, out var snapshot)
            ? snapshot
            : GetRegRaw(ic.IfaceReg);
        if (markerExpr is not MarkerExpr { Index: >= 0 and var ifaceTd } marker)
        {
            Counter($"arm64-iface-diamond:emit-decline:marker:{markerExpr.GetType().Name}/{markerExpr.Kind}");
            return false;
        }
        var receiver = GetRegRaw(0);
        if (ic.ReceiverReg >= 0
            && (receiver.Kind != ValueKind.Ref || receiver.Type is null
                || receiver is NativeExpr or MarkerExpr or ConstExpr))
        {
            Counter("arm64-iface-diamond:emit-decline:receiver");
            return false;
        }
        if ((uint)ifaceTd >= (uint)_sym.Metadata.TypeDefinitions.Length) return false;
        IReadOnlyList<TypeSignature>? classArgs = null;
        if (_sym.Metadata.TypeDefinitions[ifaceTd].GenericContainerIndex >= 0)
        {
            if (marker.Usage is { Kind: MetadataUsageKind.TypeInfo } usage
                && _stubs.ToSig(_module, usage.Index) is GenericInstanceTypeSignature instantiation
                && _mem.TypeDefOf(instantiation) == ifaceTd)
                classArgs = instantiation.TypeArguments.ToList();
            else if (receiver.Type is null
                || _mem.InstantiateAgainstBase(receiver.Type, ifaceTd) is null)
            {
                Counter("arm64-iface-diamond:emit-decline:generic");
                return false;
            }
        }
        var (ifaceMi, ifaceSpec) = ResolveInterfaceSlotMethod(ifaceTd, ic.Slot);
        if (ifaceMi < 0)
        {
            Counter("arm64-iface-diamond:emit-decline:slot");
            return false;
        }
        if (!EmitManagedCall(ctx, ifaceMi, ifaceSpec, receiver, classArgs))
        {
            Counter("arm64-iface-diamond:emit-decline:emit");
            return false;
        }
        Counter($"arm64-call:indirect:interface-diamond:{(ic.SkipAddVa != 0 ? "variant" : "classic")}:{(ic.IsTail ? "tail-br" : "blr")}:slot{(ic.Slot <= 8 ? ic.Slot.ToString() : "large")}");
        return true;
    }

    /// <summary>
    /// Delegate dispatch proof: the call target is the <c>invoke_impl</c>
    /// field of a delegate instance, x0 carries the same instance's
    /// <c>method_code</c> field, and the hidden method-info position
    /// carries its <c>method</c> field. All three legs naming one receiver
    /// prove the call is that delegate's <c>Invoke</c>; any leg missing or
    /// naming another instance declines to residue.
    /// </summary>
    private bool TryEmitDelegateCall(EmitContext ctx, Expr targetExpr)
    {
        if (targetExpr is not FieldExpr invokeImpl
            || invokeImpl.Field.Name.ToString() != "invoke_impl")
            return false;
        var receiver = invokeImpl.Instance;
        if (receiver.Kind != ValueKind.Ref || receiver.Type is null
            || receiver is MarkerExpr or NativeExpr or ConstExpr)
            return false;
        if (GetRegRaw(0) is not FieldExpr methodCode
            || methodCode.Field.Name.ToString() != "method_code"
            || !SameValue(methodCode.Instance, receiver))
        {
            Counter("arm64-call:indirect:delegate-decline:method-code");
            return false;
        }
        var td = _mem.TypeDefOf(receiver.Type);
        if ((uint)td >= (uint)_sym.Metadata.TypeDefinitions.Length) return false;
        var def = _sym.Metadata.TypeDefinitions[td];
        var invoke = -1;
        for (var m = def.MethodStart; m < def.MethodStart + def.MethodCount; m++)
        {
            if ((uint)m >= (uint)_sym.Metadata.Methods.Length) break;
            if (_sym.Metadata.GetString(_sym.Metadata.Methods[m].NameIndex) != "Invoke") continue;
            if (_stubs.GetMethodDef(m) is not { IsStatic: false, DeclaringType.BaseType.FullName: "System.MulticastDelegate" })
                continue;
            if (invoke >= 0) return false;
            invoke = m;
        }
        if (invoke < 0)
        {
            Counter("arm64-call:indirect:delegate-decline:no-invoke");
            return false;
        }
        var generic = receiver.Type as GenericInstanceTypeSignature;
        var shape = MethodShape.Create(_sym.Metadata, _sym.Registration, _stubs, _mem, _module,
            invoke, -1, forCallSite: true, classArgsOverride: generic?.TypeArguments.ToArray());
        var layout = Arm64NamedCall.Layout(hasReceiver: true,
            shape.Parameters.Select(p => ArgShapeOf(p)).ToList());
        var methodAlloc = layout[^1];
        var methodValue = methodAlloc.Place switch
        {
            Arm64NamedCall.ArgPlace.XReg => GetRegRaw(methodAlloc.Index),
            Arm64NamedCall.ArgPlace.Stack => LoadStackSlot(methodAlloc.Index - _spDelta, 8, false),
            _ => null,
        };
        if (methodValue is not FieldExpr methodField
            || methodField.Field.Name.ToString() != "method"
            || !SameValue(methodField.Instance, receiver))
        {
            Counter("arm64-call:indirect:delegate-decline:method-field");
            return false;
        }
        Counter($"arm64-call:indirect:delegate:params{Math.Min(shape.Parameters.Count, 9)}");
        return EmitManagedCall(ctx, invoke, -1, receiver,
            classArgsOverride: generic?.TypeArguments.ToArray());
    }

    internal Arm64NamedCall.ArgShape ArgShapeOf(TypeSignature pt)
    {
        if (pt is ByReferenceTypeSignature) return new(Arm64NamedCall.ArgClass.Int);
        if (IsHfa(pt, out var count, out var isD))
            return new(Arm64NamedCall.ArgClass.Hfa, count, count * (isD ? 8 : 4), isD ? 8 : 4);
        if (MethodShape.IsFloat(pt)) return new(Arm64NamedCall.ArgClass.Float);
        if (Expr.KindOf(pt) == ValueKind.Struct)
            return new(Arm64NamedCall.ArgClass.Struct, 1, Math.Max(1, _mem.ValueSize(pt)));
        return new(Arm64NamedCall.ArgClass.Int);
    }

    internal static bool TryExtractArrayDataBase(Expr expr, int arrayDataOffset, out Expr? arrayExpr)
    {
        arrayExpr = null;
        if (expr is not BinaryExpr { Op.Code: CilCode.Add, Left: var left, Right: var right })
            return false;
        if (right is ConstExpr { Value: var rOff } && rOff == arrayDataOffset && left.Type is SzArrayTypeSignature)
        {
            arrayExpr = left;
            return true;
        }
        if (left is ConstExpr { Value: var lOff } && lOff == arrayDataOffset && right.Type is SzArrayTypeSignature)
        {
            arrayExpr = right;
            return true;
        }
        return false;
    }

    internal Expr? TryResolveEmbeddedArrayElementAddress(Expr expr, int arrayDataOffset)
    {
        if (expr is not BinaryExpr { Op.Code: CilCode.Add, Left: var left, Right: var right })
            return null;
        Expr? arrExpr;
        Expr scaled;
        if (TryExtractArrayDataBase(left, arrayDataOffset, out arrExpr))
            scaled = right;
        else if (TryExtractArrayDataBase(right, arrayDataOffset, out arrExpr))
            scaled = left;
        else
            return null;
        if (arrExpr!.Type is not SzArrayTypeSignature sz) return null;
        var elemSize = _mem.ValueSize(sz.BaseType);
        if (elemSize <= 0) return null;
        Expr? idx = null;
        if (scaled is ConstExpr { Value: var cv })
        {
            if (cv < 0 || cv % elemSize != 0) return null;
            idx = new ConstExpr(cv / elemSize, ValueKind.I4);
        }
        else if (elemSize == 1)
            idx = UnwrapIntConvLocal(scaled);
        else if (scaled is BinaryExpr { Op.Code: CilCode.Shl, Left: var shL, Right: ConstExpr { Value: >= 1 and <= 5 and var sh } }
            && (1 << (int)sh) == elemSize)
            idx = UnwrapIntConvLocal(shL);
        else if (scaled is BinaryExpr { Op.Code: CilCode.Mul, Left: var mulL, Right: ConstExpr { Value: var mv } } && mv == elemSize)
            idx = UnwrapIntConvLocal(mulL);
        else
            idx = new BinaryExpr(CilOpCodes.Div, UnwrapIntConvLocal(scaled), new ConstExpr(elemSize, ValueKind.I8), ValueKind.I4);
        return idx is null ? null : new AddressExpr(new ArrayElementExpr(arrExpr, idx, sz.BaseType));
    }

    private Expr? TryResolveArrayElementAddress(Expr baseExpr, long disp)
    {
        if (disp != _mem.ArrayDataOffset) return null;
        if (baseExpr is not BinaryExpr { Op.Code: CilCode.Add, Left: var arr, Right: var scaled } || arr.Type is not SzArrayTypeSignature sz)
            return null;
        var elemSize = _mem.ValueSize(sz.BaseType);
        Expr? idx = null;
        if (elemSize == 1)
            idx = UnwrapIntConvLocal(scaled);
        else if (scaled is BinaryExpr { Op.Code: CilCode.Shl, Left: var shL, Right: ConstExpr { Value: >= 1 and <= 5 and var sh } }
            && (1 << (int)sh) == elemSize)
            idx = UnwrapIntConvLocal(shL);
        else if (scaled is BinaryExpr { Op.Code: CilCode.Mul, Left: var mulL, Right: ConstExpr { Value: var mv } } && mv == elemSize)
            idx = UnwrapIntConvLocal(mulL);
        else if ((elemSize & (elemSize - 1)) == 0)
            idx = new BinaryExpr(CilOpCodes.Div, UnwrapIntConvLocal(scaled), new ConstExpr(elemSize, ValueKind.I4), ValueKind.I4);
        return idx is null ? null : new AddressExpr(new ArrayElementExpr(arr, idx, sz.BaseType));
    }

    private static Expr UnwrapIntConvLocal(Expr e)
    {
        while (e is ConvExpr c && c.Operand.Kind is ValueKind.I4 or ValueKind.I8 && c.Kind is ValueKind.I4 or ValueKind.I8)
            e = c.Operand;
        return e;
    }

    private Expr ReadVectorLane(in Arm64RegisterOperand rop)
    {
        var key = Arm64Lifter.RegKey(rop);
        var v = GetRegRaw(key);
        var lane = rop.Value.ElementIndex;
        if (v is PackedFloatsExpr p) return lane == 1 ? p.Lane1 : p.Lane0;
        if (v is VectorConstExpr vc && lane is >= 0 and <= 3) return vc.Lane(lane);
        if (v is StructChunkExpr sc && _mem.TypeDefOf(sc.Source.Type) is >= 0 and var td
            && _mem.StructField(sc.Source, td, sc.Offset + lane * 4) is { } fe)
            return fe;
        return lane == 0 ? v : new NativeExpr($"v{key - 32}.s[{lane}]", ValueKind.R4);
    }

    private (Expr Lane0, Expr Lane1) ReadTwoFloatLanes(in Arm64RegisterOperand rop)
    {
        if (rop.Value.Kind is Arm64RegisterKind.VIndexed or Arm64RegisterKind.VPackedIndexed or Arm64RegisterKind.VTypedIndexed)
        {
            var s = ReadVectorLane(rop);
            return (s, s);
        }
        var v = GetRegRaw(Arm64Lifter.RegKey(rop));
        if (v is PackedFloatsExpr p) return (p.Lane0, p.Lane1);
        if (v is VectorConstExpr vc) return (vc.Lane(0), vc.Lane(1));
        if (v is FloatExpr { Kind: ValueKind.R8 } df)
        {
            var bits = BitConverter.DoubleToInt64Bits(df.Value);
            return (new FloatExpr(BitConverter.Int32BitsToSingle(unchecked((int)bits)), true),
                new FloatExpr(BitConverter.Int32BitsToSingle(unchecked((int)(bits >> 32))), true));
        }
        if (v is StructChunkExpr sc && _mem.TypeDefOf(sc.Source.Type) is >= 0 and var td)
        {
            var f0 = _mem.StructField(sc.Source, td, sc.Offset) ?? new FloatExpr(0, true);
            var f1 = _mem.StructField(sc.Source, td, sc.Offset + 4) ?? new FloatExpr(0, true);
            return (f0, f1);
        }
        return (v, new NativeExpr($"{v.Describe()}.y", ValueKind.R4));
    }

    private void SetVectorLane(in Arm64RegisterOperand rop, Expr val)
    {
        var key = Arm64Lifter.RegKey(rop);
        var lane = rop.Value.ElementIndex;
        var cur = _regs.GetValueOrDefault(key);
        Expr lane0 = cur switch
        {
            PackedFloatsExpr p => p.Lane0,
            VectorConstExpr vc => vc.Lane(0),
            null => new FloatExpr(0, true),
            _ => cur,
        };
        Expr lane1 = cur switch
        {
            PackedFloatsExpr p => p.Lane1,
            VectorConstExpr vc => vc.Lane(1),
            _ => new FloatExpr(0, true),
        };
        if (lane == 0) lane0 = val;
        else if (lane == 1) lane1 = val;
        SetReg(key, new PackedFloatsExpr(lane0, lane1, _f.Single));
    }

    private bool TryEmitPackedSmallStruct(EmitContext ctx, Expr structVal, TypeSignature targetIntType)
    {
        if (structVal.Type is not { } structType) return false;
        var td = _mem.TypeDefOf(structType);
        if (td < 0 || _mem.ValueSize(structType) > 8) return false;
        var fields = _mem.FieldsOf(td, structType).Where(f => !f.IsStatic).OrderBy(f => f.Offset).ToList();
        if (fields.Count == 0) return false;
        Expr srcExpr = structVal;
        if (srcExpr is not LocalExpr)
        {
            var tmp = NewLocal(structType);
            Expr.EmitAs(ctx, structVal, structType);
            ctx.IL.Add(CilOpCodes.Stloc, tmp);
            srcExpr = new LocalExpr(tmp);
        }
        Expr? packed = null;
        foreach (var f in fields)
        {
            var ft = _mem.FieldType(f, structType);
            var fsz = Math.Max(1, _mem.ValueSize(ft));
            if (_mem.StructField(srcExpr, td, f.Offset, desiredSize: fsz) is not { } fe)
                return false;
            Expr part = fe.Kind == ValueKind.I8 ? fe : new ConvExpr(fe, _f.Int64);
            if (fsz < 8)
            {
                var mask = (1L << (fsz * 8)) - 1L;
                part = new BinaryExpr(CilOpCodes.And, part, new ConstExpr(mask, ValueKind.I8), ValueKind.I8);
            }
            if (f.Offset > 0)
                part = new BinaryExpr(CilOpCodes.Shl, part, new ConstExpr((int)(f.Offset * 8), ValueKind.I4), ValueKind.I8);
            packed = packed is null ? part : new BinaryExpr(CilOpCodes.Or, packed, part, ValueKind.I8);
        }
        if (packed is null) return false;
        Expr.EmitAs(ctx, packed, targetIntType);
        return true;
    }

    private bool TryEmitUnpackedSmallStruct(EmitContext ctx, TypeSignature structType, Expr packedVal)
    {
        var td = _mem.TypeDefOf(structType);
        if (td < 0 || _mem.ValueSize(structType) > 8) return false;
        var fields = _mem.FieldsOf(td, structType).Where(f => !f.IsStatic).OrderBy(f => f.Offset).ToList();
        if (fields.Count == 0) return false;
        var packedLocal = packedVal is LocalExpr ple && ple.Local.VariableType.ElementType is AsmResolver.PE.DotNet.Metadata.Tables.ElementType.I8 or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.U8
            ? ple
            : null;
        if (packedLocal is null)
        {
            var tmp = NewLocal(_f.Int64);
            Expr.EmitAs(ctx, packedVal, _f.Int64);
            ctx.IL.Add(CilOpCodes.Stloc, tmp);
            packedLocal = new LocalExpr(tmp);
        }
        var dst = NewLocal(structType);
        var dstExpr = new LocalExpr(dst);
        foreach (var f in fields)
        {
            var ft = _mem.FieldType(f, structType);
            var fsz = Math.Max(1, _mem.ValueSize(ft));
            Expr part = packedLocal;
            if (f.Offset > 0)
                part = new BinaryExpr(CilOpCodes.Shr_Un, packedLocal, new ConstExpr((int)(f.Offset * 8), ValueKind.I4), ValueKind.I8);
            var mask = fsz >= 8 ? -1L : (1L << (fsz * 8)) - 1L;
            if (fsz < 8)
                part = new BinaryExpr(CilOpCodes.And, part, new ConstExpr(mask, ValueKind.I8), ValueKind.I8);
            if (_mem.StructField(dstExpr, td, f.Offset) is FieldExpr fe)
            {
                new AddressExpr(fe.Instance).Emit(ctx);
                Expr.EmitAs(ctx, new ConvExpr(part, ft.ElementType == AsmResolver.PE.DotNet.Metadata.Tables.ElementType.I8 ? _f.Int64 : _f.Int32), ft);
                ctx.IL.Add(CilOpCodes.Stfld, fe.Field);
            }
        }
        ctx.IL.Add(CilOpCodes.Ldloc, dst);
        return true;
    }

    private sealed class RodataTableLookupExpr(Expr index, long[] values, int size, bool isFloat, TypeSignature type, CilMethodBody body) : Expr
    {
        public Expr Index => index;
        public long[] Values => values;
        public int Size => size;
        public bool IsFloat => isFloat;
        public CilMethodBody Body => body;
        public override TypeSignature Type => type;
        public override ValueKind Kind => isFloat ? (size == 8 ? ValueKind.R8 : ValueKind.R4) : (size == 8 ? ValueKind.I8 : ValueKind.I4);

        public override void Emit(EmitContext ctx)
        {
            var il = ctx.IL;
            var res = new CilLocalVariable(type);
            body.LocalVariables.Add(res);
            var defLabel = new CilInstructionLabel();
            var endLabel = new CilInstructionLabel();
            var caseLabels = new CilInstructionLabel[values.Length];
            for (var i = 0; i < values.Length; i++) caseLabels[i] = new CilInstructionLabel();

            EmitAs(ctx, index, ctx.Module.CorLibTypeFactory.Int32);
            il.Add(CilOpCodes.Switch, caseLabels);
            il.Add(CilOpCodes.Br, defLabel);

            for (var i = 0; i < values.Length; i++)
            {
                caseLabels[i].Instruction = il.Add(CilOpCodes.Nop);
                if (isFloat)
                {
                    if (size == 8) il.Add(CilOpCodes.Ldc_R8, BitConverter.Int64BitsToDouble(values[i]));
                    else il.Add(CilOpCodes.Ldc_R4, BitConverter.Int32BitsToSingle(unchecked((int)values[i])));
                }
                else if (size == 8) il.Add(CilOpCodes.Ldc_I8, values[i]);
                else il.Add(CilOpCodes.Ldc_I4, unchecked((int)values[i]));
                il.Add(CilOpCodes.Stloc, res);
                il.Add(CilOpCodes.Br, endLabel);
            }
            defLabel.Instruction = il.Add(CilOpCodes.Nop);
            if (isFloat)
            {
                if (size == 8) il.Add(CilOpCodes.Ldc_R8, 0d);
                else il.Add(CilOpCodes.Ldc_R4, 0f);
            }
            else if (size == 8) il.Add(CilOpCodes.Ldc_I8, 0L);
            else il.Add(CilOpCodes.Ldc_I4_0);
            il.Add(CilOpCodes.Stloc, res);
            endLabel.Instruction = il.Add(CilOpCodes.Nop);
            il.Add(CilOpCodes.Ldloc, res);
        }
    }

}
