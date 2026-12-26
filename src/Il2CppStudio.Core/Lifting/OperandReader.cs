using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Iced.Intel;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Core.Lifting;

/// <summary>
/// Turns decoded operands into expressions: registers (via <see cref="RegisterTracker"/>), immediates, stack
/// slots (scalar or struct-typed), RIP-relative globals (runtime metadata globals, read-only constants) and
/// object memory (via <see cref="MemoryResolver"/>). Unrecognized operands become <see cref="NativeExpr"/>.
/// </summary>
public sealed class OperandReader(RegisterTracker regs, StructSlotTable slots, MemoryResolver mem, NativeSymbolizer sym, CorLibTypeFactory corlib)
{
    /// <summary>Resolved icall cache globals for the current method: VA → metadata method index.</summary>
    public IReadOnlyDictionary<ulong, int>? InternalCallCache { get; init; }

    internal Expr ReadMoveSource(EmitContext ctx, in Instruction ins)
    {
        if (ArgumentLocations.Abi != NativeAbi.Win64 || ins.Op0Kind != OpKind.Register || !ins.Op0Register.IsXMM()
            || ins.Op1Kind != OpKind.Memory || ins.MemorySize.GetSize() != 16
            || ins.Mnemonic is not (Mnemonic.Movaps or Mnemonic.Movups or Mnemonic.Movapd or Mnemonic.Movupd
                or Mnemonic.Movdqa or Mnemonic.Movdqu)
            || !ins.MemoryBase.IsGPR64() || ins.MemoryIndex != Register.None || ins.MemoryDisplacement64 != 0
            || ins.SegmentPrefix != Register.None
            || regs.Get(ins.MemoryBase) is not AddressExpr { Target: ArgExpr argument }
            || mem.TryProjectPackedArgument(argument) is not { } fields)
            return Read(ins, 1);

        return new PackedLanesExpr([
            new PackedLane(0, 8, Snapshot(fields.First, corlib.Int64)),
            new PackedLane(8, 4, Snapshot(fields.Second, corlib.Int32)),
        ]);

        LocalExpr Snapshot(FieldExpr field, TypeSignature type)
        {
            var local = regs.NewLocal(type);
            Expr.EmitAs(ctx, field, type);
            ctx.IL.Add(CilOpCodes.Stloc, local);
            return new LocalExpr(local);
        }
    }

    public Expr Read(in Instruction ins, int operand)
    {
        switch (ins.GetOpKind(operand))
        {
            case OpKind.Register:
            {
                var r = ins.GetOpRegister(operand);
                var v = regs.Get(r);
                if (operand == 1 && r.IsXMM() && ins.Op0Kind == OpKind.Register && ins.Op0Register.IsGPR()
                    && ins.Mnemonic is Mnemonic.Movd or Mnemonic.Movq)
                {
                    var laneWidth = ins.Mnemonic == Mnemonic.Movd ? 4 : 8;
                    if (v is PackedLanesExpr packed)
                        return packed.TryReadLane0(laneWidth, corlib) ?? new NativeExpr(ins.ToString(), laneWidth == 4 ? ValueKind.I4 : ValueKind.I8) { Producer = "packed-lane" };
                    if (laneWidth == 8 && (v.Kind == ValueKind.Struct || v is StructChunkExpr)
                        && mem.TryProjectPackedDwordLanes(v) is { } dwords)
                        return dwords;
                    if (ReadRefLikeScalarLane(v, laneWidth) is { } lane)
                        return lane;
                }
                if ((r.IsGPR8() || r.IsGPR16() || r.IsGPR32()) && r is not (Register.AH or Register.BH or Register.CH or Register.DH))
                {
                    var width = r.GetSize();
                    var isSubRegister = width < ArgumentLocations.PointerSize;
                    var inner = isSubRegister && v is ConvExpr ce ? ce.Operand : v;
                    // A struct returned in a register is tracked as the address of the buffer it was stored in; its
                    // sub-registers hold the value's bytes, never the pointer.
                    if (isSubRegister && inner is AddressExpr { Target: { Kind: ValueKind.Struct } addrTarget })
                    {
                        // A value-type `this` is an address, not a returned-struct buffer: reading a
                        // sub-register yields the low bits of the pointer, never the struct value.
                        if (addrTarget is ThisStructExpr) return new ConvExpr(v, corlib.Int32);
                        inner = addrTarget;
                    }
                    if (inner is StructChunkExpr chunk
                        && mem.TryReadChunkField(chunk, width) is { } chunkField)
                        return chunkField;
                    if (inner.Kind == ValueKind.Struct && inner.Type is not null && mem.TypeDefOf(inner.Type) is var std and >= 0)
                    {
                        if (mem.StructField(inner, std, 0, desiredSize: width) is { Type: not null } f0
                            && mem.ValueSize(f0.Type) == width)
                            return f0;
                        // Wider than the field at offset 0 (a 16-bit read of a Nullable<bool>, say): the raw bits of the
                        // value. C# has no struct-to-integer conversion, so reinterpret the value the way any other
                        // struct-to-integer conversion is lifted instead of letting the caller shift an lvalue address.
                        return new ConvExpr(inner, corlib.Int32);
                    }
                }
                return v;
            }
            case OpKind.Memory: return ReadMemory(ins);
            case OpKind.Immediate8 or OpKind.Immediate16 or OpKind.Immediate32 or OpKind.Immediate64
                or OpKind.Immediate8to16 or OpKind.Immediate8to32 or OpKind.Immediate8to64 or OpKind.Immediate32to64:
                return Immediate(ins, operand);
            default: return new NativeExpr(ins.ToString()) { Producer = "operand" };
        }
    }

    private Expr Immediate(in Instruction ins, int operand)
    {
        var value = unchecked((long)ins.GetImmediate(operand));
        if (ArgumentLocations.PointerSize == 4)
        {
            var va = unchecked((uint)value);
            if (sym.Registration.Reader.IsMapped(va) && sym.TryGetUsage(va, out var u)) return UsageValue(u);
        }
        var wide = ins.Op0Kind == OpKind.Register ? ins.Op0Register.IsGPR64() : ins.MemorySize.GetSize() == 8;
        return new ConstExpr(wide ? value : unchecked((int)value), wide ? ValueKind.I8 : ValueKind.I4);
    }

    public Expr ReadMemory(in Instruction ins)
    {
        var size = Math.Max(1, ins.MemorySize.GetSize());
        if (ins.IsIPRelativeMemoryOperand) return ReadGlobal(ins.IPRelativeMemoryAddress, ins.MemorySize, ins.Mnemonic.ToString());
        if (ins.MemoryBase == Register.None && ins.MemoryIndex == Register.None && ins.MemoryDisplacement64 != 0)
            return ReadGlobal(ArgumentLocations.PointerSize == 4 ? ins.MemoryDisplacement32 : ins.MemoryDisplacement64, ins.MemorySize, ins.Mnemonic.ToString());
        var disp = unchecked((long)ins.MemoryDisplacement64);
        if (ArgumentLocations.PointerSize == 4 && disp > int.MaxValue) disp = unchecked((int)ins.MemoryDisplacement32);
        ValueKind? floatMemKind = FloatMemoryKind(ins);
        var scalarFloat = floatMemKind is not null && ins.MemorySize.GetSize() is 4 or 8;
        if (ins.MemoryBase is Register.RSP or Register.ESP && ins.MemoryIndex == Register.None) return ReadStack(regs.SlotKey(disp), size, scalarFloat, floatMemKind);
        var baseExpr = regs.Get(ins.MemoryBase);
        if (baseExpr is StackAddrPlaceholder p && ins.MemoryIndex == Register.None) return ReadStack(p.Key + disp, size, scalarFloat, floatMemKind);
        var index = ins.MemoryIndex == Register.None ? null : regs.Get(ins.MemoryIndex);
        if (ins.MemoryBase == Register.None && index is not null)
            ShapeCounters.Hit(
                $"base-none-indexed-load:size{size}:scale{ins.MemoryIndexScale}"
                + $":dispmapped{(sym.Registration.Reader.IsMapped(unchecked((ulong)disp)) ? "yes" : "no")}"
                + $":index={index.GetType().Name}/{index.Kind}");
        if (index is null && disp == 0 && _gotValues.Contains(baseExpr)) return baseExpr;   // [GOT value] = the metadata item
        if (index is null && disp == 0 && _slotUsage.TryGetValue(baseExpr, out var slotUsage)) return UsageValue(slotUsage);   // lea r,[usage]; mov x,[r]
        var receiver = mem.SingleReferenceField(baseExpr)
            ?? regs.ProvenanceMarker(baseExpr) as Expr
            ?? regs.ProvenanceRefView(baseExpr) ?? baseExpr;
        if (size == 8 && index is null
            && (ins.Mnemonic is Mnemonic.Movsd or Mnemonic.Movq or Mnemonic.Movlps or Mnemonic.Movlpd or Mnemonic.Movddup
                || (ins.Op0Kind == OpKind.Register && ins.Op0Register.IsXMM()))
            && mem.TryLoadFloatPair(receiver, disp) is { } floatPair)
            // An 8-byte memory load into XMM (movsd/movq) zeroes the
            // upper lanes; movlps/movlpd preserve them and movddup
            // duplicates the low pair, so only the former proves zeros.
            return ins.Mnemonic is Mnemonic.Movsd or Mnemonic.Movq
                   && ins.Op0Kind == OpKind.Register && ins.Op0Register.IsXMM()
                ? new PackedFloatsExpr(floatPair.Lane0, floatPair.Lane1, corlib.Single) { UpperZero = true }
                : floatPair;
        if (index is null && disp == mem.ObjectHeaderSize && regs.TryGetProvenBoxType(receiver, out var boxTd)
            && mem.TryUnboxLoad(receiver, boxTd, disp, size) is { } unboxed)
            return unboxed;
        var fallbackKind = floatMemKind ?? (size == 4 || ArgumentLocations.PointerSize == 4 && size != 8 ? ValueKind.I4 : ValueKind.I8);
        var loaded = mem.Load(receiver, index, ins.MemoryIndexScale, disp, size, floatMemKind);
        if (loaded is null && regs.NarrowedView(baseExpr) is { } narrowed)
        {
            // Producer+consumer constraint meet: the guard proved the base's
            // runtime type, the displacement/size must name a field of that
            // type. No field there means the narrowing does not explain this
            // load and it stays residue.
            loaded = mem.Load(narrowed, index, ins.MemoryIndexScale, disp, size, floatMemKind);
            ShapeCounters.Hit($"deref-narrowed:{(loaded is null ? "no-field" : "field")}:disp{(disp is >= 0 and <= 0x80 ? disp.ToString("X") : "other")}:size{size}");
        }
        if (loaded is null)
        {
            ShapeCounters.Hit($"deref-decline:base={baseExpr.GetType().Name}/{baseExpr.Kind}:receiver={receiver.GetType().Name}"
                + $":disp{(disp == 0 ? "0" : disp == 8 ? "8" : disp == 16 ? "16" : disp < 0 ? "neg" : "other")}:size{size}:idx{(index is null ? "no" : "yes")}");
            // Ceiling detail: which descriptor/native shape and exact small
            // displacement declined, so recovery targets a measured form.
            var baseDetail = baseExpr switch
            {
                MarkerExpr marker => $"marker:{marker.Marker}",
                NativeExpr native => $"native:{NativeClass(native.Describe())}",
                LocalExpr local => $"local-prov:{regs.GetLocalProvenance(local.Local).Kind}",
                _ => baseExpr.GetType().Name,
            };
            var dispDetail = disp is >= -0x80 and <= 0x400 ? disp.ToString("X") : disp < 0 ? "neg-large" : "large";
            ShapeCounters.Hit($"deref-decline-detail:{baseDetail}:disp{dispDetail}:size{size}:idx{(index is null ? "no" : "yes")}"
                + $":mnemonic={ins.Mnemonic}");
            // Double-deref shape: the base itself is an unresolved deref, so
            // the missing proof is the inner load's pointee type, not this
            // displacement. Producer tag only.
            if (baseExpr is NativeExpr { Producer: "deref" } derefBase)
                ShapeCounters.Hit($"deref-double:disp{dispDetail}:size{size}:idx{(index is null ? "no" : "yes")}"
                    + $":mnemonic={ins.Mnemonic}:inner={derefBase.ProducerDetail ?? "unknown"}");
            // Deref-conversion provenance: every declining base form (not only
            // locals) crossed with its special type category, the receiver the
            // resolver actually saw, and the field-map relation of the
            // displacement. This separates a runtime-layout offset (array/string
            // length, header) from a missed metadata field and from an untyped
            // native base, which need different proofs; categories only.
            if (ShapeCounters.Enabled)
            {
                var provDetail = baseExpr is LocalExpr provLocal
                    ? $":prov={regs.GetLocalProvenance(provLocal.Local).Kind}"
                      + $"/{mem.SpecialTypeCategory(regs.GetLocalProvenance(provLocal.Local).CommonRefType)}"
                      + $":origin={regs.GetSpillOrigin(provLocal.Local)?.GetType().Name ?? "none"}"
                      + $"/{mem.SpecialTypeCategory(regs.GetSpillOrigin(provLocal.Local)?.Type)}"
                    : "";
                ShapeCounters.Hit(
                    $"deref-provenance:base={baseExpr.GetType().Name}/{baseExpr.Kind}"
                    + $"/{mem.SpecialTypeCategory(baseExpr.Type)}"
                    + $":recv={receiver.GetType().Name}/{receiver.Kind}"
                    + $"/{mem.SpecialTypeCategory(receiver.Type)}"
                    + $":disp{dispDetail}:size{size}"
                    + $":idx{(index is null ? "none" : index.GetType().Name + "/" + index.Kind)}"
                    + $":scale{(index is null ? 0 : ins.MemoryIndexScale)}"
                    + $":mnemonic={ins.Mnemonic}{provDetail}");
                ShapeCounters.Hit(
                    $"deref-fieldmap:recv={mem.SpecialTypeCategory(receiver.Type)}"
                    + $":disp{dispDetail}:size{size}:idx{(index is null ? "no" : "yes")}"
                    + $":{mem.FieldMapRelation(receiver.Type, disp, size)}");
            }
            if (baseExpr is LocalExpr derefLocal)
            {
                var origin = regs.GetSpillOrigin(derefLocal.Local);
                ShapeCounters.Hit($"deref-decline-origin:{origin?.GetType().Name ?? "none"}"
                    + $":prov={regs.GetLocalProvenance(derefLocal.Local).Kind}:disp{dispDetail}:size{size}");
                if (origin is BinaryExpr binary)
                    ShapeCounters.Hit($"deref-decline-binary:{binary.Op.Code}:{binary.Left.GetType().Name}/{binary.Left.Kind}+{binary.Right.GetType().Name}/{binary.Right.Kind}:disp{dispDetail}:size{size}");
                // Constraint-provenance ceiling: producer provenance crossed
                // with the consuming instruction, so a typed-provenance slice
                // targets the consumer shapes that actually block recovery
                // (compare vs load vs store) instead of site counts alone.
                var consumer = ins.Mnemonic switch
                {
                    Mnemonic.Cmp or Mnemonic.Test => "compare",
                    Mnemonic.Mov or Mnemonic.Movsxd or Mnemonic.Movzx => "load",
                    _ => "other",
                };
                ShapeCounters.Hit(
                    $"deref-consumer:prov={regs.GetLocalProvenance(derefLocal.Local).Kind}"
                    + $":origin={origin?.GetType().Name ?? "none"}:consumer={consumer}"
                    + $":disp{(disp == 0 ? "0" : disp is > 0 and <= 0x40 ? "small" : "other")}:size{size}");
                // Constraint-provenance slice: what type evidence the base
                // carries (declared local type, spill origin type) crossed with
                // the consumer, so a producer+consumer proof targets the slice
                // where both sides already agree on a category.
                ShapeCounters.Hit(
                    $"deref-constraint:localtype={mem.TypeCategory(derefLocal.Local.VariableType)}"
                    + $":origintype={mem.TypeCategory(origin?.Type)}"
                    + $":prov={regs.GetLocalProvenance(derefLocal.Local).Kind}:consumer={consumer}"
                    + $":disp{(disp == 0 ? "0" : disp is > 0 and <= 0x80 ? disp.ToString("X") : "other")}:size{size}");
            }
        }
        return loaded
               ?? TryPointerLoad(baseExpr, index, ins.MemoryIndexScale, disp, size, floatMemKind)
               ?? new NativeExpr($"*({baseExpr.Describe()} + 0x{disp:X})", fallbackKind)
               {
                   AsmText = $"*({baseExpr.DescribeAddress()} + 0x{disp:X})",
                   Producer = "deref",
                   ProducerDetail = $"{baseExpr.GetType().Name}/{baseExpr.Kind}"
                       + $"/{(baseExpr is NativeExpr innerNative ? innerNative.Producer ?? "untagged" : "-")}"
                       + $":disp{(disp == 0 ? "0" : disp is > 0 and <= 0x80 ? "small" : disp < 0 ? "neg" : "large")}:size{size}",
               };
    }

    /// <summary>
    /// Pointer-form load: address arithmetic over clean numeric expressions that
    /// did not resolve to a typed field/element still has exact managed semantics
    /// as <c>*(T*)(base + index*scale + disp)</c> with T from the access size.
    /// Native/marker bases (descriptor offsets, globals) decline: their identity
    /// is the missing proof, and a pointer cast would hide it.
    /// </summary>
    private Expr? TryPointerLoad(Expr baseExpr, Expr? index, int scale, long disp, int size, ValueKind? floatKind)
    {
        if (Environment.GetEnvironmentVariable("IL2CPPSTUDIO_NO_POINTER_LOAD") == "1") return null;
        if (ArgumentLocations.PointerSize != 8) return null;
        if (baseExpr.Kind is not (ValueKind.I8 or ValueKind.Native)
            || !IsCleanAddress(baseExpr) || index is not null && !IsCleanAddress(index)
            || index is not null && index.Kind is not (ValueKind.I4 or ValueKind.I8 or ValueKind.Native))
        {
            // Constraint-provenance ceiling: which side of the producer /
            // consumer pair blocks the exact pointer form, by generic shape.
            ShapeCounters.Hit(
                $"pointer-load-decline:base={baseExpr.GetType().Name}/{baseExpr.Kind}"
                + $":basetype={mem.TypeCategory(baseExpr.Type)}:cleanbase{(IsCleanAddress(baseExpr) ? "yes" : "no")}"
                + $":index={(index is null ? "none" : index.GetType().Name + "/" + index.Kind)}"
                + $":cleanindex{(index is null || IsCleanAddress(index) ? "yes" : "no")}"
                + $":disp{(disp == 0 ? "0" : disp is > 0 and <= 0x80 ? disp.ToString("X") : "other")}:size{size}");
            return null;
        }
        var type = floatKind switch
        {
            ValueKind.R4 => corlib.Single,
            ValueKind.R8 => corlib.Double,
            _ => size switch
            {
                1 => corlib.Byte,
                2 => corlib.UInt16,
                4 => corlib.Int32,
                8 => corlib.Int64,
                _ => null,
            },
        };
        if (type is null) return null;
        Expr address = baseExpr;
        if (index is not null)
        {
            Expr scaled = scale == 1 ? index
                : new BinaryExpr(CilOpCodes.Mul, index, new ConstExpr(scale, ValueKind.I8), ValueKind.I8);
            address = new BinaryExpr(CilOpCodes.Add, address, scaled, ValueKind.I8);
        }
        if (disp != 0)
            address = new BinaryExpr(CilOpCodes.Add, address, new ConstExpr(disp, ValueKind.I8), ValueKind.I8);
        ShapeCounters.Hit($"pointer-load:size{size}");
        return new IndirectExpr(new ConvExpr(address, corlib.IntPtr), type);
    }

    internal static bool IsCleanAddress(Expr expr) => expr switch
    {
        NativeExpr or MarkerExpr => false,
        BinaryExpr b => IsCleanAddress(b.Left) && IsCleanAddress(b.Right),
        UnaryExpr u => IsCleanAddress(u.Operand),
        ConvExpr c => IsCleanAddress(c.Operand),
        AddressExpr a => IsCleanAddress(a.Target),
        FieldExpr f => IsCleanAddress(f.Instance),
        ArrayElementExpr ae => IsCleanAddress(ae.Array) && IsCleanAddress(ae.Index),
        _ => true,
    };

    internal static ValueKind? FloatMemoryKind(in Instruction ins)
    {
        if (ins.MemorySize == MemorySize.Float32) return ValueKind.R4;
        if (ins.MemorySize == MemorySize.Float64) return ValueKind.R8;
        return ins.Mnemonic switch
        {
            Mnemonic.Movss or Mnemonic.Addss or Mnemonic.Subss or Mnemonic.Mulss or Mnemonic.Divss
                or Mnemonic.Sqrtss or Mnemonic.Minss or Mnemonic.Maxss or Mnemonic.Comiss or Mnemonic.Ucomiss
                or Mnemonic.Cvtss2si or Mnemonic.Cvttss2si or Mnemonic.Cvtss2sd => ValueKind.R4,
            Mnemonic.Movsd or Mnemonic.Addsd or Mnemonic.Subsd or Mnemonic.Mulsd or Mnemonic.Divsd
                or Mnemonic.Sqrtsd or Mnemonic.Minsd or Mnemonic.Maxsd or Mnemonic.Comisd or Mnemonic.Ucomisd
                or Mnemonic.Cvtsd2si or Mnemonic.Cvttsd2si or Mnemonic.Cvtsd2ss => ValueKind.R8,
            _ => null,
        };
    }

    /// <summary>Scalar slot value, field of a struct-typed slot, or an opaque stack read.</summary>
    public Expr ReadStack(long key, int size, bool scalarFloat = false, ValueKind? floatFallbackKind = null)
    {
        if (slots.TryFind(key, out var local, out var offset))
        {
            var holder = new LocalExpr(local);
            var structSize = mem.ValueSize(local.VariableType);
            if (offset == 0 && size >= structSize) return holder;
            if (size == 8 && mem.TryLoadFloatPair(new AddressExpr(holder), offset) is { } stackPair)
                return new PackedFloatsExpr(stackPair.Lane0, stackPair.Lane1, corlib.Single) { UpperZero = true };
            if (mem.TypeDefOf(local.VariableType) is var td and >= 0 && mem.StructField(holder, td, offset, desiredSize: size) is { } field
                && mem.FitsSingleField(td, offset, size, field))
                return field;
            return mem.MakeChunk(holder, local.VariableType, (int)offset, size);
        }
        if (size == 16 && !scalarFloat && TryReadPackedLanes(key, size) is { } packedLanes)
            return packedLanes;
        if (regs.GetSlot(key) is { } direct
            && (size == ArgumentLocations.PointerSize || !RegisterTracker.IsPointerSlotValue(direct)))
        {
            if (scalarFloat && direct is { Kind: ValueKind.Struct, Type: { } structType }
                && size < mem.ValueSize(structType)
                && mem.TypeDefOf(structType) is var typeDef and >= 0
                && mem.StructField(direct, typeDef, 0, desiredSize: size) is { Type: { } fieldType } first
                && mem.ValueSize(fieldType) == size && first.Kind == (size == 4 ? ValueKind.R4 : ValueKind.R8))
                return first;
            if (PackedFloatHelpers.TryLoadPackedFloatFromSlots(regs.SlotsRaw, key, size, corlib.Single) is { } packedFloat)
                return packedFloat;
            if (size == 8 && regs.GetSlot(key + 4) is { } hi && direct.Kind == ValueKind.I4 && hi.Kind == ValueKind.I4)
                return new PackedIntsExpr(direct, hi);
            if (size == 4 && direct.Kind == ValueKind.I4 && regs.GetSlotWidth(key) == 2
                && regs.GetSlot(key + 2) is { Kind: ValueKind.I4 } hiWord && regs.GetSlotWidth(key + 2) == 2)
                return new BinaryExpr(CilOpCodes.Or,
                    new BinaryExpr(CilOpCodes.And, direct, new ConstExpr(0xFFFF, ValueKind.I4), ValueKind.I4),
                    new BinaryExpr(CilOpCodes.Shl, hiWord, new ConstExpr(16, ValueKind.I4), ValueKind.I4),
                    ValueKind.I4);
            if (size == 2 && direct.Kind == ValueKind.I4 && regs.GetSlot(key + 1) is { Kind: ValueKind.I4 } hiByte)
                return new PackedBytesExpr(direct, hiByte);
            return direct;
        }
        for (var d = 1; d < 16; d++)
        {
            if (regs.GetSlot(key - d) is StructChunkExpr ch && d < ch.Size)
            {
                var td = mem.TypeDefOf(ch.Source.Type);
                if (td >= 0 && mem.StructField(ch.Source, td, ch.Offset + d) is { } sf) return sf;
                return mem.MakeChunk(ch.Source, ch.Source.Type, ch.Offset + d, Math.Min(size, ch.Size - d));
            }
            if (regs.GetSlot(key - d) is { Kind: ValueKind.Struct, Type: not null } sv && d < mem.ValueSize(sv.Type))
            {
                var td = mem.TypeDefOf(sv.Type);
                if (td >= 0 && mem.StructField(sv, td, d, desiredSize: size) is { } sf) return sf;
                return mem.MakeChunk(sv, sv.Type, d, Math.Min(size, mem.ValueSize(sv.Type) - d));
            }
        }
        if (regs.TryRecoverSingleWriteSlot(key, size) is { } recovered
            && ResolveRecoveredSlot(recovered, size, scalarFloat, floatFallbackKind) is { } resolved)
            return resolved;
        if (ShapeCounters.Enabled)
        {
            ShapeCounters.Hit($"stack-read-decline:size{size}:key{(key < 0 ? "neg" : key < 0x20 ? "low" : key < 0x100 ? "frame" : "high")}:rspdelta{(regs.RspDelta < 0 ? "neg" : "zero")}");
            ShapeCounters.Hit($"stack-read-decline-detail:size{size}:key{(key is >= -0x100 and <= 0x200 ? key.ToString("X") : "far")}");
            ShapeCounters.Hit($"stack-read-history:size{size}:{regs.SlotWriteHistory(key)}:{regs.SlotPredPresence(key)}");
            ShapeCounters.Hit($"stack-read-block:size{size}:{regs.SlotWriteHistory(key)}:{regs.SlotWriteForm(key)}");
        }
        return new NativeExpr($"stack[0x{key:X}]", floatFallbackKind ?? (size == 4 ? ValueKind.I4 : ValueKind.I8)) { Producer = "stack-slot" };
    }

    /// <summary>
    /// Resolves a tentative single-write slot recovery against the
    /// place's field layout: the whole struct local, an exact field at
    /// the sub-read offset, or a chunk whose bytes are fully proven
    /// (whole/field coverage or packed scalar tiling). Anything else
    /// declines and the read stays visible residue.
    /// </summary>
    private Expr? ResolveRecoveredSlot(Expr recovered, int size, bool scalarFloat, ValueKind? floatFallbackKind)
    {
        if (recovered is not RegisterTracker.RecoveredSlotExpr slot)
        {
            // Whole-slot chunk: re-attach the coverage proof so a typed
            // consumer emits the proven value, not residue.
            if (recovered is StructChunkExpr chunk)
            {
                var remade = mem.MakeChunk(chunk.Source, chunk.Source.Type, chunk.Offset, chunk.Size);
                return remade.ProvenValue is not null || remade.PackedValue is not null
                    || remade.Coverage == "fields" ? remade : null;
            }
            return recovered;
        }
        var place = slot.Place;
        var (source, sourceOffset) = place switch
        {
            StructChunkExpr chunk => (chunk.Source, chunk.Offset),
            _ => (place, 0),
        };
        var offset = sourceOffset + slot.Offset;
        if (source.Type is not { IsValueType: true } structType) return null;
        if (slot.Overrides.Count > 0)
        {
            // Compose the read from 4-byte lanes: each lane is a field
            // override stored over the base place, or the base place's
            // own float field at that offset. A lane neither proves
            // declines the whole read.
            if (size is not (4 or 8 or 16) || slot.Offset % 4 != 0) return null;
            var lanes = new List<Expr>();
            for (var laneOffset = slot.Offset; laneOffset < slot.Offset + size; laneOffset += 4)
            {
                var lane = slot.Overrides
                    .Where(o => o.Offset == laneOffset && o.Width == 4)
                    .Select(o => o.Value)
                    .FirstOrDefault()
                    ?? slot.Overrides.Where(o => o.Offset == laneOffset && o.Width == 8)
                        .Select(o => o.Value is PackedFloatsExpr pf ? pf.Lane0 : null)
                        .FirstOrDefault()
                    ?? slot.Overrides.Where(o => o.Offset == laneOffset - 4 && o.Width == 8)
                        .Select(o => o.Value is PackedFloatsExpr pf ? pf.Lane1 : null)
                        .FirstOrDefault();
                if (lane is null)
                {
                    var tdLane = mem.TypeDefOf(structType);
                    lane = tdLane >= 0
                        ? mem.StructField(source, tdLane, sourceOffset + laneOffset, desiredSize: 4)
                        : null;
                    if (lane is not { Kind: ValueKind.R4 }) return null;
                }
                lanes.Add(lane);
            }
            ShapeCounters.Hit($"orphan-slot-compose:size{size}:overrides{slot.Overrides.Count}");
            return size switch
            {
                4 => lanes[0],
                8 => new PackedFloatsExpr(lanes[0], lanes[1], corlib.Single) { UpperZero = true },
                _ => new PackedFloat4Expr(lanes[0], lanes[1], lanes[2], lanes[3], corlib.Single),
            };
        }
        if (offset == 0 && size >= mem.ValueSize(structType)
            && source is LocalExpr { Kind: ValueKind.Struct })
            return source;
        if (size == 8 && mem.TryLoadFloatPair(new AddressExpr(source), offset) is { } pair)
            return new PackedFloatsExpr(pair.Lane0, pair.Lane1, corlib.Single) { UpperZero = true };
        var td = mem.TypeDefOf(structType);
        if (td >= 0 && mem.StructField(source, td, offset, desiredSize: size) is { } field
            && mem.FitsSingleField(td, offset, size, field))
            return field;
        var sub = mem.MakeChunk(source, structType, offset, size);
        if (sub.ProvenValue is not null || sub.PackedValue is not null || sub.Coverage == "fields")
        {
            ShapeCounters.Hit($"orphan-slot-place:size{size}:offset{slot.Offset}:coverage={sub.Coverage}");
            return sub;
        }
        ShapeCounters.Hit($"orphan-slot-place-decline:size{size}:offset{slot.Offset}:coverage={sub.Coverage}");
        return null;
    }

    /// <summary>Address computed by <c>lea</c>.</summary>
    public Expr AddressOf(in Instruction ins)
    {
        if (ins.IsIPRelativeMemoryOperand) return ReadAddressGlobal(ins.IPRelativeMemoryAddress, MemorySize.UInt64);
        if (ins.MemoryBase == Register.None && ins.MemoryIndex == Register.None && ArgumentLocations.PointerSize == 4 && ins.MemoryDisplacement32 != 0)
            return ReadAddressGlobal(ins.MemoryDisplacement32, MemorySize.UInt32);
        var disp = unchecked((long)ins.MemoryDisplacement64);
        if (ArgumentLocations.PointerSize == 4 && disp > int.MaxValue) disp = unchecked((int)ins.MemoryDisplacement32);
        if (ins.MemoryBase is Register.RSP or Register.ESP && ins.MemoryIndex == Register.None)
        {
            regs.NoteSlotAddressTaken(regs.SlotKey(disp));
            return new StackAddrPlaceholder(regs.SlotKey(disp));
        }
        // Frame-pointer-relative addresses (rbp = rsp - N, then lea rcx,[rbp+d]) are stack slots too.
        if (ins.MemoryIndex == Register.None && ins.MemoryBase != Register.None && regs.Get(ins.MemoryBase) is StackAddrPlaceholder frame)
        {
            regs.NoteSlotAddressTaken(frame.Key + disp);
            return new StackAddrPlaceholder(frame.Key + disp);
        }
        Expr sum = ins.MemoryBase == Register.None ? new ConstExpr(0, ValueKind.I8) : regs.Get(ins.MemoryBase);
        var is32 = ins.Op0Kind == OpKind.Register && ins.Op0Register.IsGPR32();
        if (is32 && sum.Kind == ValueKind.Struct && sum.Type is not null
            && mem.TypeDefOf(sum.Type) is var sumTd and >= 0
            && mem.StructField(sum, sumTd, 0, desiredSize: 4) is { Type: not null } sumF0
            && mem.ValueSize(sumF0.Type) == 4)
        {
            sum = sumF0;
        }
        if (ins.MemoryIndex == Register.None && disp != 0 && mem.ResolveFieldAddress(sum, disp) is { } fieldAddr)
            return fieldAddr;
        // A descriptor marker spilled through a long local (static-fields/klass
        // base) still proves the field address at this displacement.
        if (ins.MemoryIndex == Register.None && disp != 0
            && regs.ProvenanceMarker(sum) is { } markerBase
            && mem.ResolveFieldAddress(markerBase, disp) is { } markerFieldAddr)
            return markerFieldAddr;
        var indexExpr = ins.MemoryIndex == Register.None ? null : regs.Get(ins.MemoryIndex);
        if (indexExpr is not null)
        {
            if (sum.Type is SzArrayTypeSignature arr
                && mem.Load(sum, indexExpr, ins.MemoryIndexScale, disp, mem.ValueSize(arr.BaseType)) is ArrayElementExpr elem)
                return new AddressExpr(elem);
            if (ins.MemoryIndexScale == 1 && indexExpr.Type is SzArrayTypeSignature arrIdx
                && mem.Load(indexExpr, sum, 1, disp, mem.ValueSize(arrIdx.BaseType)) is ArrayElementExpr elemSwapped)
                return new AddressExpr(elemSwapped);
        }
        var arithKind = is32 ? ValueKind.I4 : ValueKind.I8;
        if (ins.MemoryIndex != Register.None)
        {
            Expr idx = regs.Get(ins.MemoryIndex);
            if (ins.MemoryIndexScale > 1) idx = new BinaryExpr(AsmResolver.PE.DotNet.Cil.CilOpCodes.Mul, idx, new ConstExpr(ins.MemoryIndexScale, arithKind), arithKind);
            sum = new BinaryExpr(AsmResolver.PE.DotNet.Cil.CilOpCodes.Add, sum, idx, arithKind);
        }
        return disp == 0 ? sum : new BinaryExpr(AsmResolver.PE.DotNet.Cil.CilOpCodes.Add, sum, new ConstExpr(is32 ? unchecked((int)disp) : disp, arithKind), arithKind);
    }

    public Expr? TryFieldAddress(Expr baseExpr, long disp) => mem.ResolveFieldAddress(baseExpr, disp);

    public Expr? ResolveChunkField(Expr source, int offset, int desiredSize) =>
        source.Type is not null && mem.TypeDefOf(source.Type) is var td and >= 0
            ? (mem.Load(source, null, 1, offset, desiredSize) ?? mem.StructField(source, td, offset, desiredSize: desiredSize))
            : null;

    private PackedLanesExpr? TryReadPackedLanes(long key, int size)
    {
        if (regs.GetSlot(key) is not { } first) return null;
        if (first is PackedLanesExpr existing)
            return existing.TotalSize == size ? existing : null;
        if (first is PackedFloat4Expr or VectorConstExpr or Const128Expr or StructChunkExpr or LocalExpr { Kind: ValueKind.Struct })
            return null;

        var firstWidth = regs.GetSlotWidth(key);
        if (firstWidth <= 0 || firstWidth >= size) return null;

        var parts = new List<PackedLane> { new(0, firstWidth, first) };
        for (var inner = 1; inner < firstWidth; inner++)
            if (regs.GetSlot(key + inner) is not null) return null;

        var off = firstWidth;
        while (off < size)
        {
            if (regs.GetSlot(key + off) is { } partVal)
            {
                if (partVal is PackedLanesExpr) return null;
                var partWidth = regs.GetSlotWidth(key + off);
                if (partWidth <= 0 || off + partWidth > size) return null;
                for (var inner = 1; inner < partWidth; inner++)
                    if (regs.GetSlot(key + off + inner) is not null) return null;
                parts.Add(new PackedLane(off, partWidth, partVal));
                off += partWidth;
            }
            else
            {
                off++;
            }
        }

        if (parts.Count >= 2)
            return new PackedLanesExpr(parts, size);
        if (firstWidth == ArgumentLocations.PointerSize && RegisterTracker.IsPointerSlotValue(first))
            return new PackedLanesExpr(parts, size);
        return null;
    }

    private FieldExpr? ReadRefLikeScalarLane(Expr value, int width)
    {
        var source = value;
        var offset = 0;
        if (value is StructChunkExpr chunk)
        {
            if (chunk.Size < width) return null;
            source = chunk.Source;
            offset = chunk.Offset;
        }
        if (source.Type is ByReferenceTypeSignature || !mem.IsByRefLikeType(source.Type)) return null;

        for (var depth = 0; depth < 6; depth++)
        {
            if (source.Type is null || offset < 0 || offset > mem.ValueSize(source.Type) - width
                || mem.TypeDefOf(source.Type) is not (var typeDef and >= 0)
                || mem.StructField(source, typeDef, offset, stopAtExactField: true) is not FieldExpr { Type: { } fieldType } field)
                return null;
            if (field.Kind is ValueKind.I4 or ValueKind.I8 or ValueKind.Native)
                return mem.ValueSize(fieldType) == width ? field : null;
            if (field.Kind != ValueKind.Struct) return null;
            source = field;
            offset = 0;
        }
        return null;
    }

    internal Expr? ReadNullableHighWord(Expr value)
    {
        if (value is not (LocalExpr or ArgExpr)
            || value.Type is not GenericInstanceTypeSignature { TypeArguments: [var payload] } type
            || type.GenericType.FullName != "System.Nullable`1"
            || Expr.KindOf(payload) != ValueKind.I4 || mem.ValueSize(type) != 8 || mem.ValueSize(payload) != 4
            || mem.StructField(value, mem.TypeDefOf(type), 4, desiredSize: 4) is not FieldExpr { Field.Name.Value: "value" })
            return null;

        var method = new MemberReference(new TypeSpecification(type), "GetValueOrDefault",
            MethodSignature.CreateInstance(new GenericParameterSignature(GenericParameterType.Type, 0)));
        return new NullableHighWordExpr(value, method, corlib.UInt64);
    }

    private sealed class NullableHighWordExpr(Expr value, MemberReference method, TypeSignature type) : Expr
    {
        public override TypeSignature Type => type;
        public override ValueKind Kind => KindOf(type);

        public override void Emit(EmitContext ctx)
        {
            new AddressExpr(value).Emit(ctx);
            ctx.IL.Add(CilOpCodes.Call, method);
            ctx.IL.Add(CilOpCodes.Conv_U8);
        }
    }

    public Expr? TryOffsetArrayElement(AddressExpr addr, long disp) => mem.TryOffsetArrayElement(addr, disp);

    public Expr? TryArrayElementAddress(Expr arrExpr, Expr indexExpr, long disp)
    {
        if (arrExpr.Type is SzArrayTypeSignature arr
            && mem.Load(arrExpr, indexExpr, 1, disp, mem.ValueSize(arr.BaseType)) is ArrayElementExpr elem)
            return new AddressExpr(elem);
        if (indexExpr.Type is SzArrayTypeSignature arrIdx
            && mem.Load(indexExpr, arrExpr, 1, disp, mem.ValueSize(arrIdx.BaseType)) is ArrayElementExpr elemSwapped)
            return new AddressExpr(elemSwapped);
        return null;
    }

    /// <summary>Shape class of a native base text, without carrying any identifier from it.</summary>
    internal static string NativeClass(string text) =>
        text.StartsWith("global_", StringComparison.Ordinal) ? "global"
        : text.StartsWith("*(", StringComparison.Ordinal) ? "deref"
        : text.StartsWith("stack[", StringComparison.Ordinal) ? "stack"
        : text.Length <= 4 ? "register"
        : "other";

    /// <summary>Runtime metadata global (string literal, TypeInfo, MethodInfo…) or a constant from read-only data.</summary>
    public Expr ReadGlobal(ulong va, MemorySize size, string access = "read")
    {
        var fullPointer = size.GetSize() == ArgumentLocations.PointerSize;
        if (fullPointer && InternalCallCache is { } icallCache && icallCache.TryGetValue(va, out var icallMethod))
            return new MarkerExpr(MarkerKind.MethodPointer, icallMethod, $"icall_{icallMethod}",
                usage: new MetadataUsage(0, MetadataUsageKind.MethodDef, icallMethod));
        var reader = sym.Registration.Reader;
        if (fullPointer && sym.TryGetUsage(va, out var u)) return UsageValue(u);
        // Position-independent code (ELF/Clang): `mov rax, [rip+GOT]; mov rsi, [rax]`. The GOT slot holds the address
        // of the runtime-metadata global; both reads stand for the same metadata item, as `mov rsi, [rip+usage]` does.
        if (fullPointer && reader.IsWritableData(va) && sym.TryGetUsage(reader.ReadPointer(va), out var gu))
        {
            var viaGot = UsageValue(gu);
            _gotValues.Add(viaGot);
            return viaGot;
        }
        if (!reader.IsWritableData(va) && reader.IsMapped(va))
        {
            if (size == MemorySize.Float32) return new FloatExpr(BitConverter.Int32BitsToSingle((int)reader.ReadU32(va)), single: true);
            if (size == MemorySize.Float64) return new FloatExpr(BitConverter.Int64BitsToDouble((long)reader.ReadU64(va)), single: false);
            if (size.GetSize() is 4) return new ConstExpr(reader.ReadI32(va), ValueKind.I4);
            if (size.GetSize() is 16)
                return new VectorConstExpr([reader.ReadU32(va), reader.ReadU32(va + 4), reader.ReadU32(va + 8), reader.ReadU32(va + 12)], corlib.Single);
            if (size.GetSize() is 8) return new ConstExpr((long)reader.ReadU64(va), ValueKind.I8);
        }
        else if (size.GetSize() == 1 && reader.IsWritableData(va))
        {
            // s_Il2CppMethodInitialized-style guard bytes (set to 1 after the metadata-init helper ran): runtime state.
            return new MarkerExpr(MarkerKind.InitFlag, -1, $"init_flag_{va - reader.ImageBase:X}");
        }
        {
            // Writable but not file-mapped is BSS: zero in the image, runtime
            // state at run time, never a recoverable constant.
            var valueClass = reader.IsWritableData(va) ? "bss" : "unmapped";
            if (reader.IsMapped(va))
            {
                var v = size.GetSize() >= 8 ? reader.ReadU64(va) : reader.ReadU32(va);
                valueClass = v == 0 ? "zero"
                    : sym.TryGetUsage(v, out _) ? "usage-ptr"
                    : reader.IsExecutable(v) ? "code-ptr"
                    : reader.IsWritableData(v) ? "data-ptr"
                    : reader.IsMapped(v) ? "rodata-ptr"
                    : v < 0x100000 ? "small" : "other";
            }
            ShapeCounters.Hit($"global-read-decline:size{size.GetSize()}:writable{(reader.IsWritableData(va) ? "yes" : "no")}:value={valueClass}");
            // Ceiling detail: distinct-global identity (RVA only) and access
            // form distinguish a few hot runtime cells from a broad pool.
            ShapeCounters.Hit($"global-read-decline-detail:size{size.GetSize()}:value={valueClass}:access={access}"
                + $":rva{(va >= reader.ImageBase ? (va - reader.ImageBase).ToString("X") : "below-base")}");
            // Producer proof obligation: is this cell a metadata-usage slot
            // the scan dropped (adjacent to recovered slots), or runtime
            // state far from every slot with no metadata identity to prove?
            var nearest = sym.NearestUsageDistance(va);
            ShapeCounters.Hit($"global-relation:size{size.GetSize()}:access={access}:value={valueClass}"
                + $":nearest-usage={(nearest is null ? "none" : nearest <= 8 ? "slot" : nearest <= 64 ? "near" : nearest <= 4096 ? "page" : "far")}"
                + $":align{(va % 8 == 0 ? "8" : va % 4 == 0 ? "4" : "other")}");
        }
        return new NativeExpr($"global_{va - reader.ImageBase:X}", size.GetSize() == 4 ? ValueKind.I4 : ValueKind.I8) { Producer = "global-read" };
    }

    /// <summary>Values read through a GOT slot; dereferencing them (<c>[reg+0]</c>) yields the same metadata item.</summary>
    private readonly HashSet<Expr> _gotValues = new(ReferenceEqualityComparer.Instance);

    /// <summary>Addresses of global runtime-metadata slots computed by <c>lea</c>; one <c>[reg+0]</c> read yields the metadata item.</summary>
    private readonly Dictionary<Expr, MetadataUsage> _slotUsage = new(ReferenceEqualityComparer.Instance);

    private Expr ReadAddressGlobal(ulong va, MemorySize size)
    {
        if (sym.TryGetUsage(va, out var u))
        {
            var slot = UsageValue(u);
            _slotUsage[slot] = u;
            return slot;
        }
        var value = ReadGlobal(va, size, "lea");
        if (value is ConstExpr constant && !sym.Registration.Reader.IsExecutable(va))
            constant.DataAddress = va;
        return value;
    }

    private Expr UsageValue(MetadataUsage u) => UsageValue(sym, corlib, u);

    internal static Expr UsageValue(NativeSymbolizer sym, CorLibTypeFactory corlib, MetadataUsage u) => u.Kind switch
    {
        MetadataUsageKind.StringLiteral => new StringExpr(sym.Metadata.GetStringLiteral(u.Index), corlib.String),
        MetadataUsageKind.TypeInfo or MetadataUsageKind.Il2CppType => new MarkerExpr(
            u.Kind == MetadataUsageKind.TypeInfo ? MarkerKind.TypeInfo : MarkerKind.Il2CppType,
            sym.Registration.TryGetType(u.Index, out var t) ? sym.Names.ResolveTypeDefIndex(t) : -1, sym.DescribeUsage(u), usage: u),
        MetadataUsageKind.FieldInfo or MetadataUsageKind.FieldRva => new MarkerExpr(MarkerKind.FieldInfo, u.Index, sym.DescribeUsage(u), usage: u),
        _ => new MarkerExpr(MarkerKind.MethodInfo, u.Index, sym.DescribeUsage(u), usage: u),
    };
}
