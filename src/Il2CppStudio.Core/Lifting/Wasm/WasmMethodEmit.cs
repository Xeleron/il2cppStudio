using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Registration;
using WasmDisassembler;

namespace Il2CppStudio.Core.Lifting.Wasm;

/// <summary>
/// Interprets one wasm function body and emits the equivalent CIL. The operand stack is symbolic: a value is an
/// expression tree that is only emitted where a statement consumes it (a store, call, branch condition or return).
/// As a consequence the CIL stack is empty at every wasm control-flow boundary, which makes structured branches,
/// <c>br_table</c> and block results plain labels plus typed locals.
/// </summary>
internal sealed partial class WasmMethodEmit(
    WasmLifter owner, EmitContext ctx, CilMethodBody body, MethodDefinition method, MethodShape shape,
    MemoryResolver? mem)
{
    private const byte TI32 = 0x7F, TI64 = 0x7E, TF32 = 0x7D, TF64 = 0x7C, TV128 = 0x7B, TVoid = 0x40;

    private readonly CorLibTypeFactory _f = ctx.Module.CorLibTypeFactory;
    private readonly GlobalMetadata _md = owner?.Symbolizer.Metadata!;
    private readonly Il2CppRegistration _reg = owner?.Symbolizer.Registration!;
    private readonly ModuleDefinition _module = ctx.Module;
    private readonly StubAssemblyBuilder _stubs = owner?.Stubs!;
    private readonly MethodShape _shape = shape;
    private readonly MemoryResolver _mem = mem!;

    private readonly List<WValue> _stack = [];
    private readonly List<BlockFrame> _frames = [];
    private readonly Dictionary<int, CilLocalVariable> _locals = [];          // wasm local (non-parameter) → CIL local
    private readonly Dictionary<int, CilLocalVariable[]> _v128Locals = [];    // v128 local → 4 scalar lane CIL locals
    private readonly Dictionary<CilLocalVariable, CilLocalVariable[]> _v128BlockLocals = [];
    private readonly HashSet<CilLocalVariable> _structPtrBlockLocals = [];
    private readonly HashSet<CilLocalVariable> _immutableSnapshots = [];
    private readonly Dictionary<int, Expr> _paramValue = [];                 // wasm local → the value it starts with
    private readonly Dictionary<int, Expr> _subst = [];                      // wasm local → pure substitutable value
    private readonly Dictionary<int, TypeSignature?> _localPointee = [];      // wasm local holding a raw struct pointer
    private readonly Dictionary<int, int> _localDisp = [];                   // wasm local → byte displacement on _subst
    private readonly Dictionary<int, TypeSignature> _localKnownType = [];    // flow-sensitive CLR type when a local cannot split
    private readonly Dictionary<int, ArrayPtrLocal> _arrayPtrLocals = [];    // persistent (array, index) backing for array-element pointer locals
    private readonly Dictionary<int, int> _setCount = [];
    private readonly Dictionary<int, FrameSlotState> _slots = [];
    private CilLocalVariable? _retBuf;
    private int _frameBase = -1;
    private int _frameSize;
    private int _spGlobal = -1;
    private int _start;
    private bool _reachable = true;
    private WasmFuncType _sig = new([], []);
    private List<byte> _declaredLocals = [];
    private List<WasmInstruction> _insns = [];
    private int[] _matchEnd = [];
    private int _currentPc;

    public int Unresolved { get; private set; }
    public int Elided { get; private set; }

    // ------------------------------------------------------------------ driver

    public void Run(WasmFuncType sig, List<byte> declaredLocals, List<WasmInstruction> insns)
    {
        _sig = sig;
        _declaredLocals = declaredLocals;
        _insns = insns;
        BuildMatchEnds(insns);
        MapParameters(declaredLocals.Count);
        DetectFrameBase();

        for (var i = _start; i < insns.Count; i++)
        {
            _currentPc = i;
            var ins = insns[i];
            if (!_reachable && ins.Mnemonic is not (WasmMnemonic.Block or WasmMnemonic.Loop or WasmMnemonic.If
                or WasmMnemonic.Else or WasmMnemonic.End or WasmMnemonic.Try or WasmMnemonic.TryTable
                or WasmMnemonic.Catch or WasmMnemonic.CatchAll or WasmMnemonic.Delegate))
                continue;
            Step(ins, ref i);
        }

        if (_frames.Count != 0) throw new WasmUnsupportedException("unbalanced control flow (missing end)");
        if (_reachable) EmitReturn();
    }

    private void BuildMatchEnds(List<WasmInstruction> insns)
    {
        _matchEnd = new int[insns.Count];
        Array.Fill(_matchEnd, insns.Count - 1);
        var stack = new Stack<(int OpenPc, List<int>? Clauses)>();
        for (var k = 0; k < insns.Count; k++)
        {
            var m = insns[k].Mnemonic;
            if (m is WasmMnemonic.Block or WasmMnemonic.Loop or WasmMnemonic.If or WasmMnemonic.Try or WasmMnemonic.TryTable)
            {
                stack.Push((k, null));
            }
            else if (m is WasmMnemonic.Else or WasmMnemonic.Catch or WasmMnemonic.CatchAll && stack.Count > 0)
            {
                var top = stack.Pop();
                var clauses = top.Clauses ?? [];
                clauses.Add(k);
                stack.Push((top.OpenPc, clauses));
            }
            else if (m is WasmMnemonic.End or WasmMnemonic.Delegate && stack.Count > 0)
            {
                var (openPc, clauses) = stack.Pop();
                _matchEnd[openPc] = k;
                if (clauses is not null)
                    foreach (var cp in clauses)
                        _matchEnd[cp] = k;
            }
        }
    }

    private void MapParameters(int declaredLocalCount)
    {
        var pos = 0;
        if (_shape.HasReturnBuffer)
        {
            _retBuf = NewLocal(_shape.ReturnType);
            _paramValue[pos++] = new AddressExpr(new LocalExpr(_retBuf));
        }
        if (!_shape.IsStatic)
        {
            var declType = _stubs.TypeRefFor(_module, _md.Methods[_shape.MethodIndex].DeclaringType)
                           ?? throw new WasmUnsupportedException("declaring type cannot be referenced");
            var thisType = declType.ToTypeSignature(_shape.DeclaringIsValueType);
            _paramValue[pos++] = _shape.DeclaringIsValueType
                ? new ThisStructExpr(thisType)
                : new ArgExpr(method.Parameters.ThisParameter!, thisType);
        }
        for (var p = 0; p < _shape.Parameters.Count && p < method.Parameters.Count && pos < _sig.ParameterCount; p++, pos++)
        {
            var type = _shape.Parameters[p];
            var parameter = method.Parameters[p];
            if (type is ByReferenceTypeSignature byRef)
            {
                var addr = new ArgExpr(parameter, type);
                _paramValue[pos] = Expr.KindOf(byRef.BaseType) == ValueKind.Struct
                    ? new IndirectStructExpr(byRef.BaseType, addr)
                    : new IndirectExpr(addr, byRef.BaseType);
                _localPointee[pos] = byRef.BaseType;
            }
            else if (Expr.KindOf(type) == ValueKind.Struct)
            {
                _paramValue[pos] = new ArgExpr(parameter, type);   // CIL passes the struct by value; &arg is its address
                _localPointee[pos] = type;
            }
            else
            {
                _paramValue[pos] = new ArgExpr(parameter, type);
            }
        }
        // Trailing const MethodInfo*: consumed by calls, never read by the body.
        // Stored in _subst (not _paramValue) so reusing this slot as a scratch local clears it cleanly.
        if (pos < _sig.ParameterCount) _subst[pos] = new ConstExpr(0, ValueKind.I4);

        for (var i = 0; i < _insns.Count; i++)
        {
            if (_insns[i].Mnemonic is not (WasmMnemonic.LocalSet or WasmMnemonic.LocalTee)) continue;
            var local = (int)Convert.ToUInt32(_insns[i].Operands[0]);
            _setCount[local] = _setCount.GetValueOrDefault(local) + 1;
        }
        _ = declaredLocalCount;
    }

    /// <summary>Recognizes IL2CPP/Emscripten stack-frame prologues on upstream clang (5-insn) or fastcomp (6-insn).</summary>
    private void DetectFrameBase()
    {
        _start = 0;
        _spGlobal = owner is null || owner.Image.IsSplitFunctionTable ? -1 : 0;
        if (_insns.Count >= 5
            && _insns[0].Mnemonic == WasmMnemonic.GlobalGet
            && _insns[1].Mnemonic == WasmMnemonic.I32Const
            && _insns[2].Mnemonic is (WasmMnemonic.I32Sub or WasmMnemonic.I32Add)
            && _insns[3].Mnemonic is (WasmMnemonic.LocalTee or WasmMnemonic.LocalSet)
            && _insns[4].Mnemonic == WasmMnemonic.GlobalSet
            && Convert.ToUInt32(_insns[0].Operands[0]) == Convert.ToUInt32(_insns[4].Operands[0]))
        {
            var delta = (int)Convert.ToInt64(_insns[1].Operands[0]);
            var valid = _insns[2].Mnemonic == WasmMnemonic.I32Sub ? delta > 0 : delta < 0;
            if (valid)
            {
                _spGlobal = (int)Convert.ToUInt32(_insns[0].Operands[0]);
                _frameBase = (int)Convert.ToUInt32(_insns[3].Operands[0]);
                _frameSize = _insns[2].Mnemonic == WasmMnemonic.I32Sub ? delta : -delta;
                _subst[_frameBase] = new FrameAddrExpr(0);
                _start = 5;
                return;
            }
        }
        if (_insns.Count >= 6
            && _insns[0].Mnemonic == WasmMnemonic.GlobalGet
            && _insns[1].Mnemonic is (WasmMnemonic.LocalTee or WasmMnemonic.LocalSet)
            && _insns[2].Mnemonic == WasmMnemonic.GlobalGet
            && _insns[3].Mnemonic == WasmMnemonic.I32Const
            && _insns[4].Mnemonic is (WasmMnemonic.I32Add or WasmMnemonic.I32Sub)
            && _insns[5].Mnemonic == WasmMnemonic.GlobalSet
            && Convert.ToUInt32(_insns[0].Operands[0]) == Convert.ToUInt32(_insns[2].Operands[0])
            && Convert.ToUInt32(_insns[0].Operands[0]) == Convert.ToUInt32(_insns[5].Operands[0]))
        {
            _spGlobal = (int)Convert.ToUInt32(_insns[0].Operands[0]);
            _frameBase = (int)Convert.ToUInt32(_insns[1].Operands[0]);
            var delta = (int)Convert.ToInt64(_insns[3].Operands[0]);
            _frameSize = _insns[4].Mnemonic == WasmMnemonic.I32Sub ? -delta : delta;
            _subst[_frameBase] = new FrameAddrExpr(0);
            _start = 6;
        }
    }

    // ------------------------------------------------------------------ stack helpers

    private WValue Pop()
    {
        if (_stack.Count == 0) throw new WasmUnsupportedException("wasm operand stack underflow");
        var v = _stack[^1];
        _stack.RemoveAt(_stack.Count - 1);
        return v;
    }

    private WValue Peek(int fromTop)
    {
        if (_stack.Count <= fromTop) throw new WasmUnsupportedException("wasm operand stack underflow");
        return _stack[_stack.Count - 1 - fromTop];
    }

    private void Push(WValue v) => _stack.Add(v);

    private void Push(Expr e, byte wasm) => _stack.Add(new WValue(e, wasm));

    private void TrimStack(int baseHeight)
    {
        var target = Math.Max(0, baseHeight);
        if (_stack.Count > target) _stack.RemoveRange(target, _stack.Count - target);
    }

    private static byte WasmOf(ValueKind k) => k switch
    {
        ValueKind.I8 => TI64,
        ValueKind.R4 => TF32,
        ValueKind.R8 => TF64,
        _ => TI32,
    };

    private static ValueKind KindOf(byte wasm) => wasm switch
    {
        TI64 => ValueKind.I8,
        TF32 => ValueKind.R4,
        TF64 => ValueKind.R8,
        _ => ValueKind.I4,
    };

    private TypeSignature TypeOf(byte wasm) => wasm switch
    {
        TI64 => _f.Int64,
        TF32 => _f.Single,
        TF64 => _f.Double,
        _ => _f.Int32,
    };

    private Expr As(WValue v, ValueKind kind)
    {
        if (v.Expr.Kind == kind) return v.Expr;
        return new ConvExpr(v.Expr, kind switch
        {
            ValueKind.I4 => _f.Int32,
            ValueKind.I8 => _f.Int64,
            ValueKind.R4 => _f.Single,
            ValueKind.R8 => _f.Double,
            ValueKind.Native => _f.IntPtr,
            _ => TypeOf(v.Wasm),
        });
    }

    private Expr As(WValue v, byte wasm)
    {
        var kind = KindOf(wasm);
        if (v.Expr.Kind == kind) return v.Expr;
        return new ConvExpr(v.Expr, TypeOf(wasm));
    }

    private CilLocalVariable NewLocal(TypeSignature type)
    {
        var local = new CilLocalVariable(type);
        body.LocalVariables.Add(local);
        return local;
    }

    private CilLocalVariable Temp(byte wasm)
    {
        _temps ??= [];
        var key = wasm;
        if (_temps.TryGetValue(key, out var t)) return t;
        t = NewLocal(TypeOf(wasm));
        _temps[key] = t;
        return t;
    }

    private Dictionary<byte, CilLocalVariable>? _temps;

    private void EmitReturn()
    {
        var ret = _shape.ReturnType;
        if (_shape.HasReturnBuffer) { ctx.IL.Add(CilOpCodes.Ldloc, _retBuf!); ctx.IL.Add(CilOpCodes.Ret); return; }
        if (Expr.KindOf(ret) == ValueKind.Void) { ctx.IL.Add(CilOpCodes.Ret); return; }
        if (_stack.Count == 0) { EmitDefault(ret); ctx.IL.Add(CilOpCodes.Ret); return; }
        var v = Pop();
        Expr.EmitAs(ctx, v.Expr, ret);
        ctx.IL.Add(CilOpCodes.Ret);
    }

    private void EmitDefault(TypeSignature ret)
    {
        var kind = Expr.KindOf(ret);
        if (kind is ValueKind.R4 or ValueKind.R8)
            ctx.IL.Add(kind == ValueKind.R4 ? CilOpCodes.Ldc_R4 : CilOpCodes.Ldc_R8, kind == ValueKind.R4 ? 0f : 0d);
        else if (kind == ValueKind.I8) ctx.IL.Add(CilOpCodes.Ldc_I8, 0L);
        else if (kind == ValueKind.Ref) ctx.IL.Add(CilOpCodes.Ldnull);
        else ctx.IL.Add(CilOpCodes.Ldc_I4_0);
    }

    // ------------------------------------------------------------------ frame slots

    private sealed class FrameAddrExpr(int offset) : Expr
    {
        public int Offset { get; } = offset;
        public override ValueKind Kind => ValueKind.I4;
        public override void Emit(EmitContext ctx) =>
            throw new WasmUnsupportedException($"stack frame address +0x{Offset:X} escaped without a value access");
    }

    private sealed class FramePairExpr(Expr low, Expr high, int halfSize = 4) : Expr
    {
        public Expr Low { get; } = low;
        public Expr High { get; } = high;
        public int HalfSize { get; } = halfSize;
        public override ValueKind Kind => HalfSize == 4 ? ValueKind.I8 : ValueKind.I4;
        public override void Emit(EmitContext ctx)
        {
            var f = ctx.Module.CorLibTypeFactory;
            if (HalfSize == 4)
            {
                Expr.EmitAs(ctx, Low, f.Int32);
                ctx.IL.Add(CilOpCodes.Conv_U8);
                Expr.EmitAs(ctx, High, f.Int32);
                ctx.IL.Add(CilOpCodes.Conv_U8);
                ctx.IL.Add(CilOpCodes.Ldc_I4, 32);
                ctx.IL.Add(CilOpCodes.Shl);
                ctx.IL.Add(CilOpCodes.Or);
            }
            else
            {
                Expr.EmitAs(ctx, Low, f.Int32);
                ctx.IL.Add(CilOpCodes.Ldc_I4, 0xFF);
                ctx.IL.Add(CilOpCodes.And);
                Expr.EmitAs(ctx, High, f.Int32);
                ctx.IL.Add(CilOpCodes.Ldc_I4, 0xFF);
                ctx.IL.Add(CilOpCodes.And);
                ctx.IL.Add(CilOpCodes.Ldc_I4, 8);
                ctx.IL.Add(CilOpCodes.Shl);
                ctx.IL.Add(CilOpCodes.Or);
            }
        }
        public override string Describe() => $"pair{HalfSize}({Low.Describe()}, {High.Describe()})";
    }

    private bool TrySplitStructChunkToPair(StructChunkExpr chunk, out Expr lo, out Expr hi, out int halfSize)
    {
        lo = null!;
        hi = null!;
        halfSize = 0;
        if (_mem is null || chunk.Size is not (8 or 2)) return false;
        halfSize = chunk.Size / 2;
        var srcType = chunk.Source.Type;
        if (srcType is null) return false;
        var td = _mem.TypeDefOf(srcType);
        if (td < 0 || _md.TypeDefinitions[td].IsEnum) return false;

        var f0 = _mem.StructField(chunk.Source, td, chunk.Offset, desiredSize: halfSize);
        var f1 = _mem.StructField(chunk.Source, td, chunk.Offset + halfSize, desiredSize: halfSize);
        if (f0?.Type is not { } t0 || f1?.Type is not { } t1) return false;
        if (_mem.ValueSize(t0) != halfSize || _mem.ValueSize(t1) != halfSize) return false;
        if (Expr.KindOf(t0) is ValueKind.Struct or ValueKind.Void || Expr.KindOf(t1) is ValueKind.Struct or ValueKind.Void) return false;

        var l0 = NewLocal(t0);
        var l1 = NewLocal(t1);
        Expr.EmitAs(ctx, f0, t0);
        ctx.IL.Add(CilOpCodes.Stloc, l0);
        Expr.EmitAs(ctx, f1, t1);
        ctx.IL.Add(CilOpCodes.Stloc, l1);
        lo = new LocalExpr(l0);
        hi = new LocalExpr(l1);
        return true;
    }

    private FrameSlotState? StructSlotCovering(int offset) =>
        _slots.Values.FirstOrDefault(s => s.StructType is not null && offset >= s.Offset && offset < s.Offset + s.Size);

    private FrameSlotState? ExactSlot(int offset) => _slots.GetValueOrDefault(offset);

    private FrameSlotState ScalarSlot(int offset, byte wasm, int size)
    {
        if (_slots.TryGetValue(offset, out var existing))
        {
            var want = KindOf(wasm);
            if (existing.StructType is null && existing.Local is not null
                && (Expr.KindOf(existing.Local.VariableType) == want || Expr.KindOf(existing.Local.VariableType) == ValueKind.Ref))
                return existing;
        }
        var state = new FrameSlotState(offset) { Size = size, Local = NewLocal(TypeOf(wasm)), ScalarUsed = true };
        _slots[offset] = state;
        return state;
    }

    /// <summary>The struct lvalue stored at <paramref name="offset"/>, creating the slot and its local on first use.</summary>
    private Expr StructLValue(int offset, TypeSignature type, bool preserveExisting = false)
    {
        if (StructSlotCovering(offset) is { } covering)
        {
            var fieldOffset = offset - covering.Offset;
            if (fieldOffset == 0 && SignatureComparer.Default.Equals(covering.StructType, type)) return new LocalExpr(covering.Local!);
            if (fieldOffset > 0 && _mem.StructField(new LocalExpr(covering.Local!), _mem.TypeDefOf(covering.StructType!), fieldOffset) is FieldExpr inner)
                return inner;
        }
        var size = _mem.ValueSize(type);
        var overlapping = _slots.Where(kv => kv.Value.Offset < offset + size && offset < kv.Value.Offset + kv.Value.Size).ToList();
        var preserved = preserveExisting
            ? overlapping.Select(kv => kv.Value).Where(s => s.StructType is null && s.ScalarUsed && s.Local is not null).OrderBy(s => s.Offset).ToList()
            : [];
        foreach (var kv in overlapping) _slots.Remove(kv.Key);
        var state = new FrameSlotState(offset) { Size = size, StructType = type, Local = NewLocal(type) };
        _slots[offset] = state;
        if (preserved.Count > 0)
        {
            var destTd = _mem.TypeDefOf(type);
            var localExpr = new LocalExpr(state.Local);
            foreach (var s in preserved)
            {
                var rel = s.Offset - offset;
                if (rel < 0 || rel >= size) continue;
                var destField = destTd >= 0 ? _mem.StructField(localExpr, destTd, rel) : null;
                Expr srcExpr = s.ConstBits is { } cb && (destField?.Type is { } dt ? Expr.KindOf(dt) is ValueKind.R4 or ValueKind.R8 or ValueKind.I4 : Expr.KindOf(s.Local!.VariableType) is ValueKind.I4 or ValueKind.I8)
                    ? new ConstExpr(cb, ValueKind.I4, true)
                    : new LocalExpr(s.Local!);
                _mem.Store(ctx, new AddressExpr(localExpr), null, 0, rel, s.Size, srcExpr);
            }
        }
        return new LocalExpr(state.Local);
    }

    private bool TryReadFrameValue(int offset, TypeSignature boxSig, out Expr? value)
    {
        value = null;
        if (!_slots.TryGetValue(offset, out var slot) || slot.Local is null) return false;
        if (slot.StructType is not null)
        {
            if (!SignatureComparer.Default.Equals(slot.StructType, boxSig)) return false;
            value = new LocalExpr(slot.Local);
            return true;
        }
        var expectedSize = _mem.ValueSize(boxSig);
        var targetKind = Expr.KindOf(boxSig);
        var sizeCompatible = slot.Size == expectedSize
            || (targetKind == ValueKind.I4 && expectedSize is 1 or 2 or 4 && slot.Size is 1 or 2 or 4);
        if (!sizeCompatible) return false;
        if (slot.ConstBits is { } cb)
        {
            if (targetKind == ValueKind.R4) { value = new FloatExpr(BitConverter.Int32BitsToSingle(cb), true); return true; }
            if (targetKind == ValueKind.I4) { value = new ConstExpr(cb, ValueKind.I4); return true; }
        }
        if (Expr.KindOf(slot.Local.VariableType) != targetKind) return false;
        value = new LocalExpr(slot.Local);
        return true;
    }

    private Expr FrameLoad(int offset, int size, byte wasm)
    {
        if (StructSlotCovering(offset) is { } covering)
        {
            var rel = offset - covering.Offset;
            var loaded = _mem.Load(new AddressExpr(new LocalExpr(covering.Local!)), null, 0, rel, size);
            if (loaded is not null) return loaded;
            throw new WasmUnsupportedException($"stack +0x{offset:X} (size {size}) is not a field of the {covering.StructType!.Name} at +0x{covering.Offset:X}");
        }
        if (_slots.TryGetValue(offset, out var ptrSlot) && ptrSlot.FrameAddrTarget is { } targetOff)
            return new FrameAddrExpr(targetOff);
        if (size == 8 && _slots.TryGetValue(offset, out var lo) && lo.StructType is null && lo.Size == 4 && lo.Local is not null
            && _slots.TryGetValue(offset + 4, out var hi) && hi.StructType is null && hi.Size == 4 && hi.Local is not null)
        {
            Expr loExpr = lo.ConstBits is { } lb ? new ConstExpr(lb, ValueKind.I4, true) : new LocalExpr(lo.Local);
            Expr hiExpr = hi.ConstBits is { } hb ? new ConstExpr(hb, ValueKind.I4, true) : new LocalExpr(hi.Local);
            return new FramePairExpr(loExpr, hiExpr);
        }
        if (_slots.TryGetValue(offset, out var existing) && existing.StructType is null && existing.Size == size && existing.Local is not null)
            return existing.ConstBits is { } cb && wasm == TF32
                ? new FloatExpr(BitConverter.Int32BitsToSingle(cb), true)
                : new LocalExpr(existing.Local);
        return new LocalExpr(ScalarSlot(offset, wasm, size).Local!);
    }

    private void FrameStore(int offset, int size, WValue value)
    {
        if (StructSlotCovering(offset) is { } covering)
        {
            if (value.Expr is FramePairExpr pair)
            {
                FrameStore(offset, 4, new WValue(pair.Low, WasmOf(pair.Low.Kind)));
                FrameStore(offset + 4, 4, new WValue(pair.High, WasmOf(pair.High.Kind)));
                return;
            }
            if (!_mem.Store(ctx, new AddressExpr(new LocalExpr(covering.Local!)), null, 0, offset - covering.Offset, size, value.Expr))
                throw new WasmUnsupportedException($"cannot store into stack slot +0x{offset:X} of {covering.StructType!.Name}");
            return;
        }
        if (value.Expr is FrameAddrExpr fa)
        {
            _slots[offset] = new FrameSlotState(offset) { Size = size, FrameAddrTarget = fa.Offset };
            return;
        }
        if (value.Expr is MarkerExpr { Marker: MarkerKind.TypeInfo, Usage: { Kind: MetadataUsageKind.TypeInfo } u })
        {
            _slots[offset] = new FrameSlotState(offset) { Size = size, BoxedTypeInfo = u.Index };
            return;
        }
        if (value.Expr is FramePairExpr fp)
        {
            var hs = fp.HalfSize;
            FrameStore(offset, hs, new WValue(fp.Low, WasmOf(fp.Low.Kind)));
            FrameStore(offset + hs, hs, new WValue(fp.High, WasmOf(fp.High.Kind)));
            return;
        }
        if (value.Expr is StructChunkExpr chunk)
        {
            var srcTd = _mem.TypeDefOf(chunk.Source.Type);
            if (srcTd >= 0 && StoreChunkToScalarSlots(offset, chunk.Source, srcTd, chunk.Offset, chunk.Size, 0, 0))
                return;
        }
        var effectiveWasm = value.Expr.Kind == ValueKind.R4 ? TF32 : value.Wasm;
        if (size <= 4 && effectiveWasm == TI64) effectiveWasm = TI32;
        if (_slots.TryGetValue(offset, out var cur) && cur.StructType is null
            && (cur.Size != size || cur.Local is null || cur.FrameAddrTarget is not null || cur.BoxedTypeInfo is not null
                || Expr.KindOf(cur.Local.VariableType) != KindOf(effectiveWasm)))
            _slots.Remove(offset);
        var slot = ScalarSlot(offset, effectiveWasm, size);
        slot.FrameAddrTarget = null;
        slot.BoxedTypeInfo = null;
        slot.ConstBits = value.Expr is ConstExpr c && (size == 4 || c.Value == 0) ? unchecked((int)c.Value) : null;
        Expr.EmitAs(ctx, value.Expr, slot.Local!.VariableType);
        ctx.IL.Add(CilOpCodes.Stloc, slot.Local);
    }

    private bool StoreChunkToScalarSlots(int baseFrameOffset, Expr src, int srcTd, int chunkStart, int chunkSize, int relBase, int depth)
    {
        if (depth > 6) return false;
        var chunkEnd = chunkStart + chunkSize;
        var any = false;
        foreach (var f in _mem.FieldsOf(srcTd))
        {
            if (f.IsStatic || f.DeclaringTypeDef != srcTd) continue;
            var ft = _mem.FieldType(f, src.Type);
            var fSize = _mem.ValueSize(ft);
            var absStart = relBase + f.Offset;
            var absEnd = absStart + fSize;
            if (absEnd <= chunkStart || absStart >= chunkEnd) continue;
            if (_mem.FieldRef(f) is not { } fr) continue;
            var fe = new FieldExpr(src, fr, ft);
            var innerTd = _mem.TypeDefOf(ft);
            if (Expr.KindOf(ft) == ValueKind.Struct && innerTd >= 0 && !_md.TypeDefinitions[innerTd].IsEnum)
            {
                any |= StoreChunkToScalarSlots(baseFrameOffset, fe, innerTd, chunkStart, chunkSize, absStart, depth + 1);
            }
            else if (absStart >= chunkStart)
            {
                FrameStore(baseFrameOffset + (absStart - chunkStart), fSize, new WValue(fe, WasmOf(Expr.KindOf(ft))));
                any = true;
            }
        }
        return any;
    }

    // ------------------------------------------------------------------ memory access

    private static Expr AddDisp(Expr e, int disp) =>
        disp == 0 ? e : new BinaryExpr(CilOpCodes.Add, e, new ConstExpr(disp, ValueKind.I4), ValueKind.I4);

    private Expr? LoadFrom(WValue b, int size, int extra = 0)
    {
        var disp = b.Disp + extra;
        if (b.Expr is FrameAddrExpr fa) return FrameLoad(fa.Offset + disp, size, b.Wasm);
        if (b.Expr is NativeExpr) return b.Expr;
        if (b.Pointee is { } pointee)
        {
            if (Expr.KindOf(pointee) == ValueKind.Struct)
                return _mem?.Load(new IndirectStructExpr(pointee, b.Expr), null, 0, disp, size);
            if (disp != 0) return new IndirectExpr(AddDisp(b.Expr, disp), pointee);
            return new IndirectExpr(b.Expr, pointee);
        }
        if (b.Expr is IndirectStructExpr)
            return _mem?.Load(b.Expr, null, 0, disp, size);
        if (b.Expr is AddressExpr or MarkerExpr)
            return _mem?.Load(b.Expr, null, 0, disp, size);
        if (_mem is not null && b.Expr is BinaryExpr
            && TryDecomposeArrayAddress(b.Expr, disp, out var arrLoadExpr, out var arrLoadIdx, out var arrLoadScale, out var arrLoadDisp))
        {
            if (_mem.Load(arrLoadExpr, arrLoadIdx, arrLoadScale, arrLoadDisp, size) is { } arrLoaded)
                return arrLoaded;
        }
        if (b.Expr.Type is { } type && Expr.KindOf(type) == ValueKind.Struct)
            return _mem?.Load(new AddressExpr(b.Expr), null, 0, disp, size);
        return _mem?.Load(b.Expr, null, 0, disp, size);
    }

    private bool StoreTo(WValue b, int size, WValue value)
    {
        var disp = b.Disp;
        if (b.Expr is FrameAddrExpr fa) { FrameStore(fa.Offset + disp, size, value); return true; }
        if (b.Expr is NativeExpr) return false;
        if (value.Expr is FramePairExpr fp && size == fp.HalfSize * 2)
            return StoreTo(b, fp.HalfSize, new WValue(fp.Low, WasmOf(fp.Low.Kind)))
                && StoreTo(b.WithDisp(fp.HalfSize), fp.HalfSize, new WValue(fp.High, WasmOf(fp.High.Kind)));
        if (_mem is not null && b.Expr is BinaryExpr
            && TryDecomposeArrayAddress(b.Expr, disp, out var arrStoreExpr, out var arrStoreIdx, out var arrStoreScale, out var arrStoreDisp))
        {
            if (_mem.Store(ctx, arrStoreExpr, arrStoreIdx, arrStoreScale, arrStoreDisp, size, value.Expr))
                return true;
        }
        if (b.Pointee is { } pointee)
        {
            if (Expr.KindOf(pointee) == ValueKind.Struct)
                return _mem is not null && _mem.Store(ctx, new IndirectStructExpr(pointee, b.Expr), null, 0, disp, size, value.Expr);
            if (disp != 0) throw new WasmUnsupportedException($"store through a displaced {pointee.Name} pointer");
            value.Expr.Emit(ctx);
            ctx.IL.Add(CilOpCodes.Stloc, Temp(WasmOf(value.Expr.Kind)));
            var tmp = Temp(WasmOf(value.Expr.Kind));
            var local = tmp;
            // re-emit in [address, value] order
            b.Expr.Emit(ctx);
            ctx.IL.Add(CilOpCodes.Ldloc, local);
            IndirectExpr.EmitStore(ctx, pointee);
            return true;
        }
        if (b.Expr is IndirectStructExpr || b.Expr.Type is { } t && Expr.KindOf(t) == ValueKind.Struct)
            return _mem is not null && _mem.Store(ctx, b.Expr is IndirectStructExpr ? b.Expr : new AddressExpr(b.Expr), null, 0, disp, size, value.Expr);
        if (b.Expr is NewObjExpr { IsMaterialized: false } pendingObj)
        {
            var mat = pendingObj.Materialize(ctx);
            ReplaceWasmValue(pendingObj, mat);
            b = new WValue(mat, b.Wasm) { Pointee = b.Pointee, Disp = b.Disp };
        }
        if (_mem is not null && _mem.Store(ctx, b.Expr, null, 0, disp, size, value.Expr)) return true;
        if (b.Expr is AddressExpr addr && disp == 0)
        {
            addr.Emit(ctx);
            value.Expr.Emit(ctx);
            IndirectExpr.EmitStore(ctx, addr.Target.Type ?? _f.Int32);
            return true;
        }
        return false;
    }

    /// <summary>A <c>local.get</c> value: its stored expression, a substituted pure value, or a typed local read.</summary>
    private WValue ReadLocal(int index)
    {
        if (_subst.TryGetValue(index, out var subst)) return new WValue(subst, LocalWasm(index)) { Pointee = _localPointee.GetValueOrDefault(index), Disp = _localDisp.GetValueOrDefault(index) };
        if (_arrayPtrLocals.TryGetValue(index, out var ap))
        {
            var elemOff = new BinaryExpr(CilOpCodes.Mul, new LocalExpr(ap.IndexLocal), new ConstExpr(ap.ElemScale, ValueKind.I4), ValueKind.I4);
            var withBase = new BinaryExpr(CilOpCodes.Add, new LocalExpr(ap.ArrayLocal), elemOff, ValueKind.I4);
            var reconstructed = new BinaryExpr(CilOpCodes.Add, withBase, new ConstExpr(_mem.ArrayDataOffset + ap.ExtraDisp, ValueKind.I4), ValueKind.I4);
            return new WValue(reconstructed, TI32) { Disp = _localDisp.GetValueOrDefault(index) };
        }
        if (_paramValue.TryGetValue(index, out var param))
        {
            var pointee = _localPointee.GetValueOrDefault(index);
            if (param is IndirectStructExpr) return new WValue(param, TI32);
            if (pointee is not null) return new WValue(param is IndirectExpr ie ? ie.Pointer : param, TI32) { Pointee = pointee };
            return new WValue(param, WasmOf(param.Kind));
        }
        if (_v128Locals.TryGetValue(index, out var vLocs))
            return new WValue(new WasmV128Expr([new LocalExpr(vLocs[0]), new LocalExpr(vLocs[1]), new LocalExpr(vLocs[2]), new LocalExpr(vLocs[3])]), TV128);
        var local = LocalFor(index);
        var p = _localPointee.GetValueOrDefault(index);
        if (p is not null) return new WValue(new LocalExpr(local), TI32) { Pointee = p };
        if (Expr.KindOf(local.VariableType) == ValueKind.Struct) return new WValue(new LocalExpr(local), TI32);
        if (_localKnownType.TryGetValue(index, out var knownType)
            && !SignatureComparer.Default.Equals(local.VariableType, knownType))
        {
            if (Expr.KindOf(local.VariableType) == ValueKind.Ref && Expr.KindOf(knownType) == ValueKind.Ref)
                return new WValue(new LocalCastExpr(local, knownType), TI32);
            return new WValue(new ConvExpr(new LocalExpr(local), knownType), WasmOf(Expr.KindOf(knownType)));
        }
        return new WValue(new LocalExpr(local), WasmOf(Expr.KindOf(local.VariableType)));
    }

    private sealed class LocalCastExpr(CilLocalVariable local, TypeSignature knownType) : Expr
    {
        public override TypeSignature Type => knownType;
        public override ValueKind Kind => ValueKind.Ref;
        public override void Emit(EmitContext ctx)
        {
            ctx.IL.Add(CilOpCodes.Ldloc, local);
            if (knownType.ElementType != AsmResolver.PE.DotNet.Metadata.Tables.ElementType.Object)
                ctx.IL.Add(CilOpCodes.Castclass, knownType.ToTypeDefOrRef());
        }
        public override string Describe() => $"({knownType.Name}){local}";
    }

    private byte LocalWasm(int index)
    {
        if (_paramValue.TryGetValue(index, out var p)) return WasmOf(p.Kind);
        return _locals.TryGetValue(index, out var l) ? WasmOf(Expr.KindOf(l.VariableType)) : TI32;
    }

    private CilLocalVariable LocalFor(int index)
    {
        if (_locals.TryGetValue(index, out var local)) return local;
        var declIdx = index - _sig.ParameterCount;
        var initialType = (uint)declIdx < (uint)_declaredLocals.Count ? TypeOf(_declaredLocals[declIdx]) : _f.Int32;
        local = NewLocal(initialType);
        _locals[index] = local;
        return local;
    }

    /// <summary>Records the value a wasm local now holds; splits into a fresh CLR local when its reference/primitive type changes safely.</summary>
    private void WriteLocal(int index, WValue value)
    {
        if (value.Expr is WasmV128Expr vec)
        {
            if (_setCount.GetValueOrDefault(index) == 1 && IsSimpleVector(vec))
            {
                _subst[index] = vec;
                _localPointee[index] = null;
                _localDisp.Remove(index);
                _localKnownType.Remove(index);
                return;
            }
            _subst.Remove(index);
            _localDisp.Remove(index);
            _localKnownType.Remove(index);
            _arrayPtrLocals.Remove(index);
            if (!_v128Locals.TryGetValue(index, out var vLocs))
            {
                vLocs = new CilLocalVariable[4];
                for (var lane = 0; lane < 4; lane++)
                    vLocs[lane] = NewLocal(vec.Lanes[lane].Kind == ValueKind.R4 ? _f.Single : _f.Int32);
                _v128Locals[index] = vLocs;
            }
            StoreV128ToLocals(vec, vLocs);
            return;
        }
        if (value.Expr is StructChunkExpr chunk && TrySplitStructChunkToPair(chunk, out var chunkLo, out var chunkHi, out var chunkHalf))
        {
            _subst[index] = new FramePairExpr(chunkLo, chunkHi, chunkHalf);
            _localPointee[index] = null;
            _localKnownType.Remove(index);
            _arrayPtrLocals.Remove(index);
            _localDisp.Remove(index);
            return;
        }
        if (value.Expr is FramePairExpr)
        {
            _subst[index] = value.Expr;
            _localPointee[index] = null;
            _localKnownType.Remove(index);
            _arrayPtrLocals.Remove(index);
            _localDisp.Remove(index);
            return;
        }
        if (IsArrayPointerExpr(value.Expr))
        {
            if (TryDecomposeArrayPointer(value.Expr, value.Disp, out var arrExpr, out var idxExpr, out var elemScale, out var extraDisp)
                && arrExpr.Type is { } arrType)
            {
                if (_setCount.GetValueOrDefault(index) == 1 && CanElideStoreToSubst(index))
                {
                    _subst[index] = SnapshotArrayPointer(value.Expr);
                    _arrayPtrLocals.Remove(index);
                    _localPointee[index] = null;
                    _localKnownType.Remove(index);
                    if (value.Disp != 0) _localDisp[index] = value.Disp; else _localDisp.Remove(index);
                    return;
                }
                else if (_arrayPtrLocals.TryGetValue(index, out var existingAp)
                    && SignatureComparer.Default.Equals(existingAp.ArrayLocal.VariableType, arrType)
                    && existingAp.ElemScale == elemScale
                    && existingAp.ExtraDisp == extraDisp)
                {
                    var tmpArr = NewLocal(arrType);
                    var tmpIdx = NewLocal(_f.Int32);
                    Expr.EmitAs(ctx, arrExpr, arrType);
                    ctx.IL.Add(CilOpCodes.Stloc, tmpArr);
                    Expr.EmitAs(ctx, idxExpr, _f.Int32);
                    ctx.IL.Add(CilOpCodes.Stloc, tmpIdx);
                    ctx.IL.Add(CilOpCodes.Ldloc, tmpArr);
                    ctx.IL.Add(CilOpCodes.Stloc, existingAp.ArrayLocal);
                    ctx.IL.Add(CilOpCodes.Ldloc, tmpIdx);
                    ctx.IL.Add(CilOpCodes.Stloc, existingAp.IndexLocal);
                    _subst.Remove(index);
                }
                else
                {
                    var arrLocal = NewLocal(arrType);
                    var idxLocal = NewLocal(_f.Int32);
                    Expr.EmitAs(ctx, arrExpr, arrType);
                    ctx.IL.Add(CilOpCodes.Stloc, arrLocal);
                    Expr.EmitAs(ctx, idxExpr, _f.Int32);
                    ctx.IL.Add(CilOpCodes.Stloc, idxLocal);
                    _arrayPtrLocals[index] = new ArrayPtrLocal(arrLocal, idxLocal, elemScale, extraDisp);
                    _subst.Remove(index);
                }
                _localPointee[index] = null;
                _localKnownType.Remove(index);
                _localDisp.Remove(index);
                return;
            }
            _subst[index] = SnapshotArrayPointer(value.Expr);
            _arrayPtrLocals.Remove(index);
            _localPointee[index] = null;
            _localKnownType.Remove(index);
            if (value.Disp != 0) _localDisp[index] = value.Disp; else _localDisp.Remove(index);
            return;
        }
        if (value.Disp != 0 || value.Expr is FrameAddrExpr or AddressExpr or MarkerExpr or NewObjExpr { IsMaterialized: false }
            || _setCount.GetValueOrDefault(index) == 1 && IsSubstitutable(value) && CanElideStoreToSubst(index))
        {
            _subst[index] = value.Expr;
            _localPointee[index] = value.Pointee;
            _localKnownType.Remove(index);
            _arrayPtrLocals.Remove(index);
            if (value.Disp != 0) _localDisp[index] = value.Disp; else _localDisp.Remove(index);
            return;
        }
        _subst.Remove(index);
        _localDisp.Remove(index);
        _localKnownType.Remove(index);
        _arrayPtrLocals.Remove(index);
        if (_paramValue.TryGetValue(index, out var nonArgParam) && nonArgParam is not ArgExpr)
        {
            _paramValue.Remove(index);
            _localPointee.Remove(index);
        }
        var desired = DesiredLocalType(value);
        if (_paramValue.TryGetValue(index, out var paramExpr) && value.Pointee is null && paramExpr is ArgExpr argExpr)
        {
            if (value.Expr.Kind == paramExpr.Kind && SignatureComparer.Default.Equals(argExpr.Type, desired))
            {
                Expr.EmitAs(ctx, value.Expr, argExpr.Type);
                ctx.IL.Add(CilOpCodes.Starg, argExpr.Parameter);
                return;
            }
            if (CanSplitLocal(index))
            {
                _paramValue.Remove(index);
                _localPointee.Remove(index);
                var split = NewLocal(desired);
                _locals[index] = split;
                Expr.EmitAs(ctx, value.Expr, desired);
                ctx.IL.Add(CilOpCodes.Stloc, split);
                return;
            }
            if (value.Expr.Kind == paramExpr.Kind)
            {
                Expr.EmitAs(ctx, value.Expr, argExpr.Type);
                ctx.IL.Add(CilOpCodes.Starg, argExpr.Parameter);
                return;
            }
        }
        if (value.Pointee is not null && Expr.KindOf(value.Pointee) == ValueKind.Struct)
        {
            CilLocalVariable ptrLocal;
            if (_locals.TryGetValue(index, out var curPtr))
            {
                if (curPtr.VariableType.ElementType != AsmResolver.PE.DotNet.Metadata.Tables.ElementType.I4 && CanSplitLocal(index))
                {
                    ptrLocal = NewLocal(_f.Int32);
                    _locals[index] = ptrLocal;
                }
                else
                {
                    ptrLocal = curPtr;
                    ptrLocal.VariableType = _f.Int32;
                }
            }
            else
            {
                ptrLocal = NewLocal(_f.Int32);
                _locals[index] = ptrLocal;
            }
            _localPointee[index] = value.Pointee;
            var tmp = Temp(TI32);
            Expr.EmitAs(ctx, value.Expr, _f.Int32);
            ctx.IL.Add(CilOpCodes.Stloc, tmp);
            ctx.IL.Add(CilOpCodes.Ldloc, tmp);
            ctx.IL.Add(CilOpCodes.Stloc, ptrLocal);
            return;
        }
        CilLocalVariable local;
        if (_locals.TryGetValue(index, out var existing))
        {
            if (!SignatureComparer.Default.Equals(existing.VariableType, desired) && CanSplitLocal(index))
            {
                local = NewLocal(desired);
                _locals[index] = local;
            }
            else
            {
                local = existing;
                if (!SignatureComparer.Default.Equals(existing.VariableType, desired)
                    && (Expr.KindOf(desired) == ValueKind.Ref
                        || desired.ElementType is AsmResolver.PE.DotNet.Metadata.Tables.ElementType.Boolean
                            or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.R4
                            or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.R8
                            or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.I8))
                {
                    _localKnownType[index] = desired;
                }
            }
        }
        else
        {
            local = NewLocal(desired);
            _locals[index] = local;
        }
        Expr.EmitAs(ctx, value.Expr, local.VariableType);
        ctx.IL.Add(CilOpCodes.Stloc, local);
        if (value.Expr.Type is { } hint && Expr.KindOf(hint) is ValueKind.Ref or ValueKind.Struct) _localPointee.Remove(index);
    }

    private TypeSignature DesiredLocalType(WValue value)
    {
        if (value.Expr is CompareExpr || value.Expr.Type?.ElementType == AsmResolver.PE.DotNet.Metadata.Tables.ElementType.Boolean)
            return _f.Boolean;
        if (value.Expr.Type is { } t && Expr.KindOf(t) is ValueKind.Ref or ValueKind.R4 or ValueKind.R8 or ValueKind.I8)
            return t;
        return TypeOf(value.Wasm);
    }

    private bool CanElideStoreToSubst(int localIndex)
    {
        foreach (var f in _frames)
            if (!IsLocalDeadAfter(localIndex, f.EndPc))
                return false;
        return true;
    }

    private bool CanSplitLocal(int localIndex)
    {
        for (var fi = 0; fi < _frames.Count; fi++)
        {
            var f = _frames[fi];
            if (f.Kind == WasmMnemonic.Loop)
            {
                var readBeforeCurrent = false;
                for (var k = f.StartPc; k < _currentPc; k++)
                {
                    if (_insns[k].Mnemonic == WasmMnemonic.LocalGet && (int)Convert.ToUInt32(_insns[k].Operands[0]) == localIndex)
                    {
                        readBeforeCurrent = true;
                        break;
                    }
                }
                if (readBeforeCurrent
                    && !IsLocalKilledBeforeReadInLoop(localIndex, f.StartPc, f.EndPc)
                    && !IsLocalIsolatedInBrTableCase(localIndex, fi)
                    && !IsLocalDeadBeforeLoopBackEdge(localIndex, _currentPc, fi))
                {
                    return false;
                }
            }
            if (f.Kind == WasmMnemonic.If && CurrentIfBranchTerminates(f))
                continue;
            if (!IsLocalDeadAfter(localIndex, f.EndPc)) return false;
        }
        return true;
    }

    private bool IsLocalKilledBeforeReadInLoop(int localIndex, int loopStartPc, int loopEndPc)
    {
        for (var k = loopStartPc + 1; k < loopEndPc && k < _insns.Count; k++)
        {
            var m = _insns[k].Mnemonic;
            if (m is WasmMnemonic.If or WasmMnemonic.Block or WasmMnemonic.Loop or WasmMnemonic.Try or WasmMnemonic.TryTable
                or WasmMnemonic.Br or WasmMnemonic.BrIf or WasmMnemonic.BrTable or WasmMnemonic.End or WasmMnemonic.Else)
                return false;
            if (m == WasmMnemonic.LocalGet && (int)Convert.ToUInt32(_insns[k].Operands[0]) == localIndex)
                return false;
            if (m is WasmMnemonic.LocalSet or WasmMnemonic.LocalTee && (int)Convert.ToUInt32(_insns[k].Operands[0]) == localIndex)
                return true;
        }
        return false;
    }

    private bool IsLocalIsolatedInBrTableCase(int localIndex, int loopFrameIdx)
    {
        if (loopFrameIdx + 1 >= _frames.Count) return false;
        var loopFrame = _frames[loopFrameIdx];
        var outerBlock = _frames[loopFrameIdx + 1];
        if (outerBlock.Kind != WasmMnemonic.Block) return false;

        // Verify the loop starts with nested blocks ending in a br_table dispatching into cases.
        var scan = loopFrame.StartPc + 1;
        var openBlocks = 0;
        while (scan < loopFrame.EndPc && _insns[scan].Mnemonic == WasmMnemonic.Block)
        {
            openBlocks++;
            scan++;
        }
        if (openBlocks < 2) return false;
        var foundBrTable = false;
        for (var k = scan; k < Math.Min(scan + 16, loopFrame.EndPc); k++)
        {
            var m = _insns[k].Mnemonic;
            if (m == WasmMnemonic.BrTable) { foundBrTable = true; break; }
            if (m is WasmMnemonic.Block or WasmMnemonic.Loop or WasmMnemonic.If or WasmMnemonic.End) return false;
        }
        if (!foundBrTable) return false;

        // Must be dead after the enclosing switch's outer block up to loop end.
        if (!IsLocalDeadInRange(localIndex, outerBlock.EndPc + 1, loopFrame.EndPc))
            return false;

        // Check that inside the current case frame, there is an unconditional write to localIndex before any read.
        var caseStart = _frames[^1].StartPc;
        for (var k = caseStart; k < _currentPc; k++)
        {
            var m = _insns[k].Mnemonic;
            if (m == WasmMnemonic.LocalGet && (int)Convert.ToUInt32(_insns[k].Operands[0]) == localIndex)
                return false;
            if (m is WasmMnemonic.LocalSet or WasmMnemonic.LocalTee && (int)Convert.ToUInt32(_insns[k].Operands[0]) == localIndex)
                return true;
        }
        // Or if we are at the top of the current case block (outermost case block), any write at depth 0 before read.
        return false;
    }

    private bool IsLocalDeadBeforeLoopBackEdge(int localIndex, int currentPc, int loopFrameIdx)
    {
        var loopFrame = _frames[loopFrameIdx];
        var depth = 0;
        for (var j = currentPc + 1; j <= loopFrame.EndPc && j < _insns.Count; j++)
        {
            var m = _insns[j].Mnemonic;
            if (m is WasmMnemonic.Block or WasmMnemonic.Loop or WasmMnemonic.If or WasmMnemonic.Try or WasmMnemonic.TryTable)
            {
                depth++;
                continue;
            }
            if (m is WasmMnemonic.Else or WasmMnemonic.Catch or WasmMnemonic.CatchAll)
            {
                if (depth == 0) return false;
                continue;
            }
            if (m is WasmMnemonic.End or WasmMnemonic.Delegate)
            {
                if (depth > 0) { depth--; continue; }
                return false;
            }
            if (depth == 0)
            {
                if (m == WasmMnemonic.LocalGet && (int)Convert.ToUInt32(_insns[j].Operands[0]) == localIndex)
                    return false;
                if (m is WasmMnemonic.LocalSet or WasmMnemonic.LocalTee && (int)Convert.ToUInt32(_insns[j].Operands[0]) == localIndex)
                    return true;
                if (m is WasmMnemonic.Return or WasmMnemonic.Unreachable)
                    return true;
                if (m == WasmMnemonic.Br)
                {
                    var brDepth = (int)Convert.ToUInt32(_insns[j].Operands[0]);
                    var targetIdx = _frames.Count - 1 - brDepth;
                    if (targetIdx == loopFrameIdx) return false;
                    if (targetIdx >= 0 && targetIdx < _frames.Count && _frames[targetIdx].Kind == WasmMnemonic.Block)
                        return IsLocalDeadInRange(localIndex, _frames[targetIdx].EndPc + 1, loopFrame.EndPc);
                    return false;
                }
                if (m is WasmMnemonic.BrIf or WasmMnemonic.BrTable)
                    return false;
            }
            else if (m is WasmMnemonic.Br or WasmMnemonic.BrIf)
            {
                var brDepth = (int)Convert.ToUInt32(_insns[j].Operands[0]);
                if (_frames.Count - 1 + depth - brDepth == loopFrameIdx)
                    return false;
            }
        }
        return false;
    }

    private bool IsLocalDeadInRange(int localIndex, int startPc, int endPc)
    {
        for (var j = startPc; j < endPc && j < _insns.Count; j++)
        {
            if (_insns[j].Mnemonic == WasmMnemonic.LocalGet && (int)Convert.ToUInt32(_insns[j].Operands[0]) == localIndex)
                return false;
        }
        return true;
    }

    private bool CurrentIfBranchTerminates(BlockFrame frame)
    {
        var depth = 0;
        for (var j = _currentPc + 1; j <= frame.EndPc && j < _insns.Count; j++)
        {
            var m = _insns[j].Mnemonic;
            if (m is WasmMnemonic.Block or WasmMnemonic.Loop or WasmMnemonic.If or WasmMnemonic.Try or WasmMnemonic.TryTable)
            {
                depth++;
            }
            else if (m is WasmMnemonic.Else or WasmMnemonic.End or WasmMnemonic.Delegate)
            {
                if (depth == 0) return false;
                if (m is WasmMnemonic.End or WasmMnemonic.Delegate) depth--;
            }
            else if (depth == 0 && m is WasmMnemonic.Br or WasmMnemonic.Return or WasmMnemonic.Unreachable or WasmMnemonic.BrTable)
            {
                return true;
            }
        }
        return false;
    }

    private bool TryDecomposeArrayAddress(Expr expr, int extraDisp, out Expr arrayExpr, out Expr? indexExpr, out int elemScale, out long totalDisp)
    {
        arrayExpr = null!;
        indexExpr = null;
        elemScale = 1;
        totalDisp = 0;
        if (_mem is null) return false;

        var totalConst = (long)extraDisp;
        var terms = new List<Expr>(4);
        FlattenArrayAddTerms(expr, terms, ref totalConst);

        Expr? foundArray = null;
        Expr? foundIdx = null;
        var foundScale = 1;
        foreach (var t in terms)
        {
            if (foundArray is null && t.Type is SzArrayTypeSignature)
            {
                foundArray = t;
                continue;
            }
            if (foundIdx is null && TryExtractScaledArrayIndex(t, out var idx, out var scale))
            {
                foundIdx = idx;
                foundScale = scale;
                continue;
            }
            return false;
        }
        if (foundArray?.Type is not SzArrayTypeSignature) return false;
        if (totalConst < _mem.ArrayDataOffset) return false;

        arrayExpr = foundArray;
        indexExpr = foundIdx;
        elemScale = foundIdx is null ? 1 : foundScale;
        totalDisp = totalConst;
        return true;
    }

    private bool TryDecomposeArrayPointer(Expr expr, int valueDisp, out Expr arrayExpr, out Expr indexExpr, out int elemScale, out int extraDisp)
    {
        arrayExpr = null!;
        indexExpr = null!;
        elemScale = 0;
        extraDisp = 0;
        if (!TryDecomposeArrayAddress(expr, valueDisp, out var arr, out var idx, out var scale, out var totalDisp))
            return false;
        if (arr.Type is not SzArrayTypeSignature sz || idx is null) return false;
        var expectedScale = _mem.ValueSize(sz.BaseType);
        if (expectedScale <= 0 || scale != expectedScale) return false;

        arrayExpr = arr;
        indexExpr = idx;
        elemScale = scale;
        extraDisp = checked((int)(totalDisp - _mem.ArrayDataOffset));
        return true;
    }

    private static void FlattenArrayAddTerms(Expr e, List<Expr> acc, ref long constSum)
    {
        if (e is ConstExpr c) { constSum += c.Value; return; }
        if (e is BinaryExpr { Op.Code: CilCode.Add, Left: var l, Right: var r })
        {
            FlattenArrayAddTerms(l, acc, ref constSum);
            FlattenArrayAddTerms(r, acc, ref constSum);
            return;
        }
        acc.Add(e);
    }

    private static bool TryExtractScaledArrayIndex(Expr e, out Expr idx, out int scale)
    {
        if (e is BinaryExpr { Op.Code: CilCode.Shl, Left: var l, Right: ConstExpr { Value: >= 0 and <= 6 } sh })
        {
            idx = l;
            scale = 1 << (int)sh.Value;
            return true;
        }
        if (e is BinaryExpr { Op.Code: CilCode.Mul, Left: var ml, Right: ConstExpr { Value: > 0 and <= 256 } mc })
        {
            idx = ml;
            scale = (int)mc.Value;
            return true;
        }
        if (e is BinaryExpr { Op.Code: CilCode.Mul, Left: ConstExpr { Value: > 0 and <= 256 } mc2, Right: var mr })
        {
            idx = mr;
            scale = (int)mc2.Value;
            return true;
        }
        idx = e;
        scale = 1;
        return true;
    }

    internal static bool IsArrayPointerExpr(Expr expr)
    {
        if (expr is not BinaryExpr { Op.Code: CilCode.Add, Left: var left, Right: var right }) return false;
        if (left.Type is SzArrayTypeSignature || right.Type is SzArrayTypeSignature) return true;
        if (right is ConstExpr && IsArrayPointerExpr(left)) return true;
        if (left is ConstExpr && IsArrayPointerExpr(right)) return true;
        return false;
    }

    private Expr SnapshotArrayPointer(Expr expr)
    {
        if (expr is LocalExpr le)
        {
            if (_immutableSnapshots.Contains(le.Local)) return le;
            var snap = NewLocal(le.Local.VariableType);
            _immutableSnapshots.Add(snap);
            ctx.IL.Add(CilOpCodes.Ldloc, le.Local);
            ctx.IL.Add(CilOpCodes.Stloc, snap);
            return new LocalExpr(snap);
        }
        if (expr is BinaryExpr be)
        {
            var l = SnapshotArrayPointer(be.Left);
            var r = SnapshotArrayPointer(be.Right);
            return new BinaryExpr(be.Op, l, r, be.Kind);
        }
        if (expr is ConstExpr or FloatExpr or ArgExpr or StringExpr or MarkerExpr or StaticFieldExpr)
            return expr;
        if (expr.Type is { } t)
        {
            var snap = NewLocal(t);
            _immutableSnapshots.Add(snap);
            Expr.EmitAs(ctx, expr, t);
            ctx.IL.Add(CilOpCodes.Stloc, snap);
            return new LocalExpr(snap);
        }
        return expr;
    }

    private bool IsLocalDeadAfter(int localIndex, int afterPc)
    {
        var depth = 0;
        for (var j = afterPc + 1; j < _insns.Count; j++)
        {
            var m = _insns[j].Mnemonic;
            if (m is WasmMnemonic.Block or WasmMnemonic.Loop or WasmMnemonic.If or WasmMnemonic.Try or WasmMnemonic.TryTable)
            {
                depth++;
            }
            else if (m is WasmMnemonic.Else or WasmMnemonic.Catch or WasmMnemonic.CatchAll)
            {
                if (depth == 0)
                    j = _matchEnd[j];
            }
            else if (m is WasmMnemonic.End or WasmMnemonic.Delegate)
            {
                if (depth > 0) depth--;
            }
            else if (m == WasmMnemonic.LocalGet)
            {
                if ((int)Convert.ToUInt32(_insns[j].Operands[0]) == localIndex) return false;
            }
            else if (depth == 0 && (m is WasmMnemonic.Return or WasmMnemonic.Unreachable
                || m is WasmMnemonic.LocalSet or WasmMnemonic.LocalTee && (int)Convert.ToUInt32(_insns[j].Operands[0]) == localIndex))
            {
                return true;
            }
        }
        return true;
    }

    private static bool IsSubstitutable(WValue value) =>
        value.Expr is FrameAddrExpr or ConstExpr or FloatExpr or MarkerExpr or StringExpr or ThisStructExpr
        || value.Expr is LocalExpr or ArgExpr or StaticFieldExpr;

    // ------------------------------------------------------------------ control flow

    private void Step(WasmInstruction ins, ref int i)
    {
        switch (ins.Mnemonic)
        {
            case WasmMnemonic.Nop: return;
            case WasmMnemonic.Block:
            {
                ClearConstBits();
                var blockSig = BlockSig(ins);
                if (_reachable && blockSig.ParameterCount == 0 && blockSig.ResultCount == 0
                    && IsClassInitGuardBlock(i, out var guardEnd))
                {
                    Elided++;
                    i = guardEnd;
                    return;
                }
                _frames.Add(new BlockFrame(WasmMnemonic.Block, _stack.Count, blockSig) { EntryReachable = _reachable, StartPc = i, EndPc = _matchEnd[i] });
                return;
            }
            case WasmMnemonic.Loop:
            {
                ClearConstBits();
                var loopEnd = _matchEnd[i];
                for (var k = i + 1; k < loopEnd && k < _insns.Count; k++)
                {
                    if (_insns[k].Mnemonic is WasmMnemonic.LocalSet or WasmMnemonic.LocalTee)
                        _localKnownType.Remove((int)Convert.ToUInt32(_insns[k].Operands[0]));
                }
                var frame = new BlockFrame(WasmMnemonic.Loop, _stack.Count, BlockSig(ins)) { EntryReachable = _reachable, StartPc = i, EndPc = loopEnd };
                _frames.Add(frame);
                if (!_reachable) return;
                if (frame.ParamCount != 0) throw new WasmUnsupportedException("loop with parameters");
                frame.LoopLabel = new CilInstructionLabel();
                frame.LoopLabel.Instruction = ctx.IL.Add(CilOpCodes.Nop);
                return;
            }
            case WasmMnemonic.Try:
            case WasmMnemonic.TryTable:
            {
                ClearConstBits();
                var trySig = BlockSig(ins);
                var tryFrame = new BlockFrame(WasmMnemonic.Try, Math.Max(0, _stack.Count - trySig.ParameterCount), trySig)
                {
                    EntryReachable = _reachable,
                    StartPc = i,
                    EndPc = _matchEnd[i],
                    EndLabel = new CilInstructionLabel(),
                    SavedSubst = _reachable ? new Dictionary<int, Expr>(_subst) : null,
                    SavedPointee = _reachable ? new Dictionary<int, TypeSignature?>(_localPointee) : null,
                    SavedDisp = _reachable ? new Dictionary<int, int>(_localDisp) : null,
                    SavedKnownType = _reachable ? new Dictionary<int, TypeSignature>(_localKnownType) : null,
                    SavedArrayPtr = _reachable ? new Dictionary<int, ArrayPtrLocal>(_arrayPtrLocals) : null,
                    SavedLocals = _reachable ? new Dictionary<int, CilLocalVariable>(_locals) : null,
                    SavedParamValue = _reachable ? new Dictionary<int, Expr>(_paramValue) : null,
                };
                _frames.Add(tryFrame);
                return;
            }
            case WasmMnemonic.Catch:
            case WasmMnemonic.CatchAll:
                EmitCatch();
                return;
            case WasmMnemonic.Delegate:
                EmitEnd();
                return;
            case WasmMnemonic.If: EmitIf(ins, ref i); return;
            case WasmMnemonic.Else: EmitElse(); return;
            case WasmMnemonic.End: EmitEnd(); return;
            case WasmMnemonic.Br: EmitBr(ins); return;
            case WasmMnemonic.BrIf: EmitBrIf(ins); return;
            case WasmMnemonic.BrTable: EmitBrTable(ins); return;
            case WasmMnemonic.Return: EmitReturn(); _reachable = false; return;
            case WasmMnemonic.Throw:
                if (ins.Operands is { Length: > 0 } && owner is not null && owner.Image.TryGetTagType((uint)Convert.ToUInt64(ins.Operands[0]), out var tagFt))
                {
                    for (var k = 0; k < tagFt.ParameterCount && _stack.Count > 0; k++) _ = Pop();
                }
                else if (_stack.Count > 0)
                {
                    _ = Pop();
                }
                ctx.IL.Add(CilOpCodes.Ldnull);
                ctx.IL.Add(CilOpCodes.Throw);
                _reachable = false;
                return;
            case WasmMnemonic.ThrowRef:
                if (_stack.Count > 0) _ = Pop();
                ctx.IL.Add(CilOpCodes.Ldnull);
                ctx.IL.Add(CilOpCodes.Throw);
                _reachable = false;
                return;
            case WasmMnemonic.Rethrow:
            case WasmMnemonic.Unreachable:
                ctx.IL.Add(CilOpCodes.Ldnull);
                ctx.IL.Add(CilOpCodes.Throw);
                _reachable = false;
                return;
            default:
                EmitValueInstruction(ins);
                return;
        }
    }

    private WasmFuncType BlockSig(WasmInstruction ins)
    {
        var raw = Convert.ToInt64(ins.Operands[0]);
        if (raw < 0)
        {
            var b = unchecked((byte)(raw & 0x7F));
            if (b == TVoid) return new WasmFuncType([], []);
            if (b is TI32 or TI64 or TF32 or TF64 or TV128) return new WasmFuncType([], [b]);
            if (b is 0x70 or 0x6F) return new WasmFuncType([], [TI32]);
            throw new WasmUnsupportedException($"unsupported block type 0x{b:X2}");
        }
        if (!owner.Image.TryGetType((uint)raw, out var sig)) throw new WasmUnsupportedException($"block type {raw} not found");
        return sig;
    }

    private void ClearConstBits()
    {
        foreach (var s in _slots.Values) s.ConstBits = null;
    }

    private static void ReplaceDict<TK, TV>(Dictionary<TK, TV> dst, Dictionary<TK, TV> src) where TK : notnull
    {
        dst.Clear();
        foreach (var (k, v) in src) dst[k] = v;
    }

    private static void RestoreExistingKeys<TK, TV>(Dictionary<TK, TV> dst, Dictionary<TK, TV> saved) where TK : notnull
    {
        foreach (var (k, v) in saved) dst[k] = v;
    }

    private void EmitIf(WasmInstruction ins, ref int i)
    {
        if (!_reachable)
        {
            _frames.Add(new BlockFrame(WasmMnemonic.If, _stack.Count, BlockSig(ins)) { EntryReachable = false, StartPc = i, EndPc = _matchEnd[i] });
            return;
        }
        ClearConstBits();
        var cond = Pop();
        var sig = BlockSig(ins);
        var frame = new BlockFrame(WasmMnemonic.If, _stack.Count - sig.ParameterCount, sig)
        {
            EntryReachable = true,
            StartPc = i,
            EndPc = _matchEnd[i],
            SavedSubst = new Dictionary<int, Expr>(_subst),
            SavedPointee = new Dictionary<int, TypeSignature?>(_localPointee),
            SavedDisp = new Dictionary<int, int>(_localDisp),
            SavedKnownType = new Dictionary<int, TypeSignature>(_localKnownType),
            SavedArrayPtr = new Dictionary<int, ArrayPtrLocal>(_arrayPtrLocals),
            SavedLocals = new Dictionary<int, CilLocalVariable>(_locals),
            SavedParamValue = new Dictionary<int, Expr>(_paramValue),
        };
        frame.ElseLabel = new CilInstructionLabel();
        frame.EndLabel = new CilInstructionLabel();

        if (IsInitGuard(i, out var endIdx) || IsArrayTypeMismatchGuard(i, out endIdx))
        {
            // il2cpp_codegen_initialize_* or covariant array-store mismatch guard: no managed effect.
            Elided++;
            i = endIdx;
            return;
        }

        if (sig.ResultCount == 1 && sig.Results[0] == TI32
            && cond.Expr is MarkerExpr { Marker: MarkerKind.InitFlag, Base: { } klassMarker }
            && IsClassInitResultIf(i, out var classInitEnd))
        {
            Elided++;
            Push(new WValue(klassMarker, TI32));
            i = classInitEnd;
            return;
        }

        if (sig.ParameterCount > 0)
        {
            var locals = LocalsFor(frame, sig.Parameters, "ifp");
            for (var k = sig.ParameterCount - 1; k >= 0; k--)
            {
                var v = Pop();
                Expr.EmitAs(ctx, v.Expr, locals[k].VariableType);
                ctx.IL.Add(CilOpCodes.Stloc, locals[k]);
            }
            for (var k = 0; k < sig.ParameterCount; k++)
                Push(new LocalExpr(locals[k]), sig.Parameters[k]);
            frame.ParamLocals = locals;
        }

        Expr.EmitAs(ctx, cond.Expr, _f.Int32);
        ctx.IL.Add(CilOpCodes.Brfalse, frame.ElseLabel);
        _frames.Add(frame);
    }

    private void EmitElse()
    {
        if (_frames.Count == 0 || _frames[^1].Kind != WasmMnemonic.If) throw new WasmUnsupportedException("else outside if");
        ClearConstBits();
        var frame = _frames[^1];
        frame.HadElse = true;
        frame.ThenFellThrough = _reachable;
        if (_reachable)
        {
            frame.ThenEndSubst = new Dictionary<int, Expr>(_subst);
            frame.ThenEndPointee = new Dictionary<int, TypeSignature?>(_localPointee);
            frame.ThenEndDisp = new Dictionary<int, int>(_localDisp);
            frame.ThenEndKnownType = new Dictionary<int, TypeSignature>(_localKnownType);
            frame.ThenEndArrayPtr = new Dictionary<int, ArrayPtrLocal>(_arrayPtrLocals);
            frame.ThenEndLocals = new Dictionary<int, CilLocalVariable>(_locals);
            frame.ThenEndParamValue = new Dictionary<int, Expr>(_paramValue);
            frame.Branched = true;
            if (frame.ResultCount > 0)
            {
                var locals = LocalsFor(frame, frame.Sig.Results, "ifr");
                frame.ResultLocals = locals;
                for (var k = frame.ResultCount - 1; k >= 0; k--)
                    StoreResultToBlockLocal(locals[k], Pop());
                ctx.IL.Add(CilOpCodes.Br, frame.EndLabel!);
            }
            else ctx.IL.Add(CilOpCodes.Br, frame.EndLabel!);
        }
        frame.ElseLabel!.Instruction = ctx.IL.Add(CilOpCodes.Nop);
        TrimStack(frame.Base);
        for (var k = 0; k < frame.ParamCount; k++)
            Push(new LocalExpr(frame.ParamLocals![k]), frame.Sig.Parameters[k]);
        if (frame.SavedSubst is not null) ReplaceDict(_subst, frame.SavedSubst);
        if (frame.SavedPointee is not null) ReplaceDict(_localPointee, frame.SavedPointee);
        if (frame.SavedDisp is not null) ReplaceDict(_localDisp, frame.SavedDisp);
        if (frame.SavedKnownType is not null) ReplaceDict(_localKnownType, frame.SavedKnownType);
        if (frame.SavedArrayPtr is not null) ReplaceDict(_arrayPtrLocals, frame.SavedArrayPtr);
        if (frame.SavedLocals is not null) RestoreExistingKeys(_locals, frame.SavedLocals);
        if (frame.SavedParamValue is not null) ReplaceDict(_paramValue, frame.SavedParamValue);
        _reachable = frame.EntryReachable;
    }

    private void EmitCatch()
    {
        if (_frames.Count == 0 || _frames[^1].Kind != WasmMnemonic.Try)
            throw new WasmUnsupportedException("catch outside try");
        ClearConstBits();
        var frame = _frames[^1];
        if (!frame.HadElse && _reachable)
        {
            frame.ThenFellThrough = true;
            frame.ThenEndSubst = new Dictionary<int, Expr>(_subst);
            frame.ThenEndPointee = new Dictionary<int, TypeSignature?>(_localPointee);
            frame.ThenEndDisp = new Dictionary<int, int>(_localDisp);
            frame.ThenEndKnownType = new Dictionary<int, TypeSignature>(_localKnownType);
            frame.ThenEndArrayPtr = new Dictionary<int, ArrayPtrLocal>(_arrayPtrLocals);
            frame.ThenEndLocals = new Dictionary<int, CilLocalVariable>(_locals);
            frame.ThenEndParamValue = new Dictionary<int, Expr>(_paramValue);
            if (frame.ResultCount > 0)
            {
                var locals = frame.ResultLocals ??= LocalsFor(frame, frame.Sig.Results, "try");
                for (var k = frame.ResultCount - 1; k >= 0; k--)
                    StoreResultToBlockLocal(locals[k], Pop());
            }
            frame.Branched = true;
            frame.EndLabel ??= new CilInstructionLabel();
            ctx.IL.Add(CilOpCodes.Br, frame.EndLabel);
        }
        frame.HadElse = true;
        TrimStack(frame.Base);
        _reachable = false;
    }

    private void StoreResultToBlockLocal(CilLocalVariable target, WValue value)
    {
        if (value.Expr is WasmV128Expr vec)
        {
            if (!_v128BlockLocals.TryGetValue(target, out var laneLocals))
            {
                laneLocals = new CilLocalVariable[4];
                for (var i = 0; i < 4; i++)
                    laneLocals[i] = NewLocal(vec.Lanes[i].Kind == ValueKind.R4 ? _f.Single : _f.Int32);
                _v128BlockLocals[target] = laneLocals;
            }
            StoreV128ToLocals(vec, laneLocals);
            return;
        }
        if (_structPtrBlockLocals.Contains(target))
        {
            if (value.Expr is FrameAddrExpr fa)
            {
                StructLValue(fa.Offset, target.VariableType, preserveExisting: true).Emit(ctx);
                ctx.IL.Add(CilOpCodes.Stloc, target);
                return;
            }
            if (value.Expr is AddressExpr ae)
            {
                Expr.EmitAs(ctx, ae.Target, target.VariableType);
                ctx.IL.Add(CilOpCodes.Stloc, target);
                return;
            }
        }
        Expr.EmitAs(ctx, value.Expr, target.VariableType);
        ctx.IL.Add(CilOpCodes.Stloc, target);
    }

    private void PushBlockResult(CilLocalVariable source, byte wasmType)
    {
        if (_v128BlockLocals.TryGetValue(source, out var laneLocals))
        {
            Push(new WasmV128Expr([new LocalExpr(laneLocals[0]), new LocalExpr(laneLocals[1]), new LocalExpr(laneLocals[2]), new LocalExpr(laneLocals[3])]), TV128);
            return;
        }
        if (_structPtrBlockLocals.Contains(source))
        {
            Push(new AddressExpr(new LocalExpr(source)), TI32);
            return;
        }
        Push(new LocalExpr(source), wasmType);
    }

    private void EmitEnd()
    {
        if (_frames.Count == 0) { EmitReturn(); _reachable = false; return; }
        ClearConstBits();
        var frame = _frames[^1];
        _frames.RemoveAt(_frames.Count - 1);

        if (frame.Kind == WasmMnemonic.If)
        {
            var thenReachable = frame.HadElse ? frame.ThenFellThrough : _reachable;
            var elseReachable = frame.HadElse ? _reachable : frame.EntryReachable;

            var results = frame.ResultCount;
            if (_reachable && results > 0)
            {
                var locals = frame.ResultLocals ??= LocalsFor(frame, frame.Sig.Results, "ifr");
                for (var k = results - 1; k >= 0; k--)
                    StoreResultToBlockLocal(locals[k], Pop());
            }
            else TrimStack(frame.Base);

            if (!frame.HadElse && frame.EntryReachable)
                frame.ElseLabel!.Instruction = ctx.IL.Add(CilOpCodes.Nop);
            if (frame.EndLabel is not null && (frame.Branched || frame.HadElse || results > 0))
                frame.EndLabel.Instruction ??= ctx.IL.Add(CilOpCodes.Nop);
            if (results > 0)
            {
                var locals = frame.ResultLocals ??= LocalsFor(frame, frame.Sig.Results, "ifr");
                for (var k = 0; k < results; k++) PushBlockResult(locals[k], frame.Sig.Results[k]);
            }

            if (frame.SavedSubst is not null)
            {
                if (!thenReachable && elseReachable && !frame.HadElse)
                {
                    ReplaceDict(_subst, frame.SavedSubst);
                    ReplaceDict(_localPointee, frame.SavedPointee!);
                    if (frame.SavedDisp is not null) ReplaceDict(_localDisp, frame.SavedDisp);
                    if (frame.SavedKnownType is not null) ReplaceDict(_localKnownType, frame.SavedKnownType);
                    if (frame.SavedArrayPtr is not null) ReplaceDict(_arrayPtrLocals, frame.SavedArrayPtr);
                    RestoreExistingKeys(_locals, frame.SavedLocals!);
                    ReplaceDict(_paramValue, frame.SavedParamValue!);
                }
                else if (frame.HadElse && thenReachable && !elseReachable && frame.ThenEndSubst is not null)
                {
                    ReplaceDict(_subst, frame.ThenEndSubst);
                    ReplaceDict(_localPointee, frame.ThenEndPointee!);
                    if (frame.ThenEndDisp is not null) ReplaceDict(_localDisp, frame.ThenEndDisp);
                    if (frame.ThenEndKnownType is not null) ReplaceDict(_localKnownType, frame.ThenEndKnownType);
                    if (frame.ThenEndArrayPtr is not null) ReplaceDict(_arrayPtrLocals, frame.ThenEndArrayPtr);
                    RestoreExistingKeys(_locals, frame.ThenEndLocals!);
                    ReplaceDict(_paramValue, frame.ThenEndParamValue!);
                }
                else if (thenReachable && elseReachable)
                {
                    var thenSubst = frame.HadElse ? frame.ThenEndSubst! : new Dictionary<int, Expr>(_subst);
                    var elseSubst = frame.HadElse ? new Dictionary<int, Expr>(_subst) : frame.SavedSubst;
                    _subst.Clear();
                    foreach (var (k, v) in thenSubst)
                        if (elseSubst.TryGetValue(k, out var ev) && SameSubst(v, ev))
                            _subst[k] = v;

                    var thenPointee = frame.HadElse ? frame.ThenEndPointee! : new Dictionary<int, TypeSignature?>(_localPointee);
                    var elsePointee = frame.HadElse ? new Dictionary<int, TypeSignature?>(_localPointee) : frame.SavedPointee!;
                    _localPointee.Clear();
                    foreach (var (k, v) in thenPointee)
                        if (elsePointee.TryGetValue(k, out var ev) && SignatureComparer.Default.Equals(v, ev))
                            _localPointee[k] = v;

                    var thenDisp = frame.HadElse ? (frame.ThenEndDisp ?? []) : new Dictionary<int, int>(_localDisp);
                    var elseDisp = frame.HadElse ? new Dictionary<int, int>(_localDisp) : (frame.SavedDisp ?? []);
                    _localDisp.Clear();
                    foreach (var (k, v) in thenDisp)
                        if (elseDisp.TryGetValue(k, out var ev) && v == ev)
                            _localDisp[k] = v;

                    var thenKnown = frame.HadElse ? (frame.ThenEndKnownType ?? []) : new Dictionary<int, TypeSignature>(_localKnownType);
                    var elseKnown = frame.HadElse ? new Dictionary<int, TypeSignature>(_localKnownType) : (frame.SavedKnownType ?? []);
                    _localKnownType.Clear();
                    foreach (var (k, v) in thenKnown)
                        if (elseKnown.TryGetValue(k, out var ev) && SignatureComparer.Default.Equals(v, ev))
                            _localKnownType[k] = v;

                    var thenAp = frame.HadElse ? (frame.ThenEndArrayPtr ?? []) : new Dictionary<int, ArrayPtrLocal>(_arrayPtrLocals);
                    var elseAp = frame.HadElse ? new Dictionary<int, ArrayPtrLocal>(_arrayPtrLocals) : (frame.SavedArrayPtr ?? []);
                    _arrayPtrLocals.Clear();
                    foreach (var (k, v) in thenAp)
                        if (elseAp.TryGetValue(k, out var ev) && v == ev)
                            _arrayPtrLocals[k] = v;

                    RestoreExistingKeys(_locals, frame.SavedLocals!);
                    ReplaceDict(_paramValue, frame.SavedParamValue!);
                }
            }

            _reachable = frame.EntryReachable && (_reachable || frame.Branched || !frame.HadElse);
            return;
        }

        static bool SameSubst(Expr a, Expr b) =>
            ReferenceEquals(a, b)
            || (a is FrameAddrExpr fa && b is FrameAddrExpr fb && fa.Offset == fb.Offset)
            || (a is FramePairExpr pa && b is FramePairExpr pb && pa.HalfSize == pb.HalfSize && SameSubst(pa.Low, pb.Low) && SameSubst(pa.High, pb.High))
            || (a is ArgExpr aa && b is ArgExpr ab && ReferenceEquals(aa.Parameter, ab.Parameter))
            || (a is LocalExpr la && b is LocalExpr lb && ReferenceEquals(la.Local, lb.Local))
            || (a is ConstExpr ca && b is ConstExpr cb && ca.Value == cb.Value && ca.Kind == cb.Kind)
            || (a is MarkerExpr ma && b is MarkerExpr mb && ma.Marker == mb.Marker && ma.Index == mb.Index && ma.Usage == mb.Usage);

        if (frame.Kind is WasmMnemonic.Block or WasmMnemonic.Try)
        {
            var results = frame.ResultCount;
            if (_reachable && results > 0)
            {
                if (frame.Branched)
                {
                    var locals = frame.ResultLocals ??= LocalsFor(frame, frame.Sig.Results, "blr");
                    for (var k = results - 1; k >= 0; k--)
                        StoreResultToBlockLocal(locals[k], Pop());
                    frame.EndLabel!.Instruction = ctx.IL.Add(CilOpCodes.Nop);
                    for (var k = 0; k < results; k++) PushBlockResult(locals[k], frame.Sig.Results[k]);
                }
            }
            else
            {
                TrimStack(frame.Base);
                if (frame.Branched && results > 0)
                {
                    var locals = frame.ResultLocals ??= LocalsFor(frame, frame.Sig.Results, "blr");
                    frame.EndLabel!.Instruction = ctx.IL.Add(CilOpCodes.Nop);
                    for (var k = 0; k < results; k++) PushBlockResult(locals[k], frame.Sig.Results[k]);
                }
            }
            if (frame.Kind == WasmMnemonic.Block && frame.HasBranchState)
            {
                if (!_reachable)
                {
                    ReplaceDict(_subst, frame.BranchSubst!);
                    ReplaceDict(_localPointee, frame.BranchPointee!);
                    ReplaceDict(_localDisp, frame.BranchDisp!);
                    if (frame.BranchKnownType is not null) ReplaceDict(_localKnownType, frame.BranchKnownType);
                    if (frame.BranchArrayPtr is not null) ReplaceDict(_arrayPtrLocals, frame.BranchArrayPtr);
                    ReplaceDict(_paramValue, frame.BranchParamValue!);
                }
                else
                {
                    IntersectDict(_subst, frame.BranchSubst!, SameSubst);
                    IntersectDict(_localPointee, frame.BranchPointee!, static (a, b) => SignatureComparer.Default.Equals(a, b));
                    IntersectDict(_localDisp, frame.BranchDisp!, static (a, b) => a == b);
                    if (frame.BranchKnownType is not null)
                        IntersectDict(_localKnownType, frame.BranchKnownType, static (a, b) => SignatureComparer.Default.Equals(a, b));
                    else
                        _localKnownType.Clear();
                    if (frame.BranchArrayPtr is not null)
                        IntersectDict(_arrayPtrLocals, frame.BranchArrayPtr, static (a, b) => a == b);
                    else
                        _arrayPtrLocals.Clear();
                    IntersectDict(_paramValue, frame.BranchParamValue!, SameSubst);
                }
            }
            if (frame.Kind == WasmMnemonic.Try && frame.HadElse)
            {
                if (frame.ThenFellThrough && frame.ThenEndSubst is not null)
                {
                    ReplaceDict(_subst, frame.ThenEndSubst);
                    ReplaceDict(_localPointee, frame.ThenEndPointee!);
                    if (frame.ThenEndDisp is not null) ReplaceDict(_localDisp, frame.ThenEndDisp);
                    if (frame.ThenEndKnownType is not null) ReplaceDict(_localKnownType, frame.ThenEndKnownType);
                    if (frame.ThenEndArrayPtr is not null) ReplaceDict(_arrayPtrLocals, frame.ThenEndArrayPtr);
                    RestoreExistingKeys(_locals, frame.ThenEndLocals!);
                    ReplaceDict(_paramValue, frame.ThenEndParamValue!);
                }
                else if (frame.SavedSubst is not null)
                {
                    ReplaceDict(_subst, frame.SavedSubst);
                    ReplaceDict(_localPointee, frame.SavedPointee!);
                    if (frame.SavedDisp is not null) ReplaceDict(_localDisp, frame.SavedDisp);
                    if (frame.SavedKnownType is not null) ReplaceDict(_localKnownType, frame.SavedKnownType);
                    if (frame.SavedArrayPtr is not null) ReplaceDict(_arrayPtrLocals, frame.SavedArrayPtr);
                    RestoreExistingKeys(_locals, frame.SavedLocals!);
                    ReplaceDict(_paramValue, frame.SavedParamValue!);
                }
            }
            if (frame.Branched && results == 0 && frame.EndLabel is not null)
                frame.EndLabel.Instruction ??= ctx.IL.Add(CilOpCodes.Nop);
            _reachable = frame.EntryReachable && (_reachable || frame.Branched);
            return;
        }

        // loop: results are the loop's own fallthrough values
        _reachable = frame.EntryReachable && _reachable;
    }

    private bool TryResolveStructPtrType(Expr expr, out TypeSignature? structType)
    {
        structType = null;
        if (expr is FrameAddrExpr fa
            && StructSlotCovering(fa.Offset) is { } slot
            && slot.Offset == fa.Offset
            && slot.StructType is not null)
        {
            structType = slot.StructType;
            return true;
        }
        if (expr is AddressExpr { Target.Type: { } t } && Expr.KindOf(t) == ValueKind.Struct)
        {
            structType = t;
            return true;
        }
        return false;
    }

    private CilLocalVariable[] LocalsFor(BlockFrame frame, byte[] types, string prefix)
    {
        var locals = new CilLocalVariable[types.Length];
        for (var k = 0; k < types.Length; k++)
        {
            var stackPos = _stack.Count - 1 - (types.Length - 1 - k);
            if (types[k] == TI32 && (uint)stackPos < (uint)_stack.Count
                && TryResolveStructPtrType(_stack[stackPos].Expr, out var structType))
            {
                var sl = NewLocal(structType!);
                _structPtrBlockLocals.Add(sl);
                locals[k] = sl;
                continue;
            }
            var hint = k == types.Length - 1 ? HintForResult(frame, k) : null;
            locals[k] = NewLocal(hint ?? TypeOf(types[k]));
        }
        _ = prefix;
        return locals;
    }

    private bool IsClassInitResultIf(int ifIndex, out int endIndex)
    {
        endIndex = -1;
        var depth = 0;
        var inElse = false;
        var sawInitCall = false;
        for (var i = ifIndex + 1; i < _insns.Count; i++)
        {
            var m = _insns[i].Mnemonic;
            if (m is WasmMnemonic.Block or WasmMnemonic.Loop or WasmMnemonic.If) depth++;
            else if (m == WasmMnemonic.End)
            {
                if (depth == 0) { endIndex = i; return inElse && sawInitCall; }
                depth--;
            }
            else if (m == WasmMnemonic.Else)
            {
                if (depth == 0)
                {
                    if (inElse) return false;
                    inElse = true;
                }
            }
            else if (!inElse)
            {
                if (m is not (WasmMnemonic.LocalGet or WasmMnemonic.I32Const or WasmMnemonic.I32Load or WasmMnemonic.Nop))
                    return false;
            }
            else if (m == WasmMnemonic.Call)
            {
                if (_insns[i].Operands is not { Length: > 0 } || !IsInitHelper(Convert.ToUInt32(_insns[i].Operands[0])))
                    return false;
                sawInitCall = true;
            }
            else if (m is not (WasmMnemonic.LocalGet or WasmMnemonic.I32Const or WasmMnemonic.I32Load or WasmMnemonic.I32Load8_U
                     or WasmMnemonic.I32Store8 or WasmMnemonic.LocalSet or WasmMnemonic.LocalTee or WasmMnemonic.Drop or WasmMnemonic.Nop))
            {
                return false;
            }
        }
        return false;
    }

    private TypeSignature? HintForResult(BlockFrame frame, int index)
    {
        if (_stack.Count <= index) return null;
        var v = _stack[_stack.Count - 1 - (frame.ResultCount - 1 - index)];
        return v.Expr.Type is { } t && Expr.KindOf(t) is ValueKind.Ref or ValueKind.Struct ? t : null;
    }

    /// <summary>True when the <c>block</c> at <paramref name="blockIndex"/> only checks a class's initialized flag and calls a class-init helper.</summary>
    private bool IsClassInitGuardBlock(int blockIndex, out int endIndex)
    {
        endIndex = _matchEnd[blockIndex];
        if (owner is null || endIndex <= blockIndex + 1 || endIndex >= _insns.Count) return false;
        var depth = 0;
        var sawClassInit = false;
        for (var i = blockIndex + 1; i < endIndex; i++)
        {
            var m = _insns[i].Mnemonic;
            switch (m)
            {
                case WasmMnemonic.Block or WasmMnemonic.If:
                    depth++;
                    break;
                case WasmMnemonic.Else:
                    break;
                case WasmMnemonic.End:
                    if (depth == 0) return false;
                    depth--;
                    break;
                case WasmMnemonic.Call:
                    if (_insns[i].Operands is not { Length: > 0 } ops) return false;
                    var target = Convert.ToUInt32(ops[0]);
                    if (!owner.IsClassInitHelper(target)) return false;
                    sawClassInit = true;
                    break;
                case WasmMnemonic.Br or WasmMnemonic.BrIf:
                    if (_insns[i].Operands is not { Length: > 0 } brOps) return false;
                    if ((int)Convert.ToUInt32(brOps[0]) > depth) return false;
                    break;
                case WasmMnemonic.LocalSet or WasmMnemonic.LocalTee:
                    if (_insns[i].Operands is not { Length: > 0 } lOps) return false;
                    if (!IsLocalDeadAfter((int)Convert.ToUInt32(lOps[0]), endIndex)) return false;
                    break;
                case WasmMnemonic.LocalGet or WasmMnemonic.I32Const or WasmMnemonic.I32Load or WasmMnemonic.I32Load8_U
                    or WasmMnemonic.I32Load8_S or WasmMnemonic.I32And or WasmMnemonic.I32Eqz or WasmMnemonic.I32Eq
                    or WasmMnemonic.I32Ne or WasmMnemonic.Drop or WasmMnemonic.Nop:
                    break;
                default:
                    return false;
            }
        }
        return sawClassInit;
    }

    private static bool ContainsInitFlag(Expr e) =>
        e is MarkerExpr { Marker: MarkerKind.InitFlag }
        || (e is CompareExpr ce && (ContainsInitFlag(ce.Left) || ContainsInitFlag(ce.Right)));

    private bool IsPureClassInitTail(int startPc, int endPc)
    {
        if (owner is null || startPc >= endPc || endPc > _insns.Count) return false;
        var sawClassInit = false;
        for (var k = startPc; k < endPc; k++)
        {
            var m = _insns[k].Mnemonic;
            switch (m)
            {
                case WasmMnemonic.Call:
                    if (_insns[k].Operands is not { Length: > 0 } ops) return false;
                    if (!owner.IsClassInitHelper(Convert.ToUInt32(ops[0]))) return false;
                    sawClassInit = true;
                    break;
                case WasmMnemonic.LocalSet or WasmMnemonic.LocalTee:
                    if (_insns[k].Operands is not { Length: > 0 } lOps) return false;
                    if (!IsLocalDeadAfter((int)Convert.ToUInt32(lOps[0]), endPc)) return false;
                    break;
                case WasmMnemonic.LocalGet or WasmMnemonic.I32Const or WasmMnemonic.I32Load or WasmMnemonic.Drop or WasmMnemonic.Nop:
                    break;
                default:
                    return false;
            }
        }
        return sawClassInit;
    }

    /// <summary>True when the <c>if</c> at <paramref name="ifIndex"/> only guards an il2cpp init helper call.</summary>
    private bool IsInitGuard(int ifIndex, out int endIndex)
    {
        endIndex = -1;
        var depth = 0;
        var callSeen = false;
        for (var i = ifIndex + 1; i < _insns.Count; i++)
        {
            var m = _insns[i].Mnemonic;
            if (m is WasmMnemonic.Block or WasmMnemonic.Loop or WasmMnemonic.If) depth++;
            else if (m == WasmMnemonic.End)
            {
                if (depth == 0) { endIndex = i; return callSeen; }
                depth--;
            }
            else if (m == WasmMnemonic.Else) { if (depth == 0) return false; }
            else if (m == WasmMnemonic.Call)
            {
                if (!IsInitHelper(Convert.ToUInt32(_insns[i].Operands[0]))) return false;
                callSeen = true;
            }
            else if (m is not (WasmMnemonic.I32Const or WasmMnemonic.LocalGet or WasmMnemonic.LocalSet or WasmMnemonic.LocalTee
                     or WasmMnemonic.GlobalGet or WasmMnemonic.GlobalSet or WasmMnemonic.I32Store or WasmMnemonic.I32Store8
                     or WasmMnemonic.I32Load or WasmMnemonic.I32Load8_U or WasmMnemonic.I32Load8_S or WasmMnemonic.Drop
                     or WasmMnemonic.I32Eqz))
                return false;
        }
        return false;
    }

    /// <summary>True when the <c>if</c> at <paramref name="ifIndex"/> only throws <c>System.ArrayTypeMismatchException</c>.</summary>
    private bool IsArrayTypeMismatchGuard(int ifIndex, out int endIndex)
    {
        endIndex = -1;
        if (owner is null) return false;
        var depth = 0;
        var sawMismatch = false;
        var sawRaiseOrTrap = false;
        for (var i = ifIndex + 1; i < _insns.Count; i++)
        {
            var m = _insns[i].Mnemonic;
            if (m is WasmMnemonic.Block or WasmMnemonic.Loop or WasmMnemonic.If) depth++;
            else if (m == WasmMnemonic.End)
            {
                if (depth == 0) { endIndex = i; return sawMismatch && sawRaiseOrTrap; }
                depth--;
            }
            else if (m == WasmMnemonic.Else) { if (depth == 0) return false; }
            else if (m == WasmMnemonic.Call)
            {
                var target = Convert.ToUInt32(_insns[i].Operands[0]);
                if (owner.TryGetExceptionFactory(target, out var ns, out var name)
                    && ns == "System" && name == "ArrayTypeMismatchException")
                {
                    sawMismatch = true;
                    continue;
                }
                if (owner.IsRaiseHelper(target))
                {
                    sawRaiseOrTrap = true;
                    continue;
                }
                return false;
            }
            else if (m is WasmMnemonic.Unreachable or WasmMnemonic.Throw or WasmMnemonic.ThrowRef)
            {
                sawRaiseOrTrap = true;
            }
            else if (m is not (WasmMnemonic.I32Const or WasmMnemonic.LocalGet or WasmMnemonic.Drop))
            {
                return false;
            }
        }
        return false;
    }

    /// <summary>True when <paramref name="startPc"/> begins a dead covariant-array-store throw tail.</summary>
    private bool IsArrayTypeMismatchThrowTail(int startPc)
    {
        if (owner is null || startPc + 1 >= _insns.Count) return false;
        var p = startPc;
        if (_insns[p].Mnemonic != WasmMnemonic.Call || _insns[p].Operands is not { Length: > 0 })
            return false;
        var factory = Convert.ToUInt32(_insns[p].Operands[0]);
        if (!owner.TryGetExceptionFactory(factory, out var ns, out var name)
            || ns != "System" || name != "ArrayTypeMismatchException")
            return false;
        p++;
        if (p < _insns.Count && _insns[p].Mnemonic == WasmMnemonic.I32Const
            && _insns[p].Operands is { Length: > 0 } && Convert.ToInt64(_insns[p].Operands[0]) == 0)
            p++;
        if (p >= _insns.Count) return false;
        if (_insns[p].Mnemonic == WasmMnemonic.Call && _insns[p].Operands is { Length: > 0 })
        {
            if (!owner.IsRaiseHelper(Convert.ToUInt32(_insns[p].Operands[0]))) return false;
            p++;
        }
        else if (_insns[p].Mnemonic is not (WasmMnemonic.Throw or WasmMnemonic.ThrowRef))
        {
            return false;
        }
        return p < _insns.Count && _insns[p].Mnemonic == WasmMnemonic.Unreachable;
    }

    private static bool SameSubstState(Expr a, Expr b) =>
        ReferenceEquals(a, b)
        || (a is FrameAddrExpr fa && b is FrameAddrExpr fb && fa.Offset == fb.Offset)
        || (a is FramePairExpr pa && b is FramePairExpr pb && pa.HalfSize == pb.HalfSize && SameSubstState(pa.Low, pb.Low) && SameSubstState(pa.High, pb.High))
        || (a is ArgExpr aa && b is ArgExpr ab && ReferenceEquals(aa.Parameter, ab.Parameter))
        || (a is LocalExpr la && b is LocalExpr lb && ReferenceEquals(la.Local, lb.Local))
        || (a is ConstExpr ca && b is ConstExpr cb && ca.Value == cb.Value && ca.Kind == cb.Kind)
        || (a is MarkerExpr ma && b is MarkerExpr mb && ma.Marker == mb.Marker && ma.Index == mb.Index && ma.Usage == mb.Usage);

    private static void IntersectDict<TK, TV>(Dictionary<TK, TV> target, Dictionary<TK, TV> other, Func<TV, TV, bool> equals) where TK : notnull
    {
        if (target.Count == 0) return;
        List<TK>? remove = null;
        foreach (var (k, v) in target)
        {
            if (!other.TryGetValue(k, out var ov) || !equals(v, ov))
                (remove ??= []).Add(k);
        }
        if (remove is not null)
            foreach (var k in remove)
                target.Remove(k);
    }

    private void RecordBranchState(BlockFrame frame)
    {
        if (frame.Kind == WasmMnemonic.Loop) return;
        if (!frame.HasBranchState)
        {
            frame.BranchSubst = new Dictionary<int, Expr>(_subst);
            frame.BranchPointee = new Dictionary<int, TypeSignature?>(_localPointee);
            frame.BranchDisp = new Dictionary<int, int>(_localDisp);
            frame.BranchKnownType = new Dictionary<int, TypeSignature>(_localKnownType);
            frame.BranchArrayPtr = new Dictionary<int, ArrayPtrLocal>(_arrayPtrLocals);
            frame.BranchParamValue = new Dictionary<int, Expr>(_paramValue);
            frame.HasBranchState = true;
            return;
        }
        IntersectDict(frame.BranchSubst!, _subst, SameSubstState);
        IntersectDict(frame.BranchPointee!, _localPointee, static (a, b) => SignatureComparer.Default.Equals(a, b));
        IntersectDict(frame.BranchDisp!, _localDisp, static (a, b) => a == b);
        IntersectDict(frame.BranchKnownType!, _localKnownType, static (a, b) => SignatureComparer.Default.Equals(a, b));
        IntersectDict(frame.BranchArrayPtr!, _arrayPtrLocals, static (a, b) => a == b);
        IntersectDict(frame.BranchParamValue!, _paramValue, SameSubstState);
    }

    private void SkipToEnd(int i)
    {
        var depth = 0;
        for (var k = i + 1; k < _insns.Count; k++)
        {
            switch (_insns[k].Mnemonic)
            {
                case WasmMnemonic.Block or WasmMnemonic.Loop or WasmMnemonic.If: depth++; break;
                case WasmMnemonic.End:
                    if (depth == 0) { Rewind(i + 1, k); return; }
                    depth--;
                    break;
            }
        }
        throw new WasmUnsupportedException("unterminated if");
    }

    private void Rewind(int from, int to) => _insns[from] = _insns[to];

    private void EmitBr(WasmInstruction ins)
    {
        var depth = (int)Convert.ToUInt32(ins.Operands[0]);
        if (depth >= _frames.Count) throw new WasmUnsupportedException("br depth out of range");
        if (!_reachable) return;
        var frame = _frames[_frames.Count - 1 - depth];
        var count = frame.Kind == WasmMnemonic.Loop ? frame.ParamCount : frame.ResultCount;
        if (count > 0)
        {
            if (frame.Kind == WasmMnemonic.Loop) throw new WasmUnsupportedException("br to a loop with parameters");
            var locals = frame.ResultLocals ??= LocalsFor(frame, frame.Sig.Results, "brr");
            for (var k = count - 1; k >= 0; k--)
                StoreResultToBlockLocal(locals[k], Pop());
            frame.Branched = true;
            RecordBranchState(frame);
            frame.EndLabel ??= new CilInstructionLabel();
            ctx.IL.Add(CilOpCodes.Br, frame.EndLabel);
        }
        else
        {
            var label = frame.Kind == WasmMnemonic.Loop ? frame.LoopLabel! : frame.EndLabel ??= new CilInstructionLabel();
            if (frame.Kind != WasmMnemonic.Loop) { frame.Branched = true; RecordBranchState(frame); }
            ctx.IL.Add(CilOpCodes.Br, label);
        }
        TrimStack(_frames[^1].Base);
        _reachable = false;
    }

    private void EmitBrIf(WasmInstruction ins)
    {
        var depth = (int)Convert.ToUInt32(ins.Operands[0]);
        if (depth >= _frames.Count) throw new WasmUnsupportedException("br_if depth out of range");
        if (!_reachable) return;
        var frame = _frames[_frames.Count - 1 - depth];
        var count = frame.Kind == WasmMnemonic.Loop ? frame.ParamCount : frame.ResultCount;
        var cond = Pop();
        if (count == 0)
        {
            if (frame.Kind == WasmMnemonic.Block && IsArrayTypeMismatchThrowTail(frame.EndPc + 1))
            {
                Elided++;
                return;
            }
            if (frame.Kind == WasmMnemonic.Block && ContainsInitFlag(cond.Expr))
            {
                // Case A: straight tail to frame.EndPc only runs a class-init helper (e.g. BaldiScript.Hear).
                if (IsPureClassInitTail(_currentPc + 1, frame.EndPc))
                {
                    Elided++;
                    return;
                }
                // Case B: ExitTriggerScript arm 1 — `br_if 0; br 1` where outer block tail only runs a class-init helper.
                if (_currentPc + 1 < _insns.Count && _insns[_currentPc + 1].Mnemonic == WasmMnemonic.Br
                    && _insns[_currentPc + 1].Operands is { Length: > 0 } brOps)
                {
                    var outerDepth = (int)Convert.ToUInt32(brOps[0]);
                    if (outerDepth == depth + 1 && _frames.Count - 1 - outerDepth >= 0)
                    {
                        var outerFrame = _frames[_frames.Count - 1 - outerDepth];
                        if (outerFrame.Kind == WasmMnemonic.Block && outerFrame.ResultCount == 0
                            && IsPureClassInitTail(frame.EndPc + 1, outerFrame.EndPc))
                        {
                            Elided++;
                            return;
                        }
                    }
                }
                // Case C: ExitTriggerScript arm 2 — `br_if outer; end; <class-init>; end`.
                if (depth > 0 && _currentPc + 1 < _insns.Count && _insns[_currentPc + 1].Mnemonic == WasmMnemonic.End
                    && IsPureClassInitTail(_currentPc + 2, frame.EndPc))
                {
                    Elided++;
                    return;
                }
            }
            Expr.EmitAs(ctx, cond.Expr, _f.Int32);
            if (frame.Kind == WasmMnemonic.Loop) ctx.IL.Add(CilOpCodes.Brtrue, frame.LoopLabel!);
            else { frame.Branched = true; RecordBranchState(frame); ctx.IL.Add(CilOpCodes.Brtrue, frame.EndLabel ??= new CilInstructionLabel()); }
            return;
        }
        if (frame.Kind == WasmMnemonic.Loop) throw new WasmUnsupportedException("br_if to a loop with parameters");
        var locals = frame.ResultLocals ??= LocalsFor(frame, frame.Sig.Results, "brr");
        var values = new WValue[count];
        for (var k = count - 1; k >= 0; k--) values[k] = Pop();
        for (var k = 0; k < count; k++)
        {
            Expr.EmitAs(ctx, values[k].Expr, locals[k].VariableType);
            ctx.IL.Add(CilOpCodes.Stloc, locals[k]);
        }
        var cont = new CilInstructionLabel();
        Expr.EmitAs(ctx, cond.Expr, _f.Int32);
        ctx.IL.Add(CilOpCodes.Brfalse, cont);
        frame.Branched = true;
        RecordBranchState(frame);
        ctx.IL.Add(CilOpCodes.Br, frame.EndLabel ??= new CilInstructionLabel());
        cont.Instruction = ctx.IL.Add(CilOpCodes.Nop);
        foreach (var v in values) Push(v);
    }

    private void EmitBrTable(WasmInstruction ins)
    {
        var labels = (ulong[])ins.Operands[0];
        var defaultDepth = (int)Convert.ToUInt32(ins.Operands[1]);
        if (!_reachable) return;
        var index = Pop();
        var frame0 = _frames[_frames.Count - 1 - defaultDepth];
        var count = frame0.Kind == WasmMnemonic.Loop ? frame0.ParamCount : frame0.ResultCount;
        if (count > 0 && _frames.Any(f => f.Kind == WasmMnemonic.Loop && f.ParamCount > 0))
            throw new WasmUnsupportedException("br_table to a loop with parameters");

        var temps = new CilLocalVariable[count];
        for (var k = count - 1; k >= 0; k--)
        {
            var v = Pop();
            temps[k] = NewLocal(v.Expr.Type is { } t && Expr.KindOf(t) is ValueKind.Ref ? t : TypeOf(v.Wasm));
            Expr.EmitAs(ctx, v.Expr, temps[k].VariableType);
            ctx.IL.Add(CilOpCodes.Stloc, temps[k]);
        }
        Expr.EmitAs(ctx, index.Expr, _f.Int32);
        var cases = new CilInstructionLabel[labels.Length];
        for (var k = 0; k < cases.Length; k++) cases[k] = new CilInstructionLabel();
        ctx.IL.Add(CilOpCodes.Switch, cases);
        EmitBrTableTarget(defaultDepth, temps);
        for (var k = 0; k < cases.Length; k++)
        {
            cases[k].Instruction = ctx.IL.Add(CilOpCodes.Nop);
            EmitBrTableTarget((int)labels[k], temps);
        }
        _reachable = false;
        TrimStack(_frames[^1].Base);
    }

    private void EmitBrTableTarget(int depth, CilLocalVariable[] temps)
    {
        var frame = _frames[_frames.Count - 1 - depth];
        if (frame.Kind == WasmMnemonic.Loop)
        {
            if (frame.ParamCount != 0) throw new WasmUnsupportedException("br_table to a loop with parameters");
            ctx.IL.Add(CilOpCodes.Br, frame.LoopLabel!);
            return;
        }
        var locals = frame.ResultLocals ??= LocalsFor(frame, frame.Sig.Results, "brr");
        for (var k = 0; k < temps.Length; k++)
        {
            var converted = temps[k].VariableType;
            var target = locals[k].VariableType;
            if (SignatureComparer.Default.Equals(converted, target))
            {
                ctx.IL.Add(CilOpCodes.Ldloc, temps[k]);
                ctx.IL.Add(CilOpCodes.Stloc, locals[k]);
            }
            else
            {
                ctx.IL.Add(CilOpCodes.Ldloc, temps[k]);
                Expr.Convert(ctx, Expr.KindOf(converted), Expr.KindOf(target), target);
                ctx.IL.Add(CilOpCodes.Stloc, locals[k]);
            }
        }
        frame.Branched = true;
        RecordBranchState(frame);
        ctx.IL.Add(CilOpCodes.Br, frame.EndLabel ??= new CilInstructionLabel());
    }

    internal static CilMethodBody LiftStandaloneForTests(
        ModuleDefinition module,
        MethodDefinition method,
        WasmFuncType sig,
        List<byte> declaredLocals,
        List<WasmInstruction> insns)
    {
        var intrinsics = StubAssemblyBuilder.CreateIntrinsics(module);
        var body = new CilMethodBody { InitializeLocals = true };
        var ctx = new EmitContext(body.Instructions, module, intrinsics);
        var mSig = method.Signature!;
        var shape = new MethodShape(0, IsStatic: true, DeclaringIsValueType: false, HasReturnBuffer: false,
            mSig.ReturnType, mSig.ParameterTypes.ToArray());
        var emit = new WasmMethodEmit(null!, ctx, body, method, shape, null);
        emit.Run(sig, declaredLocals, insns);
        body.Instructions.OptimizeMacros();
        method.CilMethodBody = body;
        body.ComputeMaxStack();
        return body;
    }
}
