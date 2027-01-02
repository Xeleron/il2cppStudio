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

/// <summary>
/// AAPCS32 (ARMv7 / Thumb-2) native method lifter using the pure-C# ARM32 decoder, lifting directly into
/// shared Unified IR expressions and CIL method bodies for Android armeabi-v7a.
/// </summary>
public sealed partial class Arm32Lifter(NativeSymbolizer sym, StubAssemblyBuilder stubs, Arm32Disassembler disasm,
    IDiagnosticSink sink, Runtime.RuntimeHelperMap? helpers = null) : IMethodLifter
{
    /// <summary>What the current NZCV flags were computed from. Only the conditions each source
    /// determines exactly are modeled; the rest become visible residue.</summary>
    internal enum Arm32FlagKind { Unknown, Compare, ResultSignZero, FloatCompare }

    /// <summary>
    /// The exact condition a flag source determines, or visible residue for a condition it does not
    /// determine (overflow vs/vc and sign mi/pl after a compare, carry/overflow conditions after an
    /// arithmetic/logical result, any condition on unknown flags). Never a substituted comparison.
    /// </summary>
    internal static Expr Arm32Condition(Arm32FlagKind kind, Expr? left, Expr? right, string cond)
    {
        if (cond == "al") return new ConstExpr(1, ValueKind.I4);
        if (kind == Arm32FlagKind.Unknown || left is null)
            return new NativeExpr($"arm32_cond_{cond}", ValueKind.I4);
        var r = right ?? new ConstExpr(0, left.Kind == ValueKind.R8 ? ValueKind.R8 : left.Kind == ValueKind.R4 ? ValueKind.R4 : ValueKind.I4);
        Expr Residue() => new NativeExpr($"arm32_cond_{cond}", ValueKind.I4);
        switch (kind)
        {
            case Arm32FlagKind.ResultSignZero:
            {
                var zero = new ConstExpr(0, ValueKind.I4);
                return cond switch
                {
                    "eq" => new CompareExpr(Condition.Eq, left, zero),
                    "ne" => new CompareExpr(Condition.Ne, left, zero),
                    "mi" => new CompareExpr(Condition.Lt, left, zero),
                    "pl" => new CompareExpr(Condition.Ge, left, zero),
                    _ => Residue(),
                };
            }
            case Arm32FlagKind.FloatCompare:
                // After a float compare NZCV is 0110 (equal), 1000 (less), 0010 (greater) or
                // 0011 (unordered), so several conditions include the unordered outcome.
                return cond switch
                {
                    "eq" => new CompareExpr(Condition.Eq, left, r),
                    "ne" => new CompareExpr(Condition.Ne, left, r),
                    "lt" => new CompareExpr(Condition.LtUn, left, r),
                    "mi" or "lo" or "cc" => new CompareExpr(Condition.Lt, left, r),
                    "le" => new CompareExpr(Condition.LeOrUnordered, left, r),
                    "ls" => new CompareExpr(Condition.Le, left, r),
                    "gt" => new CompareExpr(Condition.Gt, left, r),
                    "hi" => new CompareExpr(Condition.GtUn, left, r),
                    "ge" => new CompareExpr(Condition.Ge, left, r),
                    "pl" or "hs" or "cs" => new CompareExpr(Condition.GeOrUnordered, left, r),
                    "vs" => new CompareExpr(Condition.Unordered, left, r),
                    "vc" => new CompareExpr(Condition.Ordered, left, r),
                    _ => Residue(),
                };
            default: // Compare: signed/unsigned order is exact; N (mi/pl) and V (vs/vc) are not the order.
                return cond switch
                {
                    "eq" => new CompareExpr(Condition.Eq, left, r),
                    "ne" => new CompareExpr(Condition.Ne, left, r),
                    "lt" => new CompareExpr(Condition.Lt, left, r),
                    "le" => new CompareExpr(Condition.Le, left, r),
                    "ls" => new CompareExpr(Condition.LeUn, left, r),
                    "gt" => new CompareExpr(Condition.Gt, left, r),
                    "ge" => new CompareExpr(Condition.Ge, left, r),
                    "hi" => new CompareExpr(Condition.GtUn, left, r),
                    "lo" or "cc" => new CompareExpr(Condition.LtUn, left, r),
                    "hs" or "cs" => new CompareExpr(Condition.GeUn, left, r),
                    _ => Residue(),
                };
        }
    }

    private readonly Dictionary<string, int> _typeIndex = MemoryResolver.BuildTypeIndex(sym.Model);

    private sealed class Block(int start, ulong va)
    {
        public int Start { get; } = start;
        public int End { get; set; }
        public ulong Va { get; } = va;
        public CilInstructionLabel Label { get; } = new();
        public List<Block> Successors { get; } = [];
        public List<Block> Predecessors { get; } = [];
        public bool IsTrap { get; set; }
    }

    public LiftResult Lift(int methodIndex)
    {
        using var _abiScope = ArgumentLocations.Push(NativeAbi.Win32);
        var md = sym.Metadata;
        var image = stubs.ImageOfType(md.Methods[methodIndex].DeclaringType);
        if (image < 0) return new(methodIndex, false, 0, 0, 0, 0, 0, "no image");
        var stub = stubs.GetModule(image);
        var method = stubs.GetMethodDef(methodIndex);
        var va = sym.Map.GetMethodVa(methodIndex);
        var donorSpec = -1;
        if (va == 0 && method is not null && !method.IsAbstract && sym.Map.TryGetGenericDonor(methodIndex, out var donorVa, out var specIdx))
        {
            va = donorVa;
            donorSpec = specIdx;
        }
        if (method is null || va == 0 || method.IsAbstract) return new(methodIndex, false, 0, 0, 0, 0, 0, "no native code");

        var loc = (ulong ip) => new DiagnosticLocation { Rva = ip - sym.Registration.Reader.ImageBase, MethodName = sym.MethodName(methodIndex) };
        try
        {
            var (start, end) = sym.Map.GetFunctionBounds(va, 0x10000);
            var (_, fullEnd) = sym.Map.GetFunctionBoundsUncapped(va);
            if (sym.Registration.Reader.TryGetRangeEnd(start, out var rangeEnd) && rangeEnd < fullEnd) fullEnd = rangeEnd;
            var sliceLength = (int)Math.Min(end - start, 0x10000UL);
            var capUnread = fullEnd > start + (ulong)sliceLength
                ? (int)Math.Min(int.MaxValue, fullEnd - start - (ulong)sliceLength)
                : 0;
            if (capUnread > 0)
                sink.Warn(DiagnosticCategory.Lifting, DiagnosticCodes.DisassemblyTruncated,
                    $"ARMv7 disassembly truncated at 0x10000 byte limit: {capUnread} byte(s) unread", loc(start));
            var code = sym.Registration.Reader.Slice(start, sliceLength);
            var insns = disasm.DisassembleInstructions(code, start, out var isThumb, out var decodedBytes);
            if (isThumb)
                insns = TrimLiteralPoolAfterReturn(insns, start, end);
            if (insns.Count == 0 && code.Length >= 2)
            {
                var off = Math.Min(decodedBytes, code.Length);
                var rawHex = Convert.ToHexString(code.Slice(off, Math.Min(8, code.Length - off)));
                sink.Warn(DiagnosticCategory.Lifting, DiagnosticCodes.DisassemblyFailed,
                    $"ARMv7/Thumb decode stopped at RVA 0x{start + (ulong)off - sym.Registration.Reader.ImageBase:X} (offset +0x{off:X}): raw bytes [{rawHex}]",
                    loc(start + (ulong)off));
            }
            if (insns.Count == 0) return new(methodIndex, false, 0, 0, 0, 0, 0, "empty function");

            var helperResolver = new Arm32HelperClassifier(sym.Registration.Reader, disasm);
            var (v16Usages, v16InitFlags) = md.Version.Major < 19
                ? ScanV16InitBlock(insns, isThumb, sym, helperResolver)
                : (new Dictionary<uint, MetadataUsage>(), new HashSet<uint>());

            var blocks = BuildBlocks(insns, sym, helperResolver);
            var blockToIdx = new Dictionary<Block, int>(blocks.Count);
            for (var i = 0; i < blocks.Count; i++) blockToIdx[blocks[i]] = i;

            var analyzerInput = blocks
                .Select(b => (b.Start, b.End, b.Va, (IReadOnlyList<int>)[.. b.Successors.Select(s => blockToIdx[s])]))
                .ToList();
            var frameAnalyzer = Arm32FrameAnalyzer.Analyze(insns, analyzerInput, ins =>
                TryBranchTarget(ins, out var bc, out var bt) ? (true, bc, bt) : (false, null, 0UL));

            var order = TopologicalOrder(blocks);
            var reachableSet = order.Select(b => blockToIdx[b]).ToHashSet();

            var elidedInsns = FindElidedNullChecks(insns, sym, helperResolver);
            var body = new CilMethodBody { InitializeLocals = true };
            var notes = new List<string>();
            var ctx = new EmitContext(body.Instructions, stub.Module, stub.Intrinsics) { Log = notes.Add };
            var mem = new MemoryResolver(md, sym.Model, sym.Registration, sym.Names, stubs, stub.Module, _typeIndex, pointerSize: 4, hasTypeObjectField: sym.HasTypeObjectField);
            var shape = MethodShape.Create(md, sym.Registration, stubs, mem, stub.Module, methodIndex, -1);

            var ehPlan = Arm32EhRecovery.TryAnalyze(insns, analyzerInput, reachableSet, helperResolver, sym, stubs, stub.Module, v16Usages, isThumb);

            var funcEnd = Math.Max(insns[^1].Address + (ulong)insns[^1].Size, end);
            var tr = new Translator(sym, stubs, stub.Module, method, shape, mem, body, helpers, helperResolver,
                v16Usages, v16InitFlags, frameAnalyzer, isThumb, elidedInsns, notes, start, funcEnd);

            if (ehPlan is not null && TryEmitWithEh(ctx, body, tr, insns, blocks, blockToIdx, order, ehPlan))
            {
                // Structured EH emitted cleanly
            }
            else
            {
                var emitted = order.ToHashSet();
                for (var bi = 0; bi < order.Count; bi++)
                {
                    var b = order[bi];
                    b.Label.Instruction = ctx.IL.Add(CilOpCodes.Nop);
                    tr.EnterBlock(b, isEntry: b == blocks[0]);
                    if (b.IsTrap)
                    {
                        ctx.IL.Add(CilOpCodes.Ldnull);
                        ctx.IL.Add(CilOpCodes.Throw);
                        continue;
                    }
                    tr.TranslateBlock(ctx, insns, b, bi + 1 < order.Count ? order[bi + 1] : null, emitted);
                }
            }

            if (body.Instructions.Count == 0 || body.Instructions[^1].OpCode.Code is not (CilCode.Ret or CilCode.Throw or CilCode.Br or CilCode.Leave or CilCode.Endfinally))
                tr.EmitDefaultReturn(ctx);

            body.Instructions.OptimizeMacros();
            if (donorSpec >= 0)
                GenericBodyReparameterizer.Apply(body, stub.Module, sym.Registration, stubs, donorSpec);
            method.CilMethodBody = body;
            stub.MarkLifted(methodIndex);
            return new LiftResult(methodIndex, true, insns.Count, body.Instructions.Count, tr.Unsupported, tr.Unresolved, tr.Elided, null)
            { Notes = notes, AliasNotes = ctx.AliasNotes, Ledger = Provenance.LedgerBuilder.FromCounts(null, insns.Count, tr.Unsupported, tr.Unresolved, tr.Elided, unreadBytes: capUnread) };
        }
        catch (Exception ex)
        {
            StubAssemblyBuilder.SetPlaceholderBody(method);
            sink.Warn(DiagnosticCategory.Lifting, DiagnosticCodes.LiftFailed, $"ARMv7 lifting failed: {ex.Message}", loc(va), ex);
            return new(methodIndex, false, 0, 0, 0, 0, 0, ex.Message);
        }
    }

    // ------------------------------------------------------------------ Translator

    private sealed partial class Translator
    {
        private readonly NativeSymbolizer _sym;
        private readonly StubAssemblyBuilder _stubs;
        private readonly ModuleDefinition _module;
        private readonly MethodDefinition _method;
        private readonly MethodShape _shape;
        private readonly MemoryResolver _mem;
        private readonly CilMethodBody _body;
        private readonly CorLibTypeFactory _f;
        private readonly Runtime.RuntimeHelperMap? _helpers;
        private readonly Arm32HelperClassifier _classifier;
        private readonly Dictionary<uint, MetadataUsage> _v16Usages;
        private readonly HashSet<uint> _v16InitFlags;
        private readonly Arm32FrameAnalyzer _frameAnalyzer;
        private readonly bool _isThumb;
        private readonly HashSet<int> _elided;
        private readonly List<string> _notes;
        private readonly ulong _funcStart, _funcEnd;
        private readonly Dictionary<string, Expr> _regs = new(StringComparer.OrdinalIgnoreCase);
        private readonly Dictionary<long, Expr> _slots = [];
        private readonly Dictionary<long, CilLocalVariable> _promotedLocals = [];
        private readonly Dictionary<long, bool> _promotedZeroOnly = [];
        private readonly List<(CilInstruction ZeroPush, CilLocalVariable Local)> _zeroInits = [];
        private readonly Dictionary<long, NewObjExpr> _pendingNewObjAtSlot = [];
        private readonly Dictionary<long, ConstExpr> _constSlotValues = [];
        private readonly Dictionary<long, Expr> _blockLocalSlotValues = [];
        private readonly Dictionary<(string Reg, ValueKind Kind, string TypeName), CilLocalVariable> _spill = [];
        private readonly Dictionary<Block, Dictionary<string, Expr>> _exit = [];
        private readonly Dictionary<Block, (EmitContext Ctx, CilInstruction? Anchor)> _exitAnchors = [];
        private readonly Dictionary<Block, Dictionary<string, CilLocalVariable>> _entryLocals = [];
        private readonly HashSet<Expr> _gotValues = new(ReferenceEqualityComparer.Instance);
        private readonly HashSet<(int TypeDef, long Offset)> _writtenStructSlice = [];
        private CilLocalVariable? _retBuf;
        private long _spDelta;
        private long _fpSlotKey = -8;
        private Arm32FlagKind _flagKind;
        private Expr? _flagL, _flagR;
        private Expr? _carryExpr;
        private bool _carryIsBorrow;

        public int Unsupported { get; private set; }
        public int Unresolved { get; private set; }
        public int Elided { get; private set; }

        public Translator(NativeSymbolizer sym, StubAssemblyBuilder stubs, ModuleDefinition module, MethodDefinition method,
            MethodShape shape, MemoryResolver mem, CilMethodBody body, Runtime.RuntimeHelperMap? helpers, Arm32HelperClassifier classifier,
            Dictionary<uint, MetadataUsage> v16Usages, HashSet<uint> v16InitFlags, Arm32FrameAnalyzer frameAnalyzer,
            bool isThumb, HashSet<int> elided, List<string> notes, ulong funcStart, ulong funcEnd)
        {
            _sym = sym; _stubs = stubs; _module = module; _method = method; _shape = shape;
            _mem = mem; _body = body; _f = module.CorLibTypeFactory; _helpers = helpers; _classifier = classifier;
            _v16Usages = v16Usages; _v16InitFlags = v16InitFlags; _frameAnalyzer = frameAnalyzer;
            _isThumb = isThumb; _elided = elided; _notes = notes; _funcStart = funcStart; _funcEnd = funcEnd;
        }

        public static bool TryParseImmPublic(string text, out long val) => TryParseImm(text, out val);
        public static bool TryParseLastImmPublic(string ops, out long val)
        {
            val = 0;
            var comma = ops.LastIndexOf(',');
            return comma >= 0 && TryParseImm(ops[(comma + 1)..], out val);
        }
        public static string[] SplitArgsPublic(string ops) => SplitArgs(ops);
        public static void ParseMemPublic(string memStr, out string baseReg, out string? indexReg, out long disp) =>
            ParseMem(memStr, out baseReg, out indexReg, out disp);

        internal static bool IsNonCondMnemonic(string m) =>
            m is "ldrsb" or "ldrsh" or "vsqrt.f32" or "vsqrt.f64"
                or "vadd.f32" or "vadd.f64" or "vsub.f32" or "vsub.f64"
                or "vmul.f32" or "vmul.f64" or "vdiv.f32" or "vdiv.f64"
                or "vnmul.f32" or "vnmul.f64"
                or "vmla.f32" or "vmla.f64" or "vmls.f32" or "vmls.f64"
                or "vnmla.f32" or "vnmla.f64" or "vnmls.f32" or "vnmls.f64"
                or "vcmp.f32" or "vcmp.f64" or "vcmpe.f32" or "vcmpe.f64"
                or "vneg.f32" or "vneg.f64" or "vabs.f32" or "vabs.f64"
                or "vmov.f32" or "vmov.f64" or "vmov.i32" or "vmov.i16" or "vmov.i8" or "vmov.i64"
                or "vld1.32" or "vld1.64" or "vld1.8" or "vst1.32" or "vst1.64" or "vst1.8";

        private CilLocalVariable NewLocal(TypeSignature t) { var l = new CilLocalVariable(t); _body.LocalVariables.Add(l); return l; }

        private TypeSignature DefaultTypeForSlot(long key, ValueKind fallbackKind)
        {
            if (_frameAnalyzer.Slots.TryGetValue(key, out var info))
            {
                if (info.HasDoubleAccess) return _f.Double;
                if (info.HasFloatAccess) return _f.Single;
                if (info.HasByteAccess) return _f.Boolean;
                if (info.HasHalfAccess) return _f.Int16;
            }
            return fallbackKind switch
            {
                ValueKind.R4 => _f.Single,
                ValueKind.R8 => _f.Double,
                ValueKind.I8 => _f.Int64,
                ValueKind.Ref => _f.Object,
                _ => _f.Int32,
            };
        }

        private CilLocalVariable GetOrCreatePromotedLocal(long key, TypeSignature? hintType, ValueKind fallbackKind = ValueKind.I4)
        {
            if (!_promotedLocals.TryGetValue(key, out var loc))
            {
                var t = hintType ?? DefaultTypeForSlot(key, fallbackKind);
                loc = NewLocal(t);
                _promotedLocals[key] = loc;
                _promotedZeroOnly[key] = hintType is null;
                return loc;
            }
            if (hintType is not null && !SignatureComparer.Default.Equals(loc.VariableType, hintType))
            {
                var wasTentative = _promotedZeroOnly.GetValueOrDefault(key);
                var hintKind = Expr.KindOf(hintType);
                var curKind = Expr.KindOf(loc.VariableType);
                // Refine tentative zero-only local to concrete type, or safe same-family upgrades.
                // Never upgrade a concrete non-tentative I4 local to Ref (e.g. stack-slot reuse between int counter and a class).
                var hasNonZeroI4Use = !wasTentative && curKind == ValueKind.I4
                    || (curKind == ValueKind.I4 && _body.Instructions.Any(ins => Equals(ins.Operand, loc) && ins.OpCode != CilOpCodes.Stloc));
                var shouldUpgrade = (wasTentative && !(hasNonZeroI4Use && hintKind == ValueKind.Ref))
                    || (!hasNonZeroI4Use && curKind == ValueKind.I4 && hintKind is ValueKind.R4 or ValueKind.R8 or ValueKind.I8)
                    || (curKind == ValueKind.R4 && hintKind == ValueKind.Struct)
                    || (loc.VariableType.FullName == "System.Object" && hintKind == ValueKind.Ref && hintType.FullName != "System.Object")
                    || (loc.VariableType.FullName == "System.Int32" && hintType.FullName == "System.Boolean");
                if (shouldUpgrade && !(curKind == ValueKind.Ref && hintKind == ValueKind.I4))
                {
                    var wasR4ToStruct = curKind == ValueKind.R4 && hintKind == ValueKind.Struct;
                    loc.VariableType = hintType;
                    _promotedZeroOnly[key] = false;
                    RewriteZeroPushesForLocal(loc, hintType);
                    if (wasR4ToStruct && _mem.TypeDefOf(hintType) is >= 0 and var sTd
                        && _mem.StructField(new LocalExpr(loc), sTd, 0) is FieldExpr fe0)
                    {
                        for (var i = 0; i < _body.Instructions.Count; i++)
                        {
                            var ins = _body.Instructions[i];
                            if (ins.OpCode == CilOpCodes.Ldloc && ReferenceEquals(ins.Operand, loc))
                            {
                                ins.OpCode = CilOpCodes.Ldloca;
                                _body.Instructions.Insert(i + 1, new CilInstruction(CilOpCodes.Ldfld, fe0.Field));
                                i++;
                            }
                        }
                    }
                }
            }
            return loc;
        }

        private void RewriteZeroPushesForLocal(CilLocalVariable loc, TypeSignature targetType)
        {
            var tk = Expr.KindOf(targetType);
            foreach (var (pushIns, zLoc) in _zeroInits)
            {
                if (zLoc != loc) continue;
                switch (tk)
                {
                    case ValueKind.Ref:
                        pushIns.OpCode = CilOpCodes.Ldnull;
                        pushIns.Operand = null;
                        break;
                    case ValueKind.R4:
                        pushIns.OpCode = CilOpCodes.Ldc_R4;
                        pushIns.Operand = 0f;
                        break;
                    case ValueKind.R8:
                        pushIns.OpCode = CilOpCodes.Ldc_R8;
                        pushIns.Operand = 0d;
                        break;
                    case ValueKind.I8:
                        pushIns.OpCode = CilOpCodes.Ldc_I8;
                        pushIns.Operand = 0L;
                        break;
                }
            }
        }

        public void SeedEmptyEntry(Block b)
        {
            _regs.Clear();
            if (_frameAnalyzer.Slots.Keys.Any(k => k < 0) || !_shape.IsStatic)
                _regs["fp"] = new StackAddrPlaceholder(_fpSlotKey);
        }

        public void BindCaughtException(EmitContext ctx, int caughtExFpOffset, TypeSignature? exType)
        {
            if (caughtExFpOffset == 0)
            {
                ctx.IL.Add(CilOpCodes.Pop);
                return;
            }
            // Standard ARMv7 prologue pushed at least {fp, lr} => fp at sp_entry - 8 (or compute from promoted keys near offset)
            long key = caughtExFpOffset - 8L;
            if (_frameAnalyzer.PromotedKeys.Contains(caughtExFpOffset - 16L)) key = caughtExFpOffset - 16L;
            else if (_frameAnalyzer.PromotedKeys.Contains(caughtExFpOffset - 8L)) key = caughtExFpOffset - 8L;
            var loc = GetOrCreatePromotedLocal(key, exType ?? _f.Object, ValueKind.Ref);
            ctx.IL.Add(CilOpCodes.Stloc, loc);
        }

        public void EnterBlock(Block b, bool isEntry)
        {
            if (isEntry)
            {
                _regs.Clear();
                _slots.Clear();
                var rIdx = 0;
                var stackOff = 0L;
                void PlaceArgExpr(Expr expr, int words, bool align8)
                {
                    if (align8)
                    {
                        if (rIdx < 4 && (rIdx & 1) != 0) rIdx++;
                        else if (rIdx >= 4 && (stackOff & 7) != 0) stackOff += 4;
                    }
                    if (words == 2)
                    {
                        var isDbl = expr.Kind == ValueKind.R8;
                        Expr lo = isDbl ? new DoubleToHalfExpr(expr, false) : new Half64Expr(expr, false);
                        Expr hi = isDbl ? new DoubleToHalfExpr(expr, true) : new Half64Expr(expr, true);
                        if (rIdx + 1 < 4)
                        {
                            _regs[$"r{rIdx++}"] = lo;
                            _regs[$"r{rIdx++}"] = hi;
                        }
                        else
                        {
                            rIdx = 4;
                            _slots[stackOff] = lo;
                            _slots[stackOff + 4] = hi;
                            stackOff += 8;
                        }
                        return;
                    }
                    if (rIdx < 4) _regs[$"r{rIdx++}"] = expr;
                    else
                    {
                        _slots[stackOff] = expr;
                        stackOff += 4;
                    }
                }

                if (_shape.HasReturnBuffer)
                {
                    _retBuf = NewLocal(_shape.ReturnType);
                    PlaceArgExpr(new AddressExpr(new LocalExpr(_retBuf)), 1, false);
                }
                if (!_shape.IsStatic)
                {
                    var dt = _method.DeclaringType!;
                    TypeSignature declType = dt.GenericParameters.Count > 0
                        ? new GenericInstanceTypeSignature(dt, _shape.DeclaringIsValueType,
                            [.. Enumerable.Range(0, dt.GenericParameters.Count).Select(gi => new GenericParameterSignature(GenericParameterType.Type, gi))])
                        : dt.ToTypeSignature(_shape.DeclaringIsValueType);
                    var thisE = _shape.DeclaringIsValueType
                        ? new AddressExpr(new ThisStructExpr(declType))
                        : (Expr)new ArgExpr(_method.Parameters.ThisParameter!, declType);
                    PlaceArgExpr(thisE, 1, false);
                }
                else if (_sym.Metadata.Version.StaticMethodsTakeDummyThis)
                {
                    PlaceArgExpr(new ConstExpr(0, ValueKind.I4), 1, false);
                }

                for (var p = 0; p < _shape.Parameters.Count && p < _method.Parameters.Count; p++)
                {
                    var pt = _shape.Parameters[p];
                    var arg = new ArgExpr(_method.Parameters[p], pt);
                    var pk = Expr.KindOf(pt);
                    if (pt is ByReferenceTypeSignature)
                    {
                        PlaceArgExpr(arg, 1, false);
                    }
                    else if (pk is ValueKind.I8 or ValueKind.R8)
                    {
                        PlaceArgExpr(arg, 2, align8: true);
                    }
                    else if (pk == ValueKind.Struct)
                    {
                        var sz = _mem.ValueSize(pt);
                        if (sz > 4)
                        {
                            var words = (sz + 3) / 4;
                            // AAPCS32 passes multi-word structs directly in rIdx.. / caller stack
                            if (sz <= 16)
                            {
                                var addrArg = new AddressExpr(arg);
                                PlaceArgExpr(addrArg, 1, false);
                                for (var w = 1; w < words; w++)
                                    PlaceArgExpr(_mem.Load(addrArg, null, 1, w * 4L, 4) ?? new ConstExpr(0, ValueKind.I4), 1, false);
                            }
                            else
                            {
                                PlaceArgExpr(new AddressExpr(arg), 1, false);
                            }
                        }
                        else
                        {
                            PlaceArgExpr(arg, 1, false);
                        }
                    }
                    else
                    {
                        PlaceArgExpr(arg, 1, false);
                    }
                }
                PlaceArgExpr(new MarkerExpr(MarkerKind.MethodInfo, _shape.MethodIndex, "method"), 1, false);
                return;
            }

            var donePreds = b.Predecessors.Where(_exit.ContainsKey).ToList();
            if (donePreds.Count == 0)
            {
                _blockLocalSlotValues.Clear();
                if (_frameAnalyzer.Slots.Keys.Any(k => k < 0) && !_regs.ContainsKey("fp"))
                    _regs["fp"] = new StackAddrPlaceholder(_fpSlotKey);
                return;
            }
            _regs.Clear();
            _blockLocalSlotValues.Clear();
            if (donePreds.Count == 1)
            {
                foreach (var kv in _exit[donePreds[0]]) _regs[kv.Key] = kv.Value;
                if (_frameAnalyzer.Slots.Keys.Any(k => k < 0) && !_regs.ContainsKey("fp"))
                    _regs["fp"] = new StackAddrPlaceholder(_fpSlotKey);
                return;
            }
            var commonKeys = _exit[donePreds[0]].Keys.Where(k => donePreds.All(p => _exit[p].ContainsKey(k))).ToList();
            foreach (var r in commonKeys)
            {
                var vals = donePreds.Select(p => _exit[p][r]).ToList();
                var first = vals[0];
                if (vals.All(v => SameValue(v, first)))
                {
                    _regs[r] = first;
                    continue;
                }
                if (vals.All(v => v is LocalExpr) && vals.Cast<LocalExpr>().Select(l => l.Local).Distinct().ToList() is [var sameLocal])
                {
                    _regs[r] = new LocalExpr(sameLocal);
                    (_entryLocals[b] = _entryLocals.TryGetValue(b, out var m0) ? m0 : [])[r] = sameLocal;
                    continue;
                }
                var phiType = JoinPhiHelpers.ChooseSlotPhiType(vals, _f, _mem);
                if (phiType is null)
                {
                    if (vals.Any(v => v.Kind == ValueKind.I4) && vals.All(v => v.Kind is ValueKind.I4 or ValueKind.Ref))
                        phiType = _f.Int32;
                    else if (vals.All(v => v.Kind == ValueKind.Ref))
                        phiType = _f.Object;
                    else
                        phiType = first.Kind == ValueKind.R8 ? _f.Double : first.Kind == ValueKind.R4 ? _f.Single : first.Kind == ValueKind.I8 ? _f.Int64 : first.Kind == ValueKind.Ref ? _f.Object : _f.Int32;
                }
                var phiLocal = NewLocal(phiType);
                (_entryLocals[b] = _entryLocals.TryGetValue(b, out var m) ? m : [])[r] = phiLocal;
                foreach (var p in donePreds)
                {
                    var val = _exit[p][r];
                    if (val is LocalExpr le && le.Local == phiLocal) continue;
                    if (_exitAnchors.TryGetValue(p, out var exitInfo))
                        SpliceArm32PhiStore(exitInfo.Ctx, p, val, phiLocal);
                }
                _regs[r] = new LocalExpr(phiLocal);
            }
            if (_frameAnalyzer.Slots.Keys.Any(k => k < 0) && !_regs.ContainsKey("fp"))
                _regs["fp"] = new StackAddrPlaceholder(_fpSlotKey);
        }

        public void TranslateBlockStatementsOnly(EmitContext ctx, IReadOnlyList<Arm32Insn> insns, Block b)
        {
            for (var i = b.Start; i < b.End; i++)
            {
                if (_elided.Contains(i)) { Elided++; continue; }
                TranslateOne(ctx, insns[i]);
            }
        }

        public void TranslateBlock(
            EmitContext ctx, IReadOnlyList<Arm32Insn> insns, Block b, Block? nextInEmit, HashSet<Block> emitted,
            CilInstructionLabel? leaveTarget = null, Func<Block, bool>? leaveWhenBranchTo = null)
        {
            void JumpTo(Block targetB)
            {
                if (leaveTarget is not null && leaveWhenBranchTo is not null && leaveWhenBranchTo(targetB))
                    ctx.IL.Add(CilOpCodes.Leave, leaveTarget);
                else if (emitted.Contains(targetB) && targetB != nextInEmit)
                    ctx.IL.Add(CilOpCodes.Br, targetB.Label);
            }

            for (var i = b.Start; i < b.End; i++)
            {
                if (_elided.Contains(i)) { Elided++; continue; }
                var ins = insns[i];
                if (IsReturn(ins))
                {
                    EmitReturn(ctx);
                    return;
                }
                if (TryBranchTarget(ins, out var cond, out var target))
                {
                    if (cond is null && i + 1 < insns.Count && target == insns[i + 1].Address)
                        continue;
                    if (cond is null)
                    {
                        if (target < _funcStart || target >= _funcEnd) { EmitCallTarget(ctx, target); EmitReturn(ctx); return; }
                        SpillOut(ctx, b);
                        if (b.Successors.Count == 1)
                            JumpTo(b.Successors[0]);
                        return;
                    }
                    var targetBlock = b.Successors.FirstOrDefault(s => s.Va == target && (emitted.Contains(s) || (leaveWhenBranchTo?.Invoke(s) ?? false)));
                    var ft = b.Successors.FirstOrDefault(s => s != targetBlock && (emitted.Contains(s) || (leaveWhenBranchTo?.Invoke(s) ?? false)))
                        ?? (b.Successors.Count > 1 ? b.Successors[1] : null);
                    if (targetBlock is null)
                    {
                        Elided++;
                        continue;
                    }
                    var cmpExpr = BuildBranchCondition(ins, cond);
                    SpillOut(ctx, b);
                    if (cmpExpr is MarkerExpr { Marker: MarkerKind.InitFlag } mf)
                    {
                        Elided++;
                        if (mf.Describe() == "cctor_guard")
                            JumpTo(targetBlock);
                        else
                        {
                            if (cond == "ne") JumpTo(targetBlock);
                            else if (ft is not null) JumpTo(ft);
                        }
                        return;
                    }
                    cmpExpr.Emit(ctx);
                    if (leaveTarget is not null && leaveWhenBranchTo is not null && leaveWhenBranchTo(targetBlock))
                    {
                        var skipLeave = new CilInstructionLabel();
                        ctx.IL.Add(CilOpCodes.Brfalse, skipLeave);
                        ctx.IL.Add(CilOpCodes.Leave, leaveTarget);
                        skipLeave.Instruction = ctx.IL.Add(CilOpCodes.Nop);
                    }
                    else
                    {
                        ctx.IL.Add(CilOpCodes.Brtrue, targetBlock.Label);
                    }
                    if (ft is not null) JumpTo(ft);
                    return;
                }
                TranslateOne(ctx, ins);
            }
            SpillOut(ctx, b);
            if (b.Successors.Count == 1)
                JumpTo(b.Successors[0]);
        }

    }
}
