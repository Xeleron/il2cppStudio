using System.Collections.Concurrent;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Registration;
using WasmDisassembler;

namespace Il2CppStudio.Core.Lifting.Wasm;

/// <summary>Thrown when this method uses a wasm construct the lifter does not model; the method fails cleanly.</summary>
public sealed class WasmUnsupportedException(string message) : Exception(message);

/// <summary>
/// Lifts IL2CPP WebAssembly function bodies into CIL. IL2CPP compiles every method with the wasm32 ABI
/// <c>[ret buffer*] [this] params… [const MethodInfo*]</c>: structs are always passed and returned through
/// pointers, primitives travel as i32/i64/f32/f64, and the trailing MethodInfo pointer is unused by the callee.
/// The interpreter evaluates the stack machine symbolically (expressions are emitted where they are consumed), so
/// struct field accesses, array indexing and static fields become real C# instead of raw linear-memory reads.
/// </summary>
public sealed class WasmLifter(NativeSymbolizer sym, StubAssemblyBuilder stubs, WasmBinaryImage wasm, IDiagnosticSink sink) : IMethodLifter
{
    private readonly Dictionary<string, int> _typeIndex = MemoryResolver.BuildTypeIndex(sym.Model);

    /// <summary>Function index → the function-table slots (IL2CPP method pointers) that reference it.</summary>
    private Dictionary<uint, List<ulong>>? _slotsByFunction;
    private readonly ConcurrentDictionary<uint, bool> _raiseHelperCache = new();

    public bool SupportsParallelLifting => true;

    public LiftResult Lift(int methodIndex)
    {
        ArgumentLocations.Abi = NativeAbi.Wasm32;
        var md = sym.Metadata;
        var image = stubs.ImageOfType(md.Methods[methodIndex].DeclaringType);
        if (image < 0) return new(methodIndex, false, 0, 0, 0, 0, 0, "no image");
        var stub = stubs.GetModule(image);
        var method = stubs.GetMethodDef(methodIndex);
        var slot = sym.Map.GetMethodVa(methodIndex);
        if (method is null || slot == 0 || method.IsAbstract) return new(methodIndex, false, 0, 0, 0, 0, 0, "no native code");
        if (!wasm.TryGetFunction(slot, out var function, out var funcType)) return new(methodIndex, false, 0, 0, 0, 0, 0, "no native code");
        if (TryUnwrapAdjustorThunk(function, out var inner)
            && wasm.TryGetFunctionType(inner, out var innerFt)
            && !wasm.FunctionBody(inner).IsEmpty)
        {
            function = inner;
            funcType = innerFt;
        }
        var bodyBytes = wasm.FunctionBody(function);
        if (bodyBytes.IsEmpty) return new(methodIndex, false, 0, 0, 0, 0, 0, "no native code");
        var loc = (ulong ip) => new DiagnosticLocation { Rva = ip, MethodName = sym.MethodName(methodIndex) };
        if (!WasmBinaryImage.TryReadLocals(bodyBytes, out var locals, out var codeStart))
        {
            var rawHex = Convert.ToHexString(bodyBytes[..Math.Min(16, bodyBytes.Length)]);
            sink.Warn(DiagnosticCategory.Lifting, DiagnosticCodes.DisassemblyFailed,
                $"Wasm decode failed at body offset +0x0: raw bytes [{rawHex}] — malformed local declarations", loc(slot));
            return new(methodIndex, false, 0, 0, 0, 0, 0, "malformed local declarations");
        }
        List<WasmInstruction> insns;
        try
        {
            insns = Disassembler.Disassemble(bodyBytes.ToArray()[codeStart..], (uint)codeStart);
        }
        catch (Exception ex)
        {
            var rawSlice = codeStart < bodyBytes.Length ? bodyBytes[codeStart..Math.Min(bodyBytes.Length, codeStart + 16)] : [];
            var rawHex = Convert.ToHexString(rawSlice);
            sink.Warn(DiagnosticCategory.Lifting, DiagnosticCodes.DisassemblyFailed,
                $"Wasm decode failed at body offset +0x{codeStart:X}: raw bytes [{rawHex}] — {ex.Message}", loc(slot), ex);
            return new(methodIndex, false, 0, 0, 0, 0, 0, $"wasm decode failed: {ex.Message}");
        }

        var notes = new List<string>();
        try
        {
            var body = new CilMethodBody { InitializeLocals = true };
            var ctx = new EmitContext(body.Instructions, stub.Module, stub.Intrinsics) { Log = notes.Add };
            var mem = new MemoryResolver(md, sym.Model, sym.Registration, sym.Names, stubs, stub.Module, _typeIndex, pointerSize: 4, hasTypeObjectField: sym.HasTypeObjectField);
            var shape = MethodShape.Create(md, sym.Registration, stubs, mem, stub.Module, methodIndex, -1);
            shape.EnsureAbiSupported(mem);
            var emit = new WasmMethodEmit(this, ctx, body, method, shape, mem);
            emit.Run(funcType, locals, insns);
            body.Instructions.OptimizeMacros();
            method.CilMethodBody = body;
            body.ComputeMaxStack();
            stub.MarkLifted(methodIndex);
            var result = new LiftResult(methodIndex, true, insns.Count, body.Instructions.Count, emit.Unresolved, 0, emit.Elided, null)
            {
                Notes = notes,
            };
            sink.Verbose(DiagnosticCategory.Lifting, DiagnosticCodes.LiftCompleted,
                $"{result.NativeInstructions} wasm -> {result.CilInstructions} CIL, {result.UnresolvedCalls} unresolved calls, " +
                $"{result.ElidedRuntimeChecks} runtime checks elided.", loc(insns.Count > 0 ? insns[0].Ip : 0));
            return result;
        }
        catch (WasmUnsupportedException ex)
        {
            StubAssemblyBuilder.SetPlaceholderBody(method);
            sink.Warn(DiagnosticCategory.Lifting, DiagnosticCodes.LiftFailed, $"Lifting failed: {ex.Message}", loc(0));
            return new(methodIndex, false, 0, 0, 0, 0, 0, ex.Message);
        }
        catch (Exception ex)
        {
            StubAssemblyBuilder.SetPlaceholderBody(method);
            sink.Warn(DiagnosticCategory.Lifting, DiagnosticCodes.LiftFailed, $"Lifting failed: {ex.Message}", loc(0), ex);
            return new(methodIndex, false, 0, 0, 0, 0, 0, ex.Message);
        }
    }

    /// <summary>All metadata methods whose native pointer is a table slot naming <paramref name="function"/>.</summary>
    internal List<NativeSymbol> SymbolsFor(uint function)
    {
        var map = Volatile.Read(ref _slotsByFunction);
        if (map is null)
        {
            var built = new Dictionary<uint, List<ulong>>();
            foreach (var symbol in sym.Map.Symbols.Values)
            {
                if (wasm.FunctionBody(symbol.Va, out var fi).IsEmpty) continue;
                AddSlot(built, fi, symbol.Va);
                if (TryUnwrapAdjustorThunk(fi, out var inner))
                    AddSlot(built, inner, symbol.Va);
            }
            map = Interlocked.CompareExchange(ref _slotsByFunction, built, null) ?? built;
        }
        var symbols = new List<NativeSymbol>();
        if (!map.TryGetValue(function, out var slots)) return symbols;
        foreach (var slot in slots)
            foreach (var candidate in sym.Map.CandidatesAt(slot))
                if (!symbols.Contains(candidate)) symbols.Add(candidate);
        return symbols;
    }

    private static void AddSlot(Dictionary<uint, List<ulong>> map, uint fi, ulong slot)
    {
        if (!map.TryGetValue(fi, out var list)) map[fi] = list = [];
        if (!list.Contains(slot)) list.Add(slot);
    }

    /// <summary>
    /// Recognizes IL2CPP value-type unboxing/adjustor thunks (<c>local.get 0; i32.const 8|16; i32.add; ...; call inner; end</c>)
    /// so lifting and call symbolization target the real unboxed value-type method body.
    /// </summary>
    private bool TryUnwrapAdjustorThunk(uint functionIndex, out uint targetFunction)
    {
        targetFunction = 0;
        var body = wasm.FunctionBody(functionIndex);
        if (body.Length is 0 or > 48) return false;
        if (!WasmBinaryImage.TryReadLocals(body, out var locals, out var codeStart) || locals.Count != 0) return false;

        List<WasmInstruction> insns;
        try { insns = Disassembler.Disassemble(body[codeStart..].ToArray(), (uint)codeStart); }
        catch { return false; }

        if (insns.Count < 5 || insns[^1].Mnemonic != WasmMnemonic.End) return false;
        var tail = insns[^2].Mnemonic == WasmMnemonic.Return ? insns.Count - 2 : insns.Count - 1;
        if (tail < 4 || insns[tail - 1].Mnemonic != WasmMnemonic.Call || insns[tail - 1].Operands is not { Length: > 0 })
            return false;

        var callTarget = Convert.ToUInt32(insns[tail - 1].Operands[0]);
        if (callTarget == functionIndex) return false;

        var sawAdjust = false;
        for (var i = 0; i < tail - 1; i++)
        {
            var m = insns[i].Mnemonic;
            if (m is WasmMnemonic.Block or WasmMnemonic.Loop or WasmMnemonic.If or WasmMnemonic.Else
                or WasmMnemonic.Try or WasmMnemonic.TryTable or WasmMnemonic.Catch or WasmMnemonic.CatchAll
                or WasmMnemonic.Delegate or WasmMnemonic.Throw or WasmMnemonic.ThrowRef or WasmMnemonic.Rethrow
                or WasmMnemonic.Br or WasmMnemonic.BrIf or WasmMnemonic.BrTable
                or WasmMnemonic.Call or WasmMnemonic.CallIndirect
                or WasmMnemonic.ReturnCall or WasmMnemonic.ReturnCallIndirect)
                return false;

            if (i + 2 < tail - 1
                && m == WasmMnemonic.LocalGet && insns[i].Operands is { Length: > 0 } && Convert.ToUInt32(insns[i].Operands[0]) == 0
                && insns[i + 1].Mnemonic == WasmMnemonic.I32Const && insns[i + 1].Operands is { Length: > 0 }
                && Convert.ToInt64(insns[i + 1].Operands[0]) is 8 or 16
                && insns[i + 2].Mnemonic == WasmMnemonic.I32Add)
            {
                sawAdjust = true;
            }
        }
        if (!sawAdjust) return false;
        targetFunction = callTarget;
        return true;
    }

    internal bool IsRaiseHelper(uint funcIdx, int depth = 0, HashSet<uint>? visited = null)
    {
        if (depth == 0 && _raiseHelperCache.TryGetValue(funcIdx, out var cached))
            return cached;
        visited ??= [];
        if (!visited.Add(funcIdx)) return false;
        bool result;
        try
        {
            result = ComputeIsRaiseHelper(funcIdx, depth, visited);
        }
        finally
        {
            visited.Remove(funcIdx);
        }
        if (depth == 0) _raiseHelperCache.TryAdd(funcIdx, result);
        return result;
    }

    private static bool AllI32Params(WasmFuncType ft)
    {
        for (var p = 0; p < ft.ParameterCount; p++)
            if (ft.Parameters[p] != 0x7F) return false;
        return true;
    }

    private bool ComputeIsRaiseHelper(uint funcIdx, int depth, HashSet<uint> visited)
    {
        if (SymbolsFor(funcIdx).Count > 0) return false;
        if (wasm.TryGetImportName(funcIdx, out _, out var importName))
        {
            if (depth == 0 && (!wasm.TryGetFunctionType(funcIdx, out var ift)
                || ift.ResultCount != 0 || ift.ParameterCount is not (1 or 2) || !AllI32Params(ift)))
                return false;
            return importName.Contains("raise", StringComparison.OrdinalIgnoreCase)
                || importName.Contains("__cxa_throw", StringComparison.OrdinalIgnoreCase);
        }
        if (!wasm.TryGetFunctionType(funcIdx, out var ft) || ft.ResultCount != 0)
            return false;
        if (depth == 0 && (ft.ParameterCount is not (1 or 2) || !AllI32Params(ft)))
            return false;
        if (depth >= 4) return false;
        var body = wasm.FunctionBody(funcIdx);
        if (body.IsEmpty || !WasmBinaryImage.TryReadLocals(body, out _, out var codeStart)) return false;
        List<WasmInstruction> insns;
        try { insns = Disassembler.Disassemble(body[codeStart..].ToArray(), (uint)codeStart); }
        catch { return false; }
        var maxInsns = depth == 0 ? 40 : 256;
        if (insns.Count < 2 || insns.Count > maxInsns) return false;
        if (insns[^1].Mnemonic != WasmMnemonic.End
            || insns[^2].Mnemonic is not (WasmMnemonic.Unreachable or WasmMnemonic.Throw or WasmMnemonic.ThrowRef or WasmMnemonic.Rethrow))
            return false;
        var callsRaise = false;
        for (var i = 0; i < insns.Count; i++)
        {
            var m = insns[i].Mnemonic;
            if (m == WasmMnemonic.Return) return false;
            if (m is WasmMnemonic.Throw or WasmMnemonic.ThrowRef or WasmMnemonic.Rethrow)
                callsRaise = true;
            else if (m == WasmMnemonic.Call && insns[i].Operands is { Length: > 0 } ops)
            {
                var callee = Convert.ToUInt32(ops[0]);
                if (callee != funcIdx && IsRaiseHelper(callee, depth + 1, visited))
                    callsRaise = true;
            }
        }
        return callsRaise;
    }

    internal NativeSymbolizer Symbolizer => sym;
    internal StubAssemblyBuilder Stubs => stubs;
    internal WasmBinaryImage Image => wasm;
    internal Dictionary<string, int> TypeIndex => _typeIndex;
}

/// <summary>A value on the symbolic wasm operand stack.</summary>
internal sealed class WValue(Expr expr, byte wasmType)
{
    /// <summary>The CIL value (never emitted until a consuming statement needs it).</summary>
    public Expr Expr { get; set; } = expr;

    /// <summary>Wasm value type: 0x7F i32, 0x7E i64, 0x7D f32, 0x7C f64.</summary>
    public byte Wasm { get; set; } = wasmType;

    /// <summary>For i32 values that are raw pointers: the struct/primitive they point to.</summary>
    public TypeSignature? Pointee { get; init; }

    /// <summary>Constant byte displacement already folded into an address-like value (object reference, marker).</summary>
    public int Disp { get; init; }

    public WValue WithDisp(int extra) => new(Expr, Wasm) { Pointee = Pointee, Disp = Disp + extra };
}

/// <summary>A frame slot the program materializes in wasm linear memory (<c>local.get SP; i32.const off; i32.add</c>).</summary>
internal sealed class FrameSlotState(int offset)
{
    public int Offset { get; } = offset;
    public CilLocalVariable? Local { get; set; }
    public TypeSignature? StructType { get; set; }
    public int Size { get; set; }
    public bool ScalarUsed { get; set; }
    public int? ConstBits { get; set; }
}

/// <summary>An open wasm structured-control frame.</summary>
internal sealed class BlockFrame(WasmMnemonic kind, int baseHeight, WasmFuncType sig)
{
    public WasmMnemonic Kind { get; } = kind;
    public int Base { get; } = baseHeight;
    public WasmFuncType Sig { get; } = sig;
    public int StartPc { get; set; }
    public int EndPc { get; set; }
    public CilInstructionLabel? EndLabel { get; set; }
    public CilInstructionLabel? ElseLabel { get; set; }
    public CilInstructionLabel? LoopLabel { get; set; }
    public CilLocalVariable[]? ResultLocals { get; set; }
    public CilLocalVariable[]? ParamLocals { get; set; }
    public bool Branched { get; set; }
    public bool HadElse { get; set; }
    public bool EntryReachable { get; set; }
    public bool ThenFellThrough { get; set; }
    public Dictionary<int, Expr>? SavedSubst { get; set; }
    public Dictionary<int, TypeSignature?>? SavedPointee { get; set; }
    public Dictionary<int, int>? SavedDisp { get; set; }
    public Dictionary<int, CilLocalVariable>? SavedLocals { get; set; }
    public Dictionary<int, Expr>? SavedParamValue { get; set; }
    public Dictionary<int, Expr>? ThenEndSubst { get; set; }
    public Dictionary<int, TypeSignature?>? ThenEndPointee { get; set; }
    public Dictionary<int, int>? ThenEndDisp { get; set; }
    public Dictionary<int, CilLocalVariable>? ThenEndLocals { get; set; }
    public Dictionary<int, Expr>? ThenEndParamValue { get; set; }
    public int ResultCount => Sig.ResultCount;
    public int ParamCount => Sig.ParameterCount;
}
