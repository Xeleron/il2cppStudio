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
    private readonly ConcurrentDictionary<uint, bool> _classInitCache = new();
    private readonly ConcurrentDictionary<uint, bool> _isInstCache = new();
    private readonly ConcurrentDictionary<uint, bool> _modfCache = new();
    private readonly ConcurrentDictionary<uint, bool> _ifaceLookupCache = new();
    private readonly ConcurrentDictionary<uint, (string Ns, string Name)?> _exFactoryCache = new();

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
            var wrapperTargets = new List<(uint Inner, ulong Slot)>();
            foreach (var symbol in sym.Map.Symbols.Values)
            {
                if (wasm.FunctionBody(symbol.Va, out var fi).IsEmpty) continue;
                AddSlot(built, fi, symbol.Va);
                if (TryUnwrapAdjustorThunk(fi, out var inner))
                    AddSlot(built, inner, symbol.Va);
                else if (TryUnwrapForwardingWrapper(fi, out var fwdTarget, checkRuntimeHelpers: false))
                    wrapperTargets.Add((fwdTarget, symbol.Va));
            }
            // Only associate DAE/forwarding wrapper targets when the target has no direct table-slot symbol
            // and is not a proven runtime/CRT helper. Snapshot direct keys first so multiple wrappers sharing
            // the same non-table inner body are all kept as ICF candidates.
            var directFunctions = new HashSet<uint>(built.Keys);
            foreach (var (inner, slot) in wrapperTargets)
            {
                if (directFunctions.Contains(inner)) continue;
                if (IsModfHelper(inner) || ComputeIsClassInitHelper(inner, checkSymbols: false)
                    || ComputeIsIsInstHelper(inner, checkSymbols: false) || ComputeIsRaiseHelper(inner, 0, null, checkSymbols: false)
                    || ComputeIsInterfaceLookupHelper(inner, checkSymbols: false))
                    continue;
                AddSlot(built, inner, slot);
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

    /// <summary>
    /// Recognizes thin LLVM DAE / forwarding wrappers (<c>local.get...; [i32.const...]; call inner; [return;] end</c>)
    /// that drop unused trailing parameters such as <c>const MethodInfo*</c>.
    /// </summary>
    internal bool TryUnwrapForwardingWrapper(uint functionIndex, out uint targetFunction, bool checkRuntimeHelpers = true)
    {
        targetFunction = 0;
        if (!wasm.TryGetFunctionType(functionIndex, out var callerFt)) return false;
        var body = wasm.FunctionBody(functionIndex);
        if (body.Length is 0 or > 64) return false;
        if (!WasmBinaryImage.TryReadLocals(body, out var locals, out var codeStart) || locals.Count != 0) return false;

        List<WasmInstruction> insns;
        try { insns = Disassembler.Disassemble(body[codeStart..].ToArray(), (uint)codeStart); }
        catch { return false; }

        if (insns.Count is < 2 or > 24 || insns[^1].Mnemonic != WasmMnemonic.End) return false;
        var tail = insns[^2].Mnemonic == WasmMnemonic.Return ? insns.Count - 2 : insns.Count - 1;
        if (tail < 1 || insns[tail - 1].Mnemonic != WasmMnemonic.Call || insns[tail - 1].Operands is not { Length: > 0 })
            return false;

        var callTarget = Convert.ToUInt32(insns[tail - 1].Operands[0]);
        if (callTarget == functionIndex || !wasm.TryGetFunctionType(callTarget, out var targetFt)) return false;
        if (wasm.FunctionBody(callTarget).IsEmpty) return false;
        if (targetFt.ParameterCount > callerFt.ParameterCount || targetFt.ResultCount != callerFt.ResultCount) return false;
        if (checkRuntimeHelpers && (IsModfHelper(callTarget) || IsClassInitHelper(callTarget) || IsIsInstHelper(callTarget) || IsRaiseHelper(callTarget) || IsInterfaceLookupHelper(callTarget)))
            return false;

        for (var i = 0; i < tail - 1; i++)
        {
            var m = insns[i].Mnemonic;
            if (m is not (WasmMnemonic.LocalGet or WasmMnemonic.I32Const or WasmMnemonic.I64Const
                or WasmMnemonic.F32Const or WasmMnemonic.F64Const or WasmMnemonic.Nop))
                return false;
        }
        targetFunction = callTarget;
        return true;
    }

    internal bool IsClassInitHelper(uint funcIdx) => _classInitCache.GetOrAdd(funcIdx, static (fi, self) => self.ComputeIsClassInitHelper(fi, true), this);

    private bool ComputeIsClassInitHelper(uint funcIdx, bool checkSymbols)
    {
        if (checkSymbols && SymbolsFor(funcIdx).Count > 0) return false;
        if (!wasm.TryGetFunctionType(funcIdx, out var ft)
            || ft.ParameterCount != 1 || ft.Parameters[0] != 0x7F || ft.ResultCount != 0)
            return false;
        var body = wasm.FunctionBody(funcIdx);
        if (body.IsEmpty || !WasmBinaryImage.TryReadLocals(body, out _, out var codeStart)) return false;
        List<WasmInstruction> insns;
        try { insns = Disassembler.Disassemble(body[codeStart..].ToArray(), (uint)codeStart); }
        catch { return false; }

        var scanLimit = Math.Min(insns.Count - 2, 25);
        for (var i = 0; i < scanLimit; i++)
        {
            if (insns[i].Mnemonic == WasmMnemonic.LocalGet
                && insns[i].Operands is { Length: > 0 } lg && Convert.ToUInt32(lg[0]) == 0
                && insns[i + 1].Mnemonic == WasmMnemonic.I32Load
                && insns[i + 1].Operands is { Length: >= 2 } ld
                && Convert.ToUInt32(ld[1]) is >= 0x50u and <= 0x90u
                && insns[i + 2].Mnemonic == WasmMnemonic.BrIf)
            {
                return true;
            }
        }
        return false;
    }

    internal bool IsIsInstHelper(uint funcIdx) => _isInstCache.GetOrAdd(funcIdx, static (fi, self) => self.ComputeIsIsInstHelper(fi, true), this);

    private bool ComputeIsIsInstHelper(uint funcIdx, bool checkSymbols)
    {
        if (checkSymbols && SymbolsFor(funcIdx).Count > 0) return false;
        if (!wasm.TryGetFunctionType(funcIdx, out var ft)
            || ft.ParameterCount != 2 || ft.Parameters[0] != 0x7F || ft.Parameters[1] != 0x7F
            || ft.ResultCount != 1 || ft.Results[0] != 0x7F)
            return false;
        var body = wasm.FunctionBody(funcIdx);
        if (body.IsEmpty || !WasmBinaryImage.TryReadLocals(body, out _, out var codeStart)) return false;
        List<WasmInstruction> insns;
        try { insns = Disassembler.Disassemble(body[codeStart..].ToArray(), (uint)codeStart); }
        catch { return false; }

        if (insns.Count is < 10 or > 32 || insns[^1].Mnemonic != WasmMnemonic.End) return false;
        // Null guard: local.get 0; i32.eqz; if; i32.const 0; return; end
        if (insns[0].Mnemonic != WasmMnemonic.LocalGet || Convert.ToUInt32(insns[0].Operands[0]) != 0
            || insns[1].Mnemonic != WasmMnemonic.I32Eqz
            || insns[2].Mnemonic != WasmMnemonic.If
            || insns[3].Mnemonic != WasmMnemonic.I32Const || Convert.ToInt64(insns[3].Operands[0]) != 0
            || insns[4].Mnemonic != WasmMnemonic.Return
            || insns[5].Mnemonic != WasmMnemonic.End)
            return false;

        var sawKlassLoad = false;
        var sawCall = false;
        var sawSelect = false;
        for (var i = 6; i < insns.Count - 1; i++)
        {
            var m = insns[i].Mnemonic;
            if (m == WasmMnemonic.I32Load && insns[i].Operands is { Length: >= 2 } ld && Convert.ToUInt32(ld[1]) == 0
                && i > 6 && insns[i - 1].Mnemonic == WasmMnemonic.LocalGet && Convert.ToUInt32(insns[i - 1].Operands[0]) == 0)
                sawKlassLoad = true;
            else if (m == WasmMnemonic.Call)
                sawCall = true;
            else if (m is WasmMnemonic.Select or WasmMnemonic.SelectT)
                sawSelect = true;
        }
        return sawKlassLoad && sawCall && sawSelect;
    }

    internal bool TryGetExceptionFactory(uint funcIdx, out string ns, out string typeName)
    {
        var hit = _exFactoryCache.GetOrAdd(funcIdx, ComputeExceptionFactory);
        if (hit is { } pair)
        {
            ns = pair.Ns;
            typeName = pair.Name;
            return true;
        }
        ns = "";
        typeName = "";
        return false;
    }

    private (string Ns, string Name)? ComputeExceptionFactory(uint funcIdx)
    {
        if (SymbolsFor(funcIdx).Count > 0) return null;
        if (!wasm.TryGetFunctionType(funcIdx, out var ft) || ft.ParameterCount > 2 || ft.ResultCount > 1)
            return null;
        var body = wasm.FunctionBody(funcIdx);
        if (body.IsEmpty || !WasmBinaryImage.TryReadLocals(body, out _, out var codeStart)) return null;
        List<WasmInstruction> insns;
        try { insns = Disassembler.Disassemble(body[codeStart..].ToArray(), (uint)codeStart); }
        catch { return null; }
        if (insns.Count is < 4 or > 40) return null;

        var reader = sym.Registration.Reader;
        string? foundNs = null;
        var nsIndex = -1;
        for (var i = 0; i < insns.Count; i++)
        {
            if (insns[i].Mnemonic != WasmMnemonic.I32Const || insns[i].Operands is not { Length: > 0 })
                continue;
            var raw = Convert.ToInt64(insns[i].Operands[0]);
            if (raw <= 0 || raw > uint.MaxValue) continue;
            var va = (ulong)(uint)raw;
            if (!reader.IsMapped(va)) continue;
            var s = reader.ReadCString(va, 80);
            if (string.IsNullOrEmpty(s)) continue;
            if (s == "System" || (s.StartsWith("System.", StringComparison.Ordinal) && IsAsciiTypePath(s)))
            {
                foundNs = s;
                nsIndex = i;
                continue;
            }
            if (foundNs is not null && i - nsIndex <= 4 && s.EndsWith("Exception", StringComparison.Ordinal)
                && s.Length > "Exception".Length && IsAsciiIdent(s))
            {
                return (foundNs, s);
            }
        }
        return null;

        static bool IsAsciiIdent(string s)
        {
            foreach (var ch in s)
                if (!char.IsAsciiLetterOrDigit(ch) && ch != '_') return false;
            return true;
        }
        static bool IsAsciiTypePath(string s)
        {
            foreach (var ch in s)
                if (!char.IsAsciiLetterOrDigit(ch) && ch is not ('_' or '.')) return false;
            return true;
        }
    }

    internal bool IsModfHelper(uint funcIdx) => _modfCache.GetOrAdd(funcIdx, ComputeIsModfHelper);

    internal bool IsInterfaceLookupHelper(uint funcIdx) =>
        _ifaceLookupCache.GetOrAdd(funcIdx, static (fi, self) => self.ComputeIsInterfaceLookupHelper(fi, true), this);

    private bool ComputeIsInterfaceLookupHelper(uint funcIdx, bool checkSymbols)
    {
        if (checkSymbols && SymbolsFor(funcIdx).Count > 0) return false;
        if (!wasm.TryGetFunctionType(funcIdx, out var ft)
            || ft.ParameterCount != 3 || ft.Parameters[0] != 0x7F || ft.Parameters[1] != 0x7F || ft.Parameters[2] != 0x7F
            || ft.ResultCount != 1 || ft.Results[0] != 0x7F)
            return false;
        var body = wasm.FunctionBody(funcIdx);
        if (body.IsEmpty || body.Length > 80 || !WasmBinaryImage.TryReadLocals(body, out _, out var codeStart))
            return false;
        List<WasmInstruction> insns;
        try { insns = Disassembler.Disassemble(body[codeStart..].ToArray(), (uint)codeStart); }
        catch { return false; }
        if (insns.Count is < 10 or > 40) return false;
        // Look for: local.get 0; i32.load [offset=0]; ... call lookup; ... (if/return or br_if) ... unreachable
        bool sawKlassLoad = false, sawCall = false, sawUnreachable = false, sawCondReturn = false;
        for (var i = 0; i < insns.Count; i++)
        {
            var m = insns[i].Mnemonic;
            if (i + 1 < insns.Count
                && m == WasmMnemonic.LocalGet && insns[i].Operands is { Length: > 0 } lg && Convert.ToUInt32(lg[0]) == 0
                && insns[i + 1].Mnemonic == WasmMnemonic.I32Load
                && (insns[i + 1].Operands is not { Length: >= 2 } ld || Convert.ToUInt32(ld[1]) == 0))
            {
                sawKlassLoad = true;
            }
            else if (m == WasmMnemonic.Call && insns[i].Operands is { Length: > 0 })
            {
                var callee = Convert.ToUInt32(insns[i].Operands[0]);
                if (wasm.TryGetFunctionType(callee, out var cft)
                    && cft.ParameterCount == 3 && cft.Parameters[0] == 0x7F && cft.Parameters[1] == 0x7F && cft.Parameters[2] == 0x7F)
                {
                    sawCall = true;
                }
            }
            else if (m is WasmMnemonic.Return or WasmMnemonic.BrIf)
            {
                sawCondReturn = true;
            }
            else if (m == WasmMnemonic.Unreachable)
            {
                sawUnreachable = true;
            }
        }
        return sawKlassLoad && sawCall && sawCondReturn && sawUnreachable;
    }

    private bool ComputeIsModfHelper(uint funcIdx)
    {
        if (!wasm.TryGetFunctionType(funcIdx, out var ft)
            || ft.ParameterCount != 2 || ft.Parameters[0] != 0x7C || ft.Parameters[1] != 0x7F
            || ft.ResultCount != 1 || ft.Results[0] != 0x7C)
            return false;
        var body = wasm.FunctionBody(funcIdx);
        if (body.IsEmpty || !WasmBinaryImage.TryReadLocals(body, out _, out var codeStart)) return false;
        List<WasmInstruction> insns;
        try { insns = Disassembler.Disassemble(body[codeStart..].ToArray(), (uint)codeStart); }
        catch { return false; }

        if (insns.Count < 16) return false;
        if (insns[0].Mnemonic != WasmMnemonic.LocalGet || Convert.ToUInt32(insns[0].Operands[0]) != 0
            || insns[1].Mnemonic != WasmMnemonic.I64Reinterpret_F64)
            return false;

        bool saw1023 = false, saw1075 = false, sawMantissa = false, sawSignMask = false, sawF64Store = false;
        foreach (var ins in insns)
        {
            switch (ins.Mnemonic)
            {
                case WasmMnemonic.I32Const when ins.Operands is { Length: > 0 }:
                    var v32 = Convert.ToInt64(ins.Operands[0]);
                    if (v32 == 1023) saw1023 = true;
                    else if (v32 == 1075) saw1075 = true;
                    break;
                case WasmMnemonic.I64Const when ins.Operands is { Length: > 0 }:
                    var v64 = Convert.ToInt64(ins.Operands[0]);
                    if (v64 == 0x000F_FFFF_FFFF_FFFFL) sawMantissa = true;
                    else if (v64 == long.MinValue) sawSignMask = true;
                    break;
                case WasmMnemonic.F64Store:
                    sawF64Store = true;
                    break;
            }
        }
        return saw1023 && saw1075 && sawMantissa && sawSignMask && sawF64Store;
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
            result = ComputeIsRaiseHelper(funcIdx, depth, visited, checkSymbols: true);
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

    private bool ComputeIsRaiseHelper(uint funcIdx, int depth, HashSet<uint>? visited, bool checkSymbols)
    {
        visited ??= [];
        if (checkSymbols && SymbolsFor(funcIdx).Count > 0) return false;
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
        if (depth == 0 && (ft.ParameterCount is not (0 or 1 or 2) || !AllI32Params(ft)))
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
                if (callee != funcIdx && (checkSymbols ? IsRaiseHelper(callee, depth + 1, visited) : (visited.Add(callee) && ComputeIsRaiseHelper(callee, depth + 1, visited, false))))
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
    public int? FrameAddrTarget { get; set; }
    public int? BoxedTypeInfo { get; set; }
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
    public bool HasBranchState { get; set; }
    public Dictionary<int, Expr>? BranchSubst { get; set; }
    public Dictionary<int, TypeSignature?>? BranchPointee { get; set; }
    public Dictionary<int, int>? BranchDisp { get; set; }
    public Dictionary<int, Expr>? BranchParamValue { get; set; }
    public int ResultCount => Sig.ResultCount;
    public int ParamCount => Sig.ParameterCount;
}
