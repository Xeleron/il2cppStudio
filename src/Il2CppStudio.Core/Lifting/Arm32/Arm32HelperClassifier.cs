using System.Buffers.Binary;
using System.Globalization;
using Il2CppStudio.Core.Disassembly;

namespace Il2CppStudio.Core.Lifting.Arm32;

internal enum Arm32HelperKind
{
    None,
    V16MethodInfo,
    V16TypeInfo,
    V16StringLiteral,
    V16Il2CppType,
    V16FieldInfo,
    NullCheck,
    ClassInit,
    WriteBarrier,
    ObjectNew,
    ArrayNew,
    ArrayNew2,
    Array2DAddress,
    InitObj,
    IdentityPassThrough,
    Box,
    Unbox,
    UnboxNullable,
    IsInst,
    IsAssignableFrom,
    Castclass,
    ArrayElementStoreCheck,
    IndexOutOfRange,
    RaiseException,
    CxaBeginCatch,
    CxaEndCatch,
    CxaAllocException,
    VirtInvoke,
    IfaceInvoke,
    Memset,
    Memcpy,
    DivI32,
    ModI32,
    DivU32,
    ModU32,
    DivI64,
    ModI64,
    DivU64,
    ModU64,
    CrtMath,
    ConstFloat,
}

/// <summary>
/// Clean-room ARMv7 helper/PLT/thunk classifier combining dynamic/PLT symbol names with bounded
/// structural decoding of IL2CPP codegen wrappers and inline helpers.
/// </summary>
internal sealed class Arm32HelperClassifier
{
    private readonly Binary.VirtualReader _reader;
    private readonly Arm32Disassembler _disasm;
    private readonly Dictionary<ulong, string> _exports = [];
    private readonly Dictionary<ulong, (Arm32HelperKind Kind, string? Symbol)> _cache = [];
    private readonly Dictionary<ulong, uint> _constFloatBits = [];

    public Arm32HelperClassifier(Binary.VirtualReader reader, Arm32Disassembler disasm)
    {
        _reader = reader;
        _disasm = disasm;
        foreach (var (name, rva) in reader.Image.GetSymbols())
            _exports.TryAdd((reader.ImageBase + rva) & ~1UL, name);
    }

    public bool TryGetConstFloatBits(ulong targetVa, out uint bits) =>
        _constFloatBits.TryGetValue(targetVa & ~1UL, out bits);

    public Arm32HelperKind Classify(ulong targetVa) => ClassifyWithSymbol(targetVa, out _);

    public Arm32HelperKind ClassifyWithSymbol(ulong targetVa, out string? symbolName)
    {
        var cleanVa = targetVa & ~1UL;
        if (_cache.TryGetValue(cleanVa, out var cached))
        {
            symbolName = cached.Symbol;
            return cached.Kind;
        }
        var res = ClassifyCore(cleanVa);
        _cache[cleanVa] = res;
        symbolName = res.Symbol;
        return res.Kind;
    }

    public string? TryGetSymbolName(ulong targetVa) => ResolveSymbolName(targetVa & ~1UL);

    private (Arm32HelperKind Kind, string? Symbol) ClassifyCore(ulong va, int depth = 0, HashSet<ulong>? visited = null)
    {
        visited ??= [];
        var directSym = ResolveSymbolName(va);
        if (ClassifyName(directSym) is not Arm32HelperKind.None and var direct)
            return (direct, directSym);
        if (!visited.Add(va))
            return (Arm32HelperKind.None, directSym);

        // Unwrap unconditional `b #target` and 2-instruction `mov r1, #0; b #target` thunks without incrementing depth.
        for (var hop = 0; hop < 4; hop++)
        {
            var thunkMem = _reader.Slice(va, 16);
            if (thunkMem.IsEmpty) break;
            var thunkInsns = _disasm.DisassembleInstructions(thunkMem, va, out _, out _);
            if (thunkInsns.Count == 0) break;
            ulong nextVa = 0;
            if (thunkInsns[0].Mnemonic == "b" && TryParseHexOrDec(thunkInsns[0].Operands, out var bt0))
                nextVa = bt0 & ~1UL;
            else if (thunkInsns.Count >= 2 && thunkInsns[0].Mnemonic == "mov"
                && thunkInsns[0].Operands.Contains("#0", StringComparison.Ordinal)
                && thunkInsns[1].Mnemonic == "b" && TryParseHexOrDec(thunkInsns[1].Operands, out var bt1))
                nextVa = bt1 & ~1UL;
            if (nextVa == 0 || nextVa == va) break;
            var hopSym = ResolveSymbolName(nextVa);
            if (ClassifyName(hopSym) is not Arm32HelperKind.None and var hopKind)
                return (hopKind, hopSym);
            if (!visited.Add(nextVa)) break;
            va = nextVa;
            directSym ??= hopSym;
        }

        var mem = _reader.Slice(va, 192);
        if (mem.IsEmpty) return (Arm32HelperKind.None, directSym);
        var insns = _disasm.DisassembleInstructions(mem, va, out _, out _);
        if (insns.Count == 0) return (Arm32HelperKind.None, directSym);

        var maxIntraTargetVa = 0UL;
        for (var i = 0; i < insns.Count && i < 48; i++)
        {
            var ins = insns[i];
            if (i > 0 && ins.Mnemonic == "push" && ins.Operands.Contains("lr", StringComparison.OrdinalIgnoreCase))
                break;
            if (ins.Mnemonic.StartsWith('b') && !ins.Mnemonic.StartsWith("bl", StringComparison.Ordinal)
                && ins.Mnemonic is not ("bx" or "bkpt"))
            {
                var targetText = ins.Operands.Contains(',') ? ins.Operands.Split(',')[^1] : ins.Operands;
                if (TryParseHexOrDec(targetText, out var bt) && bt > va && bt < va + (ulong)mem.Length)
                    maxIntraTargetVa = Math.Max(maxIntraTargetVa, bt);
            }
        }

        var callees = new List<(ulong Target, string? Name, Arm32HelperKind Kind)>();
        var hasIndirectCall = false;
        var hasThrowTrap = false;
        var hasReturn = false;
        var reachedEnd = false;
        var scannedInsns = 0;
        var hasElemSizeRead = false;
        var hasArrayDataAdd = false;
        var hasArrayBoundsRead = false;
        var hasMul = false;
        var hasFieldMul20 = false;
        var hasFieldsPtrRead = false;
        var hasValuetypeBitCheck = false;
        var hasKlassCompare = false;
        var hasHierarchyDepthRead = false;
        var hasHierarchyPtrRead = false;
        var hasUbfxCardBit = false;
        var hasLsrCardWord = false;
        var hasLdrex = false;
        var hasStrex = false;
        var hasDmb = false;
        var hasStoreKlassToR0 = false;
        var hasMovw = false;
        var hasMovt = false;
        uint movwImm = 0;
        uint movtImm = 0;
        string? movReg = null;

        for (var i = 0; i < insns.Count && i < 48; i++)
        {
            var ins = insns[i];
            if (i > 0 && ins.Mnemonic == "push" && ins.Operands.Contains("lr", StringComparison.OrdinalIgnoreCase))
            {
                reachedEnd = true;
                break;
            }
            scannedInsns++;
            var mn = ins.Mnemonic;
            if (mn is "blx" && !ins.Operands.StartsWith('#'))
                hasIndirectCall = true;
            else if (mn is "bl" or "blx" or "b" && TryParseHexOrDec(ins.Operands, out var callee))
            {
                var cva = callee & ~1UL;
                if (cva != va && (mn is "bl" or "blx" || cva < va || cva >= va + (ulong)mem.Length))
                {
                    var cname = ResolveSymbolName(cva);
                    var ckind = ClassifyName(cname);
                    if (ckind == Arm32HelperKind.None && depth < 4 && !visited.Contains(cva))
                    {
                        var sub = ClassifyCore(cva, depth + 1, visited);
                        ckind = sub.Kind;
                        cname ??= sub.Symbol;
                    }
                    callees.Add((cva, cname, ckind));
                }
            }
            if (mn is "udf" or "bkpt") { hasThrowTrap = true; reachedEnd = true; }
            if (IsReturn(ins))
            {
                hasReturn = true;
                if (ins.Address >= maxIntraTargetVa)
                {
                    reachedEnd = true;
                    break;
                }
            }

            if (mn == "movw" && ins.Operands.Contains('#') && TryParseHexOrDec(ins.Operands.Split(',')[^1], out var mw))
            {
                hasMovw = true;
                movwImm = (uint)(mw & 0xFFFF);
                movReg = ins.Operands.Split(',')[0].Trim();
            }
            if (mn == "movt" && movReg is not null && ins.Operands.StartsWith(movReg + ",", StringComparison.OrdinalIgnoreCase) && TryParseHexOrDec(ins.Operands.Split(',')[^1], out var mt))
            {
                hasMovt = true;
                movtImm = (uint)(mt & 0xFFFF);
            }
            if (mn == "ldr" && ins.Operands.Contains("#0x80", StringComparison.OrdinalIgnoreCase)) hasElemSizeRead = true;
            if (mn == "add" && ins.Operands.Contains("#0x10", StringComparison.OrdinalIgnoreCase)) hasArrayDataAdd = true;
            if (mn == "ldr" && ins.Operands.Contains("#8]", StringComparison.OrdinalIgnoreCase)) hasArrayBoundsRead = true;
            if (mn == "ldr" && ins.Operands.Contains("#0x30", StringComparison.OrdinalIgnoreCase)) hasFieldsPtrRead = true;
            if (mn == "movw" && ins.Operands.Contains("#0x14", StringComparison.OrdinalIgnoreCase)) hasFieldMul20 = true;
            if (mn == "mul") hasMul = true;
            if (mn == "ldrh" && ins.Operands.Contains("#0xac", StringComparison.OrdinalIgnoreCase)) hasValuetypeBitCheck = true;
            if (mn == "ldrb" && ins.Operands.Contains("#0xa8", StringComparison.OrdinalIgnoreCase)) hasHierarchyDepthRead = true;
            if (mn == "ldr" && ins.Operands.Contains("#0x58", StringComparison.OrdinalIgnoreCase)) hasHierarchyPtrRead = true;
            if (mn == "ubfx" && (ins.Operands.Contains("#12", StringComparison.OrdinalIgnoreCase) || ins.Operands.Contains("#0xc", StringComparison.OrdinalIgnoreCase)) && ins.Operands.Contains("#5", StringComparison.OrdinalIgnoreCase)) hasUbfxCardBit = true;
            if (mn == "lsr" && (ins.Operands.Contains("#17", StringComparison.OrdinalIgnoreCase) || ins.Operands.Contains("#0x11", StringComparison.OrdinalIgnoreCase))) hasLsrCardWord = true;
            if (mn == "ldrex") hasLdrex = true;
            if (mn == "strex") hasStrex = true;
            if (mn == "dmb") hasDmb = true;
            if (mn == "str" && ins.Operands.TrimEnd().EndsWith("[r0]", StringComparison.OrdinalIgnoreCase)) hasStoreKlassToR0 = true;
            if (mn == "cmp" && i >= 2 && insns[i - 1].Mnemonic is "ldr" or "mov") hasKlassCompare = true;
        }

        // Single-callee direct thunk (or indirect branch tail thunk)
        if (callees.Count == 1 && !hasIndirectCall)
        {
            var c = callees[0];
            if (c.Kind == Arm32HelperKind.V16TypeInfo && hasFieldsPtrRead && hasFieldMul20 && hasMul)
                return (Arm32HelperKind.V16FieldInfo, c.Name);
            if (c.Kind != Arm32HelperKind.None)
                return (c.Kind, c.Name);
            // 1-level nested wrapper (e.g. throw helper wrapping Exception::Raise wrapper)
            var innerMem = _reader.Slice(c.Target, 80);
            if (!innerMem.IsEmpty)
            {
                var innerInsns = _disasm.DisassembleInstructions(innerMem, c.Target, out _, out _);
                for (var k = 0; k < innerInsns.Count && k < 20; k++)
                {
                    if (innerInsns[k].Mnemonic is "bl" or "blx" && TryParseHexOrDec(innerInsns[k].Operands, out var ic))
                    {
                        var ik = ClassifyName(ResolveSymbolName(ic & ~1UL));
                        if (ik != Arm32HelperKind.None) return (ik, ResolveSymbolName(ic & ~1UL));
                    }
                    if (IsReturn(innerInsns[k])) break;
                }
            }
        }

        // Multi-callee IL2CPP runtime wrapper signatures
        if (callees.Any(c => c.Kind == Arm32HelperKind.VirtInvoke) && hasIndirectCall)
            return (Arm32HelperKind.VirtInvoke, "GetVirtualInvokeData_Invoker");
        if (callees.Any(c => c.Kind == Arm32HelperKind.IfaceInvoke) && hasIndirectCall)
            return (Arm32HelperKind.IfaceInvoke, "GetInterfaceInvokeData_Invoker");
        if (callees.Any(c => c.Kind == Arm32HelperKind.ArrayNew))
            return (Arm32HelperKind.ArrayNew, "SZArrayNew");
        if (callees.Any(c => c.Kind == Arm32HelperKind.ArrayNew2))
            return (Arm32HelperKind.ArrayNew2, "Array::New2");
        if (callees.Any(c => c.Kind == Arm32HelperKind.NullCheck) && hasReturn)
            return (Arm32HelperKind.NullCheck, "NullCheck");
        if (callees.Any(c => c.Kind == Arm32HelperKind.Castclass))
            return (Arm32HelperKind.Castclass, "Castclass");
        if (callees.Any(c => c.Kind == Arm32HelperKind.IsAssignableFrom)
            && callees.Any(c => c.Kind is Arm32HelperKind.RaiseException or Arm32HelperKind.None))
        {
            if (callees.Any(c => c.Name?.Contains("ArrayTypeMismatch", StringComparison.Ordinal) == true))
                return (Arm32HelperKind.ArrayElementStoreCheck, "ArrayElementStoreCheck");
            // Check 1-hop exception factory inside callees
            foreach (var c in callees)
            {
                if (c.Kind != Arm32HelperKind.None) continue;
                var subMem = _reader.Slice(c.Target, 48);
                if (subMem.IsEmpty) continue;
                var subInsns = _disasm.DisassembleInstructions(subMem, c.Target, out _, out _);
                foreach (var si in subInsns)
                {
                    if (si.Mnemonic is "bl" or "blx" && TryParseHexOrDec(si.Operands, out var sc))
                    {
                        var sn = ResolveSymbolName(sc & ~1UL);
                        if (sn?.Contains("ArrayTypeMismatch", StringComparison.Ordinal) == true)
                            return (Arm32HelperKind.ArrayElementStoreCheck, "ArrayElementStoreCheck");
                        if (sn?.Contains("InvalidCast", StringComparison.Ordinal) == true)
                            return (Arm32HelperKind.Castclass, "Castclass");
                    }
                }
            }
        }
        if (callees.Any(c => c.Kind == Arm32HelperKind.IsAssignableFrom) && hasReturn
            && !callees.Any(c => c.Kind == Arm32HelperKind.RaiseException)
            && !callees.Any(c => c.Name?.Contains("ArrayTypeMismatch", StringComparison.Ordinal) == true))
            return (Arm32HelperKind.IsInst, "IsInst");
        if (hasElemSizeRead && hasStoreKlassToR0 && hasDmb && !hasIndirectCall && callees.Count >= 1)
            return (Arm32HelperKind.ObjectNew, "Object::New");
        if (hasValuetypeBitCheck && callees.Any(c => c.Kind == Arm32HelperKind.Memset))
            return (Arm32HelperKind.InitObj, "il2cpp_codegen_initobj");
        if ((reachedEnd || insns.Count <= 28) && scannedInsns <= 28 && !callees.Any(c => c.Kind == Arm32HelperKind.NullCheck)
            && callees.Count >= 1 && !hasReturn && (callees[^1].Kind == Arm32HelperKind.RaiseException || hasThrowTrap))
            return (Arm32HelperKind.RaiseException, callees[^1].Name);
        if ((reachedEnd || insns.Count <= 28) && scannedInsns <= 28 && !callees.Any(c => c.Kind == Arm32HelperKind.NullCheck)
            && callees.Any(c => c.Kind == Arm32HelperKind.RaiseException) && !hasReturn)
            return (Arm32HelperKind.RaiseException, "Exception::Raise");

        if (callees.Count == 1 && !hasIndirectCall)
            return (Arm32HelperKind.None, callees[0].Name ?? directSym);

        // Leaf runtime helpers (no calls)
        if (callees.Count == 0 && !hasIndirectCall)
        {
            if (hasReturn && hasUbfxCardBit && hasLsrCardWord && hasLdrex && hasStrex)
                return (Arm32HelperKind.WriteBarrier, "GC_write_barrier");
            if (scannedInsns <= 10 && hasReturn && hasMovw && hasMovt && string.Equals(movReg, "r0", StringComparison.OrdinalIgnoreCase)
                && insns.Take(scannedInsns).Any(i => i.Mnemonic is "vldr" or "vstr"))
            {
                _constFloatBits[va] = (movtImm << 16) | movwImm;
                return (Arm32HelperKind.ConstFloat, "ConstFloat");
            }
            if (hasHierarchyDepthRead && hasHierarchyPtrRead && hasKlassCompare)
                return (Arm32HelperKind.IsAssignableFrom, "Class::IsAssignableFrom");
            if (hasElemSizeRead && hasArrayDataAdd && hasArrayBoundsRead && hasMul)
                return (Arm32HelperKind.Array2DAddress, "Array2D::Address");
            if (IsIdentityLeaf(insns))
                return (Arm32HelperKind.IdentityPassThrough, "IdentityPassThrough");
            if (IsExactIsInstLeaf(insns, hasKlassCompare))
                return (Arm32HelperKind.IsInst, "IsInst_Exact");
        }

        return (Arm32HelperKind.None, directSym);
    }

    private static bool IsIdentityLeaf(IReadOnlyList<Arm32Insn> insns)
    {
        if (insns.Count is < 2 or > 10) return false;
        var hasCall = false;
        var onlyMovesAndFrameMem = true;
        foreach (var ins in insns)
        {
            if (ins.Mnemonic is "bl" or "blx" or "b" || ins.Mnemonic.StartsWith("cmp", StringComparison.Ordinal))
            {
                hasCall = true;
                break;
            }
            if (ins.Mnemonic is "bx" or "pop") continue;
            if (ins.Mnemonic is not ("sub" or "add" or "mov" or "str" or "ldr" or "push"))
            {
                onlyMovesAndFrameMem = false;
                break;
            }
            if (ins.Mnemonic is "str" or "ldr" && !ins.Operands.Contains("[sp", StringComparison.OrdinalIgnoreCase) && !ins.Operands.Contains("[fp", StringComparison.OrdinalIgnoreCase))
            {
                onlyMovesAndFrameMem = false;
                break;
            }
        }
        return !hasCall && onlyMovesAndFrameMem;
    }

    private static bool IsExactIsInstLeaf(IReadOnlyList<Arm32Insn> insns, bool hasKlassCompare)
    {
        if (!hasKlassCompare || insns.Count is < 6 or > 28) return false;
        // Look for: cmp r0, #0 / beq ... ; ldr r0, [r0] ; cmp r0, r1
        var loadsKlass = false;
        foreach (var ins in insns)
        {
            if (ins.Mnemonic == "ldr" && (ins.Operands.Contains("[r0]", StringComparison.OrdinalIgnoreCase) || ins.Operands.Contains("[r0,", StringComparison.OrdinalIgnoreCase)))
                loadsKlass = true;
            if (ins.Mnemonic is "bl" or "blx") return false;
        }
        return loadsKlass;
    }

    private string? ResolveSymbolName(ulong va)
    {
        if (_exports.TryGetValue(va, out var direct)) return direct;
        if (!_reader.IsMapped(va)) return null;
        var span = _reader.Slice(va, 12);
        if (span.Length < 12) return null;
        var w0 = BinaryPrimitives.ReadUInt32LittleEndian(span);
        var w1 = BinaryPrimitives.ReadUInt32LittleEndian(span[4..]);
        var w2 = BinaryPrimitives.ReadUInt32LittleEndian(span[8..]);
        if ((w0 & 0xFFFFF000u) == 0xE28FC000u && (w1 & 0xFFFFF000u) == 0xE28CC000u && (w2 & 0xFFFFF000u) == 0xE5BCF000u)
        {
            static uint Ror(uint imm8, uint rot) { var r = (int)(rot * 2); return r == 0 ? imm8 : (imm8 >> r) | (imm8 << (32 - r)); }
            var gotSlot = (uint)(va + 8) + Ror(w0 & 0xFFu, (w0 >> 8) & 0xFu) + Ror(w1 & 0xFFu, (w1 >> 8) & 0xFu) + (w2 & 0xFFFu);
            if (_reader.IsMapped(gotSlot))
            {
                var resolved = _reader.ReadU32(gotSlot) & ~1UL;
                if (_exports.TryGetValue(resolved, out var symName)) return symName;
            }
        }
        return null;
    }

    private static Arm32HelperKind ClassifyName(string? name)
    {
        if (string.IsNullOrEmpty(name)) return Arm32HelperKind.None;

        // Metadata cache lookups (v16-v21)
        if (name.Contains("GetMethodInfoFromIndex", StringComparison.Ordinal)) return Arm32HelperKind.V16MethodInfo;
        if (name.Contains("GetTypeInfoFromTypeIndex", StringComparison.Ordinal)) return Arm32HelperKind.V16TypeInfo;
        if (name.Contains("GetStringLiteralFromIndex", StringComparison.Ordinal)) return Arm32HelperKind.V16StringLiteral;
        if (name.Contains("GetIl2CppTypeFromIndex", StringComparison.Ordinal)) return Arm32HelperKind.V16Il2CppType;
        if (name.Contains("GetFieldInfoFromIndex", StringComparison.Ordinal)) return Arm32HelperKind.V16FieldInfo;

        // Core runtime allocation & type ops
        if (name.Contains("RaiseNullReferenceException", StringComparison.Ordinal)) return Arm32HelperKind.NullCheck;
        if (name.Contains("ClassInit", StringComparison.Ordinal) || name.Contains("Class4Init", StringComparison.Ordinal)
            || name.Contains("il2cpp_runtime_class_init", StringComparison.Ordinal)) return Arm32HelperKind.ClassInit;
        if (name.Contains("wbarrier", StringComparison.OrdinalIgnoreCase)) return Arm32HelperKind.WriteBarrier;
        if (name.Contains("Object3New", StringComparison.Ordinal) || name.Contains("Object::New", StringComparison.Ordinal)
            || name.Contains("il2cpp_object_new", StringComparison.Ordinal)) return Arm32HelperKind.ObjectNew;
        if (name.Contains("Array11NewSpecific", StringComparison.Ordinal) || name.Contains("NewSpecific", StringComparison.Ordinal)
            || name.Contains("il2cpp_array_new", StringComparison.Ordinal)) return Arm32HelperKind.ArrayNew;
        if (name.Contains("Array4New2", StringComparison.Ordinal) || name.Contains("Array::New2", StringComparison.Ordinal))
            return Arm32HelperKind.ArrayNew2;
        if (name.Contains("Object3Box", StringComparison.Ordinal) || name.Contains("Object::Box", StringComparison.Ordinal)
            || name.Contains("il2cpp_value_box", StringComparison.Ordinal)) return Arm32HelperKind.Box;
        if (name.Contains("UnboxNullable", StringComparison.Ordinal)) return Arm32HelperKind.UnboxNullable;
        if (name.Contains("Object5Unbox", StringComparison.Ordinal) || name.Contains("Object::Unbox", StringComparison.Ordinal)
            || name.Contains("il2cpp_object_unbox", StringComparison.Ordinal)) return Arm32HelperKind.Unbox;
        if (name.Contains("Object6IsInst", StringComparison.Ordinal) || name.Contains("Object::IsInst", StringComparison.Ordinal))
            return Arm32HelperKind.IsInst;
        if (name.Contains("IsAssignableFrom", StringComparison.Ordinal)) return Arm32HelperKind.IsAssignableFrom;
        if (name.Contains("InvalidCastException", StringComparison.Ordinal)) return Arm32HelperKind.Castclass;
        if (name.Contains("GetIndexOutOfRangeException", StringComparison.Ordinal)) return Arm32HelperKind.IndexOutOfRange;
        if (name.Contains("Exception5Raise", StringComparison.Ordinal) || name.Contains("Exception::Raise", StringComparison.Ordinal)
            || name.Contains("il2cpp_raise_exception", StringComparison.Ordinal)
            || name is "__cxa_throw" or "_ZSt9terminatev" or "_Unwind_Resume") return Arm32HelperKind.RaiseException;
        if (name == "__cxa_begin_catch") return Arm32HelperKind.CxaBeginCatch;
        if (name == "__cxa_end_catch") return Arm32HelperKind.CxaEndCatch;
        if (name == "__cxa_allocate_exception") return Arm32HelperKind.CxaAllocException;

        // Virtual / interface dispatch lookups
        if (name.Contains("GetVirtualInvokeData", StringComparison.Ordinal)) return Arm32HelperKind.VirtInvoke;
        if (name.Contains("GetInterfaceInvokeData", StringComparison.Ordinal)) return Arm32HelperKind.IfaceInvoke;

        // libc memory / integer EABI / math
        if (name is "memset" or "__aeabi_memset" or "__aeabi_memclr" or "__aeabi_memclr4" or "__aeabi_memclr8")
            return Arm32HelperKind.Memset;
        if (name is "memcpy" or "__aeabi_memcpy" or "__aeabi_memcpy4" or "__aeabi_memcpy8")
            return Arm32HelperKind.Memcpy;
        if (name == "memmove") return Arm32HelperKind.Memcpy;
        if (name == "__aeabi_idiv") return Arm32HelperKind.DivI32;
        if (name is "__modsi3" or "__aeabi_idivmod") return Arm32HelperKind.ModI32;
        if (name == "__aeabi_uidiv") return Arm32HelperKind.DivU32;
        if (name is "__umodsi3" or "__aeabi_uidivmod") return Arm32HelperKind.ModU32;
        if (name == "__aeabi_ldivmod") return Arm32HelperKind.DivI64;
        if (name == "__moddi3") return Arm32HelperKind.ModI64;
        if (name == "__aeabi_uldivmod") return Arm32HelperKind.DivU64;
        if (name == "__umoddi3") return Arm32HelperKind.ModU64;

        if (IsCrtMathName(name)) return Arm32HelperKind.CrtMath;
        return Arm32HelperKind.None;
    }

    internal static bool IsCrtMathName(string name) => name is
        "sin" or "sinf" or "cos" or "cosf" or "tan" or "tanf" or
        "asin" or "asinf" or "acos" or "acosf" or "atan" or "atanf" or "atan2" or "atan2f" or
        "sinh" or "coshf" or "tanh" or "tanhf" or
        "sqrt" or "sqrtf" or "pow" or "powf" or "exp" or "expf" or "log" or "logf" or "log10" or "log10f" or
        "floor" or "floorf" or "ceil" or "ceilf" or "round" or "roundf" or "trunc" or "truncf" or
        "fabs" or "fabsf" or "fmod" or "fmodf";

    private static bool IsReturn(in Arm32Insn ins) =>
        (ins.Mnemonic == "bx" && ins.Operands.Trim().Equals("lr", StringComparison.OrdinalIgnoreCase))
        || (ins.Mnemonic.StartsWith("pop", StringComparison.Ordinal) && ins.Operands.Contains("pc", StringComparison.OrdinalIgnoreCase));

    private static bool TryParseHexOrDec(ReadOnlySpan<char> span, out ulong value)
    {
        span = span.Trim();
        if (span.StartsWith("#")) span = span[1..].Trim();
        if (span.StartsWith("0x", StringComparison.OrdinalIgnoreCase))
            return ulong.TryParse(span[2..], NumberStyles.HexNumber, CultureInfo.InvariantCulture, out value);
        return ulong.TryParse(span, NumberStyles.Integer, CultureInfo.InvariantCulture, out value);
    }
}
