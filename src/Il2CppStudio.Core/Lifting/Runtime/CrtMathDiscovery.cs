using Iced.Intel;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Disassembly;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Core.Lifting.Runtime;

/// <summary>
/// Discovers C runtime math thunks/functions (<c>sqrt</c>, <c>sin</c>, <c>cos</c>, <c>floor</c>, <c>ceil</c>, …) in
/// stripped builds without PDB symbols by inspecting the bodies of <c>System.Math</c> and <c>UnityEngine.Mathf</c>
/// metadata methods, each of which delegates its slow path (or entire body) to the corresponding CRT routine.
/// </summary>
public static class CrtMathDiscovery
{
    private static readonly Dictionary<(string Name, int Arity), (string DoubleCrt, string SingleCrt)> KnownMethods = new()
    {
        [("Sqrt", 1)] = ("sqrt", "sqrtf"),
        [("Sin", 1)] = ("sin", "sinf"),
        [("Cos", 1)] = ("cos", "cosf"),
        [("Tan", 1)] = ("tan", "tanf"),
        [("Asin", 1)] = ("asin", "asinf"),
        [("Acos", 1)] = ("acos", "acosf"),
        [("Atan", 1)] = ("atan", "atanf"),
        [("Atan2", 2)] = ("atan2", "atan2f"),
        [("Pow", 2)] = ("pow", "powf"),
        [("Exp", 1)] = ("exp", "expf"),
        [("Log", 1)] = ("log", "logf"),
        [("Log10", 1)] = ("log10", "log10f"),
        [("Floor", 1)] = ("floor", "floorf"),
        [("FloorToInt", 1)] = ("floor", "floorf"),
        [("Ceiling", 1)] = ("ceil", "ceilf"),
        [("Ceil", 1)] = ("ceil", "ceilf"),
        [("CeilToInt", 1)] = ("ceil", "ceilf"),
        [("ModF", 2)] = ("modf", "modff"),
    };

    public static void Discover(NativeSymbolizer sym, X64Disassembler disasm, RuntimeHelperMap map, IReadOnlyDictionary<ulong, string>? iatNames = null)
    {
        if (iatNames is { Count: > 0 })
        {
            foreach (var (slotVa, rawSym) in iatNames)
            {
                if (NormalizeCrtImportName(rawSym) is { } norm)
                    map.ExportNames.TryAdd(slotVa, norm);
            }
        }
        var reader = sym.Registration.Reader;
        foreach (var type in sym.Model.Types)
        {
            if (type.FullName is not ("System.Math" or "System.MathF" or "UnityEngine.Mathf")) continue;
            foreach (var m in type.Methods)
            {
                if (!KnownMethods.TryGetValue((m.Name, m.ParameterTypeIndices.Count), out var crt)) continue;
                if (!sym.Registration.TryGetType(m.ParameterTypeIndices[0], out var pt)
                    || pt.Type is not (Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8)) continue;
                var va = sym.Map.GetMethodVa(m.Index);
                if (va == 0) continue;
                var fn = disasm.Disassemble(va, 0x200);
                if (fn.Instructions.Count == 0) continue;

                ulong callee = 0;
                var count = 0;
                var convertsToDouble = pt.Type == Il2CppTypeEnum.R8;
                foreach (var ins in fn.Instructions)
                {
                    if (ins.Mnemonic == Mnemonic.Int3) break;
                    if (ins.Mnemonic is Mnemonic.Cvtss2sd or Mnemonic.Cvtps2pd) convertsToDouble = true;
                    if (ins.Mnemonic is not (Mnemonic.Call or Mnemonic.Jmp)) continue;
                    if (ins.Op0Kind is not (OpKind.NearBranch64 or OpKind.NearBranch32)) continue;
                    var target = ins.NearBranchTarget;
                    if (target >= fn.StartVa && target < fn.EndVa) continue;
                    if (map.KindOf(target) != RuntimeHelperKind.Unknown || sym.Map.SymbolAt(target) is not null) continue;
                    if (callee != target) { callee = target; count++; }
                }
                if (count == 1 && callee != 0)
                {
                    var name = convertsToDouble ? crt.DoubleCrt : crt.SingleCrt;
                    map.ExportNames.TryAdd(callee, name);
                    var resolved = RuntimeHelperAnchors.ResolveImplementation(reader, callee);
                    if (resolved != callee) map.ExportNames.TryAdd(resolved, name);
                    if (reader.PointerSize == 4)
                    {
                        var mAbi = ClassifyWin32MathAbi(disasm, resolved != 0 ? resolved : callee);
                        map.Win32MathAbis[callee] = mAbi;
                        if (resolved != callee) map.Win32MathAbis[resolved] = mAbi;
                    }
                }
            }
        }
        // Address order, not concurrent-dictionary order: naming is
        // first-writer-wins (TryAdd) and later shapes consult names assigned
        // earlier in this loop, so enumeration order is part of the result
        // and must not follow parallel scan timing. Two passes: some shapes
        // are proven through a callee they call (a rounding body through the
        // modf it delegates to), and that callee may sit at a higher address
        // than its caller, so the second pass retries only the still-unnamed.
        for (var pass = 0; pass < 2; pass++)
        foreach (var (otherVa, stats) in map.Stats.OrderBy(kv => kv.Key))
        {
            if (map.KindOf(otherVa) != RuntimeHelperKind.Unknown || map.ExportNames.ContainsKey(otherVa)) continue;
            if (stats.FollowedByRad2Deg > 0 && stats.RcxSetJustBefore == 0)
            {
                map.ExportNames.TryAdd(otherVa, stats.Xmm1SetBefore > 0 ? "atan2f" : "acosf");
                continue;
            }
            var targetVa = otherVa;
            for (var hop = 0; hop < 3; hop++)
            {
                var fn = disasm.Disassemble(targetVa, 0x20);
                if (fn.Instructions.Count > 0 && fn.Instructions[0].Mnemonic == Mnemonic.Jmp
                    && fn.Instructions[0].Op0Kind is OpKind.NearBranch64 or OpKind.NearBranch32)
                    targetVa = fn.Instructions[0].NearBranchTarget;
                else break;
            }
            var subFn = disasm.Disassemble(targetVa, 0x180);
            var isWin32 = reader.PointerSize == 4;
            if (iatNames is { Count: > 0 } && TryMatchCrtIatThunk(subFn.Instructions, reader, iatNames, out var iatCrtName))
            {
                map.ExportNames.TryAdd(otherVa, iatCrtName);
                if (targetVa != otherVa) map.ExportNames.TryAdd(targetVa, iatCrtName);
                if (isWin32)
                {
                    var mAbi = iatCrtName is "_ftol2" or "_ftol2_64" or "_aullshr" or "_allshr" or "_allshl" or "__dtol3"
                        ? Win32MathAbi.X87ToSt0
                        : Win32MathAbi.StackToSt0;
                    map.Win32MathAbis[otherVa] = mAbi;
                    if (targetVa != otherVa) map.Win32MathAbis[targetVa] = mAbi;
                }
                continue;
            }
            if (!isWin32 && TryMatchMsvcRoundSingle(subFn.Instructions, map.ExportNames, iatNames))
            {
                // The odd-bit test in this shape is ties-to-even (banker's)
                // rounding, not C roundf's ties-away-from-zero, so it gets
                // its own name and emission instead of borrowing roundf's.
                map.ExportNames.TryAdd(otherVa, "roundf_even");
                if (targetVa != otherVa) map.ExportNames.TryAdd(targetVa, "roundf_even");
                continue;
            }
            if (!isWin32 && stats.RcxSetJustBefore == 0 && TryMatchModfDouble(subFn.Instructions))
            {
                map.ExportNames.TryAdd(otherVa, "modf");
                if (targetVa != otherVa) map.ExportNames.TryAdd(targetVa, "modf");
                continue;
            }
            if (!isWin32 && stats.Xmm0SetBefore > 0 && stats.Xmm1SetBefore > 0
                && TryMatchPowSingle(subFn.Instructions))
            {
                map.ExportNames.TryAdd(otherVa, "powf");
                if (targetVa != otherVa) map.ExportNames.TryAdd(targetVa, "powf");
                continue;
            }
            if (!isWin32 && subFn.Instructions.Any(x => x.Mnemonic == Mnemonic.Sqrtss)
                && subFn.Instructions.Any(x => x.Mnemonic == Mnemonic.Lea && x.IsIPRelativeMemoryOperand
                    && reader.ReadCString(x.IPRelativeMemoryAddress, 6) == "sqrtf"))
            {
                map.ExportNames.TryAdd(otherVa, "sqrtf");
                continue;
            }
            if (isWin32 && TryMatchWin32Dtol3(subFn.Instructions))
            {
                map.ExportNames.TryAdd(otherVa, "__dtol3");
                if (targetVa != otherVa) map.ExportNames.TryAdd(targetVa, "__dtol3");
                map.Win32MathAbis[otherVa] = Win32MathAbi.XmmToInt64;
                continue;
            }
            if (isWin32 && TryMatchWin32Ftol2(subFn.Instructions, out var ftolName))
            {
                map.ExportNames.TryAdd(otherVa, ftolName);
                if (targetVa != otherVa) map.ExportNames.TryAdd(targetVa, ftolName);
                continue;
            }
            if (isWin32 && TryMatchWin32Shift64(subFn.Instructions, out var shiftName))
            {
                map.ExportNames.TryAdd(otherVa, shiftName);
                if (targetVa != otherVa) map.ExportNames.TryAdd(targetVa, shiftName);
                continue;
            }
            if ((stats.Xmm0SetBefore > 0 || (isWin32 && stats.FollowedByInt3 == 0)) && stats.RaxUsedAfter == 0
                && TryMatchTrigSingle(subFn.Instructions, reader, out var trigName))
            {
                map.ExportNames.TryAdd(otherVa, trigName);
                if (isWin32) map.Win32MathAbis[otherVa] = ClassifyWin32MathAbi(disasm, targetVa);
                continue;
            }
            if ((isWin32 || (stats.RcxSetJustBefore == 0 && stats.Xmm0SetBefore > 0 && stats.Xmm1SetBefore > 0))
                && stats.FollowedByInt3 == 0 && TryMatchFmodSingle(subFn.Instructions))
            {
                map.ExportNames.TryAdd(otherVa, "fmodf");
                if (isWin32) map.Win32MathAbis[otherVa] = ClassifyWin32MathAbi(disasm, targetVa);
                continue;
            }
            var round = FindRound(subFn.Instructions);
            if (round.IsInvalid && subFn.Instructions.Count >= 2 && subFn.Instructions[0].Mnemonic == Mnemonic.Cmp
                && subFn.Instructions[1].Op0Kind is OpKind.NearBranch64 or OpKind.NearBranch32)
            {
                round = FindRound(disasm.Disassemble(subFn.Instructions[1].NearBranchTarget, 0x40).Instructions);
            }
            if (!round.IsInvalid)
            {
                var imm = round.Immediate8 & 3;
                var single = round.Mnemonic is Mnemonic.Roundps or Mnemonic.Roundss or Mnemonic.Vroundps or Mnemonic.Vroundss
                    || subFn.Instructions.Any(x => x.Mnemonic == Mnemonic.Cvtsd2ss);
                if (imm == 2)
                {
                    map.ExportNames.TryAdd(otherVa, single ? "ceilf" : "ceil");
                    if (isWin32) map.Win32MathAbis[otherVa] = ClassifyWin32MathAbi(disasm, targetVa);
                    continue;
                }
                if (imm == 1)
                {
                    map.ExportNames.TryAdd(otherVa, single ? "floorf" : "floor");
                    if (isWin32) map.Win32MathAbis[otherVa] = ClassifyWin32MathAbi(disasm, targetVa);
                    continue;
                }
            }
            if (!isWin32 && stats.Xmm0SetBefore > 0 && stats.RaxUsedAfter == 0
                && TryMatchSoftwareFloorCeil(subFn.Instructions, out var floorCeilName))
            {
                map.ExportNames.TryAdd(otherVa, floorCeilName);
                if (targetVa != otherVa) map.ExportNames.TryAdd(targetVa, floorCeilName);
                continue;
            }
            if (subFn.Instructions.Count > 12 || !subFn.Instructions.Any(x => x.Mnemonic == Mnemonic.Cvtsd2ss))
            {
                if (isWin32 && TryMatchWin32Modf(subFn.Instructions))
                {
                    map.ExportNames.TryAdd(otherVa, "modf");
                    map.Win32MathAbis[otherVa] = ClassifyWin32MathAbi(disasm, targetVa);
                }
                continue;
            }
            foreach (var x in subFn.Instructions)
            {
                if (x.Mnemonic is not (Mnemonic.Call or Mnemonic.Jmp) || x.Op0Kind is not (OpKind.NearBranch64 or OpKind.NearBranch32)) continue;
                var t = x.NearBranchTarget;
                if (t >= subFn.StartVa && t < subFn.EndVa) continue;
                if (map.ExportNames.TryGetValue(t, out var dName) && CrtMath.IsKnown(dName)
                    && (dName.EndsWith('f') || CrtMath.IsKnown(dName + "f")))
                {
                    map.ExportNames.TryAdd(otherVa, dName.EndsWith('f') ? dName : dName + "f");
                    if (isWin32) map.Win32MathAbis[otherVa] = ClassifyWin32MathAbi(disasm, targetVa);
                    break;
                }
            }
        }
    }

    private static Instruction FindRound(IReadOnlyList<Instruction> insns) =>
        insns.FirstOrDefault(x => x.Mnemonic is Mnemonic.Roundps or Mnemonic.Roundss or Mnemonic.Roundpd or Mnemonic.Roundsd
            or Mnemonic.Vroundps or Mnemonic.Vroundss or Mnemonic.Vroundpd or Mnemonic.Vroundsd);

    private static bool TryMatchTrigSingle(IReadOnlyList<Instruction> insns, Core.Binary.VirtualReader reader, out string name) =>
        TryMatchTrigSingle(insns, addr => reader.IsMapped(addr) ? reader.ReadU64(addr) : null,
            reader.PointerSize == 4, out name);

    /// <summary>
    /// Single-precision trig entry shape: the argument is widened to double,
    /// range-reduced against pi/4, and evaluated with the sin or cos
    /// polynomial. Newer CRT builds compare against pi/4 as a double
    /// immediate instead of a float compare, and the cos entry reaches its
    /// polynomial through the 2/pi and pi/2 range-reduction constants, so
    /// those constants are accepted as the cos witness. The cos body also
    /// contains the sin polynomial for odd quadrants, so a lone 1/6 constant
    /// does not decline the cos reading; what separates the entries is that
    /// sin first checks the small-argument thresholds (returning x itself)
    /// and carries the full sin polynomial, while cos goes straight to its
    /// x-squared polynomial. Presence of either sin witness declines cos.
    /// </summary>
    internal static bool TryMatchTrigSingle(
        IReadOnlyList<Instruction> insns, Func<ulong, ulong?> readConstant, bool win32, out string name)
    {
        name = "";
        var hasPiOver4 = false;
        var hasFloatToDouble = false;
        var hasSinS3 = false;
        var hasSinS5 = false;
        var hasCosC2 = false;
        var hasTwoOverPi = false;
        var hasPiOver2Hi = false;
        var hasSmallThreshold = false;
        foreach (var x in insns)
        {
            if (x.Mnemonic == Mnemonic.Cmp && x.Op1Kind is OpKind.Immediate32 && (uint)x.GetImmediate(1) == 0x3F490FDBu)
                hasPiOver4 = true;
            if (HasImmediate(x, 0x3FE921FB54442D18UL))   // pi/4 as a double immediate
                hasPiOver4 = true;
            if (HasImmediate(x, 0x3F20000000000000UL))   // sin small-argument threshold
                hasSmallThreshold = true;
            if (x.Mnemonic is Mnemonic.Cvtss2sd or Mnemonic.Vcvtss2sd)
                hasFloatToDouble = true;
            var memAddr = x.IsIPRelativeMemoryOperand ? x.IPRelativeMemoryAddress
                : (win32 && x.Op1Kind == OpKind.Memory && x.MemoryBase == Register.None && x.MemoryIndex == Register.None ? x.MemoryDisplacement32 : 0UL);
            if (memAddr != 0 && readConstant(memAddr) is { } c64)
            {
                if (c64 is 0xBFC5555555555555UL or 0x3FC5555555555555UL) hasSinS3 = true;        // ±1/6 in sin(x)
                else if (c64 is 0x3F81111111111111UL or 0xBF81111111111111UL) hasSinS5 = true;   // ±1/120 in sin(x)
                else if (c64 is 0x3FA5555555555555UL or 0xBFA5555555555555UL) hasCosC2 = true;   // ±1/24 in cos(x)
                else if (c64 == 0x3FE45F306DC9C883UL) hasTwoOverPi = true;                       // 2/pi
                else if (c64 == 0x3FF921FB54400000UL) hasPiOver2Hi = true;                       // pi/2, high word
            }
        }
        if (!hasPiOver4 || !hasFloatToDouble) return false;
        if (hasSinS3 && hasSinS5) { name = "sinf"; return true; }
        if (!hasSinS5 && !hasSmallThreshold && (hasCosC2 && !hasSinS3 || hasTwoOverPi && hasPiOver2Hi)) { name = "cosf"; return true; }
        return false;
    }

    private static bool HasImmediate(Instruction x, ulong value)
    {
        for (var i = 0; i < x.OpCount; i++)
        {
            if (x.GetOpKind(i) is OpKind.Immediate8 or OpKind.Immediate8to32 or OpKind.Immediate8to64
                or OpKind.Immediate32 or OpKind.Immediate32to64 or OpKind.Immediate64
                && x.GetImmediate(i) == value)
                return true;
        }
        return false;
    }

    /// <summary>
    /// <c>modf(double, double*)</c> body: the integral part is stored through
    /// the second argument pointer and the fractional part returned. The
    /// store through RDX separates it from the adjacent software floor/ceil
    /// bodies, which share the exponent thresholds but write no out-pointer.
    /// </summary>
    internal static bool TryMatchModfDouble(IReadOnlyList<Instruction> insns)
    {
        var hasOutStore = false;
        var hasAbsMask = false;
        var hasLargeThreshold = false;
        var hasInfThreshold = false;
        var hasFracSubtract = false;
        foreach (var x in insns)
        {
            if (x.Mnemonic is Mnemonic.Movsd or Mnemonic.Vmovsd
                && x.Op0Kind == OpKind.Memory && x.MemoryBase == Register.RDX && x.MemoryIndex == Register.None)
                hasOutStore = true;
            if (HasImmediate(x, 0x7FFFFFFFFFFFFFFFUL)) hasAbsMask = true;
            if (HasImmediate(x, 0x4340000000000000UL)) hasLargeThreshold = true;   // 2^53
            if (HasImmediate(x, 0x7FF0000000000000UL)) hasInfThreshold = true;
            if (x.Mnemonic is Mnemonic.Subsd or Mnemonic.Vsubsd) hasFracSubtract = true;
        }
        return hasOutStore && hasAbsMask && hasLargeThreshold && hasInfThreshold && hasFracSubtract;
    }

    /// <summary>
    /// Software floor/ceil (no round instruction): mask off the fractional
    /// mantissa bits, then adjust by one in the direction of the rounding.
    /// The single add/subtract of 1.0 is the direction witness; a window
    /// containing both (the neighbouring body bleeding into the scan window,
    /// or a rounding body) declines instead of guessing.
    /// </summary>
    internal static bool TryMatchSoftwareFloorCeil(IReadOnlyList<Instruction> insns, out string name)
    {
        name = "";
        var floatLarge = false;
        var floatOne = false;
        var floatShift = false;
        var doubleLarge = false;
        var doubleOne = false;
        var doubleShift = false;
        var addSingle = 0;
        var subSingle = 0;
        var addDouble = 0;
        var subDouble = 0;
        var hasOutStore = false;
        foreach (var x in insns)
        {
            if (HasImmediate(x, 0x4B800000UL)) floatLarge = true;        // 2^23 as float bits
            if (HasImmediate(x, 0x3F800000UL)) floatOne = true;          // 1.0 as float bits
            if (HasImmediate(x, 0x4340000000000000UL)) doubleLarge = true;
            if (HasImmediate(x, 0x3FF0000000000000UL)) doubleOne = true;
            if (x.Mnemonic is Mnemonic.Shr or Mnemonic.Vpsrlq && HasImmediate(x, 0x17)) floatShift = true;
            if (x.Mnemonic is Mnemonic.Shr or Mnemonic.Vpsrlq && HasImmediate(x, 0x34)) doubleShift = true;
            if (x.Mnemonic is Mnemonic.Addss or Mnemonic.Vaddss) addSingle++;
            if (x.Mnemonic is Mnemonic.Subss or Mnemonic.Vsubss) subSingle++;
            if (x.Mnemonic is Mnemonic.Addsd or Mnemonic.Vaddsd) addDouble++;
            if (x.Mnemonic is Mnemonic.Subsd or Mnemonic.Vsubsd) subDouble++;
            if (x.Mnemonic is Mnemonic.Movsd or Mnemonic.Vmovsd or Mnemonic.Movss or Mnemonic.Vmovss
                && x.Op0Kind == OpKind.Memory && x.MemoryBase == Register.RDX && x.MemoryIndex == Register.None)
                hasOutStore = true;
        }
        if (hasOutStore) return false;   // modf shape, not floor/ceil
        if (floatLarge && floatOne && floatShift)
        {
            if (addSingle > 0 && subSingle == 0) { name = "ceilf"; return true; }
            if (subSingle > 0 && addSingle == 0) { name = "floorf"; return true; }
            return false;
        }
        if (doubleLarge && doubleOne && doubleShift)
        {
            if (addDouble > 0 && subDouble == 0) { name = "ceil"; return true; }
            if (subDouble > 0 && addDouble == 0) { name = "floor"; return true; }
        }
        return false;
    }

    /// <summary>
    /// <c>powf</c> entry: both float arguments are packed and widened to a
    /// double pair together, then the base is range-checked against the
    /// table-driven log2 path. The pack-and-widen of both arguments is what
    /// separates it from the other two-argument float functions, which widen
    /// each argument separately.
    /// </summary>
    internal static bool TryMatchPowSingle(IReadOnlyList<Instruction> insns)
    {
        var hasPack = false;
        var hasWidenPair = false;
        var hasBaseCheck = false;
        var hasInfCheck = false;
        foreach (var x in insns)
        {
            if (x.Mnemonic is Mnemonic.Punpckldq or Mnemonic.Vpunpckldq) hasPack = true;
            if (x.Mnemonic is Mnemonic.Cvtps2pd or Mnemonic.Vcvtps2pd) hasWidenPair = true;
            if (HasImmediate(x, 0x3F880000UL)) hasBaseCheck = true;      // 1.0625 as float bits
            if (HasImmediate(x, 0x7F800000UL)) hasInfCheck = true;
        }
        return hasPack && hasWidenPair && hasBaseCheck && hasInfCheck;
    }

    private static bool TryMatchFmodSingle(IReadOnlyList<Instruction> insns)
    {
        var cvts = 0;
        var hasAbsMask = false;
        var hasExpMask = false;
        var hasExpRange = false;
        var hasSignOrScale = false;
        foreach (var x in insns)
        {
            if (x.Mnemonic is Mnemonic.Cvtss2sd or Mnemonic.Vcvtss2sd) cvts++;
            if (x.Op1Kind is OpKind.Immediate8 or OpKind.Immediate8to32 or OpKind.Immediate8to64
                or OpKind.Immediate32 or OpKind.Immediate32to64 or OpKind.Immediate64)
            {
                var imm = x.GetImmediate(1);
                if (imm == 0x7FFFFFFFFFFFFFFFUL) hasAbsMask = true;
                else if (imm == 0x7FFUL) hasExpMask = true;
                else if (imm is 0x7FEUL or 0x7FDUL) hasExpRange = true;
                else if (imm is 0x8000000000000000UL or 0x3E70000000000000UL) hasSignOrScale = true;
            }
        }
        return cvts >= 2 && hasAbsMask && hasExpMask && hasExpRange && hasSignOrScale;
    }

    private static bool TryMatchWin32Modf(IReadOnlyList<Instruction> insns)
    {
        var hasStmxcsr = false;
        var hasFnstcw = false;
        var hasPsrlq = false;
        foreach (var x in insns)
        {
            if (x.Mnemonic == Mnemonic.Stmxcsr) hasStmxcsr = true;
            else if (x.Mnemonic == Mnemonic.Fnstcw) hasFnstcw = true;
            else if (x.Mnemonic == Mnemonic.Psrlq) hasPsrlq = true;
        }
        return hasStmxcsr && hasFnstcw && hasPsrlq;
    }

    internal static bool TryMatchWin32Ftol2(IReadOnlyList<Instruction> insns, out string name)
    {
        name = "_ftol2";
        if (insns.Count is < 3 or > 48) return false;
        var hasFist = false;
        var is64 = false;
        var hasRet = false;
        foreach (var x in insns)
        {
            if (x.Mnemonic is Mnemonic.Fisttp or Mnemonic.Fistp && x.Op0Kind == OpKind.Memory && x.MemoryBase == Register.ESP)
            {
                hasFist = true;
                if (x.MemorySize.GetSize() == 8) is64 = true;
            }
            else if (x.Mnemonic is Mnemonic.Ret or Mnemonic.Retf)
            {
                hasRet = true;
            }
        }
        if (!hasFist || !hasRet) return false;
        name = is64 ? "_ftol2_64" : "_ftol2";
        return true;
    }

    internal static bool TryMatchWin32Shift64(IReadOnlyList<Instruction> insns, out string name)
    {
        name = "";
        if (insns.Count is < 8 or > 24 || insns.Any(x => x.Mnemonic == Mnemonic.Call)) return false;
        var hasCmp40 = false;
        var hasCmp20 = false;
        var hasShrd = false;
        var hasShld = false;
        var hasShrEdx = false;
        var hasSarEdx = false;
        var hasShlEax = false;
        foreach (var x in insns)
        {
            if (x.Mnemonic == Mnemonic.Cmp && x.Op0Kind == OpKind.Register && x.Op0Register == Register.CL
                && x.Op1Kind is OpKind.Immediate8 or OpKind.Immediate8to32)
            {
                var imm = x.GetImmediate(1);
                if (imm == 0x40) hasCmp40 = true;
                else if (imm == 0x20) hasCmp20 = true;
            }
            else if (x.Mnemonic == Mnemonic.Shrd && x.Op0Register == Register.EAX && x.Op1Register == Register.EDX)
                hasShrd = true;
            else if (x.Mnemonic == Mnemonic.Shld && x.Op0Register == Register.EDX && x.Op1Register == Register.EAX)
                hasShld = true;
            else if (x.Mnemonic == Mnemonic.Shr && x.Op0Register == Register.EDX)
                hasShrEdx = true;
            else if (x.Mnemonic == Mnemonic.Sar && x.Op0Register == Register.EDX)
                hasSarEdx = true;
            else if (x.Mnemonic == Mnemonic.Shl && x.Op0Register == Register.EAX)
                hasShlEax = true;
        }
        if (!hasCmp40 || !hasCmp20) return false;
        if (hasShrd && hasShrEdx) { name = "_aullshr"; return true; }
        if (hasShrd && hasSarEdx) { name = "_allshr"; return true; }
        if (hasShld && hasShlEax) { name = "_allshl"; return true; }
        return false;
    }

    private static bool TryMatchWin32Dtol3(IReadOnlyList<Instruction> insns)
    {
        var hasCvttsd2si = false;
        var hasCdq = false;
        var hasAvx512 = false;
        var has41E = false;
        var has43E = false;
        foreach (var x in insns)
        {
            if (x.Mnemonic == Mnemonic.Cvttsd2si) hasCvttsd2si = true;
            else if (x.Mnemonic == Mnemonic.Cdq) hasCdq = true;
            else if (x.Mnemonic == Mnemonic.Vcvttpd2qq) hasAvx512 = true;
            if (x.Op1Kind is OpKind.Immediate32 or OpKind.Immediate32to64)
            {
                var imm = (uint)x.GetImmediate(1);
                if (imm == 0x41E00000u) has41E = true;
                else if (imm == 0x43E00000u) has43E = true;
            }
        }
        return hasCvttsd2si && hasCdq && (hasAvx512 || (has41E && has43E));
    }

    private static Win32MathAbi ClassifyWin32MathAbi(X64Disassembler disasm, ulong va)
    {
        var target = va;
        for (var hop = 0; hop < 3; hop++)
        {
            var probe = disasm.Disassemble(target, 0x20);
            if (probe.Instructions.Count > 0 && probe.Instructions[0].Mnemonic == Mnemonic.Jmp
                && probe.Instructions[0].Op0Kind is OpKind.NearBranch32 or OpKind.NearBranch64)
                target = probe.Instructions[0].NearBranchTarget;
            else break;
        }
        var fn = disasm.Disassemble(target, 0x60);
        long espDelta = 0;
        var readsXmm0 = false;
        var count = Math.Min(16, fn.Instructions.Count);
        for (var i = 0; i < count; i++)
        {
            var ins = fn.Instructions[i];
            if (ins.Mnemonic is Mnemonic.Ret or Mnemonic.Retf or Mnemonic.Int3 or Mnemonic.Call or Mnemonic.Jmp) break;
            if ((ins.Op1Kind == OpKind.Memory || ins.Mnemonic == Mnemonic.Fld)
                && ins.MemoryBase == Register.ESP && ins.MemoryIndex == Register.None
                && unchecked((int)ins.MemoryDisplacement32) - espDelta == 4)
            {
                return Win32MathAbi.StackToSt0;
            }
            if ((ins.Op1Kind == OpKind.Register && ins.Op1Register == Register.XMM0
                    && !(ins.Mnemonic is Mnemonic.Pxor or Mnemonic.Xorps or Mnemonic.Xorpd && ins.Op0Kind == OpKind.Register && ins.Op0Register == Register.XMM0))
                || (ins.OpCount > 2 && ins.Op2Kind == OpKind.Register && ins.Op2Register == Register.XMM0)
                || (ins.Mnemonic is Mnemonic.Comisd or Mnemonic.Ucomisd or Mnemonic.Comiss or Mnemonic.Ucomiss
                    && ins.Op0Kind == OpKind.Register && ins.Op0Register == Register.XMM0))
            {
                readsXmm0 = true;
            }
            if (ins.Op0Kind == OpKind.Register && ins.Op0Register == Register.ESP)
            {
                if (ins.Mnemonic == Mnemonic.Sub && ins.Op1Kind != OpKind.Register)
                    espDelta += unchecked((int)ins.GetImmediate(1));
                else if (ins.Mnemonic == Mnemonic.Add && ins.Op1Kind != OpKind.Register)
                    espDelta -= unchecked((int)ins.GetImmediate(1));
                else if (ins.Mnemonic == Mnemonic.Lea && ins.MemoryBase == Register.ESP && ins.MemoryIndex == Register.None)
                    espDelta -= unchecked((int)ins.MemoryDisplacement32);
            }
            else if (ins.Mnemonic == Mnemonic.Push) espDelta += 4;
            else if (ins.Mnemonic == Mnemonic.Pop) espDelta -= 4;
        }
        return readsXmm0 ? Win32MathAbi.XmmToXmm : Win32MathAbi.X87ToSt0;
    }

    private static string? NormalizeCrtImportName(string raw)
    {
        var name = raw;
        if (name.StartsWith("__imp_", StringComparison.Ordinal)) name = name[6..];
        var at = name.IndexOf('@');
        if (at > 0) name = name[..at];
        if (CrtMath.IsKnown(name)) return name;
        if (name.StartsWith("_o_", StringComparison.Ordinal) && CrtMath.IsKnown(name[3..])) return name[3..];
        if (name.Length > 1 && name[0] == '_' && CrtMath.IsKnown(name[1..])) return name[1..];
        return null;
    }

    private static bool TryMatchCrtIatThunk(
        IReadOnlyList<Instruction> insns,
        Core.Binary.VirtualReader reader,
        IReadOnlyDictionary<ulong, string> iatNames,
        out string crtName)
    {
        crtName = "";
        if (insns.Count == 0 || insns[0].Mnemonic != Mnemonic.Jmp) return false;
        var ins = insns[0];
        var slotVa = TryGetIndirectMemoryTarget(ins, reader);
        if (slotVa == 0 || !iatNames.TryGetValue(slotVa, out var rawSym)) return false;
        if (NormalizeCrtImportName(rawSym) is not { } norm) return false;
        crtName = norm;
        return true;
    }

    private static ulong TryGetIndirectMemoryTarget(Instruction ins, Core.Binary.VirtualReader reader)
    {
        if (ins.IsIPRelativeMemoryOperand)
            return ins.IPRelativeMemoryAddress;
        if (reader.PointerSize == 4 && ins.Op0Kind == OpKind.Memory
            && ins.MemoryBase == Register.None && ins.MemoryIndex == Register.None)
            return ins.MemoryDisplacement32;
        return 0;
    }

    private static bool TryMatchMsvcRoundSingle(
        IReadOnlyList<Instruction> insns,
        IReadOnlyDictionary<ulong, string> exportNames,
        IReadOnlyDictionary<ulong, string>? iatNames)
    {
        if (insns.Count is < 14 or > 80) return false;
        var hasCvtss2sd = false;
        var hasCallsModf = false;
        var hasUcomisd = false;
        var hasCvttsd2si = false;
        var hasOddBitTest = false;
        var hasFloatNarrowOrOp = false;
        var returnsIntInEax = false;
        foreach (var x in insns)
        {
            if (x.Mnemonic is Mnemonic.Cvtss2sd or Mnemonic.Vcvtss2sd)
                hasCvtss2sd = true;
            else if (x.Mnemonic is Mnemonic.Cvtpd2ps or Mnemonic.Vcvtpd2ps or Mnemonic.Cvtsd2ss or Mnemonic.Vcvtsd2ss
                or Mnemonic.Addss or Mnemonic.Vaddss or Mnemonic.Subss or Mnemonic.Vsubss)
                hasFloatNarrowOrOp = true;
            else if (x.Mnemonic is Mnemonic.Ucomisd or Mnemonic.Vucomisd)
                hasUcomisd = true;
            else if (x.Mnemonic is Mnemonic.Cvttsd2si or Mnemonic.Vcvttsd2si)
            {
                hasCvttsd2si = true;
                if (x.Op0Kind == OpKind.Register && x.Op0Register == Register.EAX)
                    returnsIntInEax = true;
            }
            else if (x.Mnemonic == Mnemonic.Test && x.Op1Kind is OpKind.Immediate8 or OpKind.Immediate8to32 && x.GetImmediate(1) == 1)
                hasOddBitTest = true;
            else if (x.Mnemonic == Mnemonic.Call)
            {
                if (x.Op0Kind is OpKind.NearBranch64 or OpKind.NearBranch32
                    && exportNames.TryGetValue(x.NearBranchTarget, out var directName)
                    && directName is "modf" or "modff")
                    hasCallsModf = true;
                else if (x.IsIPRelativeMemoryOperand && iatNames is not null
                    && iatNames.TryGetValue(x.IPRelativeMemoryAddress, out var rawSym)
                    && NormalizeCrtImportName(rawSym) is "modf" or "modff")
                    hasCallsModf = true;
            }
        }
        return hasCvtss2sd && hasCallsModf && hasUcomisd && hasCvttsd2si && hasOddBitTest && hasFloatNarrowOrOp && !returnsIntInEax;
    }
}
