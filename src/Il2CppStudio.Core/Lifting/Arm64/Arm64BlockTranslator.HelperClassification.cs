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
    private Arm64HelperKind ClassifyNativeHelper(ulong va) =>
        ClassifyNativeHelper(_sym.Registration.Reader, _helperCache, va, _symbolNames);

    internal static Arm64HelperKind ClassifyNativeHelper(
        Binary.VirtualReader reader,
        ConcurrentDictionary<ulong, Arm64HelperKind> cache,
        ulong va,
        IReadOnlyDictionary<ulong, string>? symbolNames = null)
    {
        if (cache.TryGetValue(va, out var cached)) return cached;
        var kind = InspectHelper(reader, va, depth: 0, symbolNames);
        cache[va] = kind;
        return kind;
    }

    private static bool IsKnownNoReturnSymbol(string name) =>
        name is "__cxa_throw" or "__cxa_rethrow" or "il2cpp_raise_exception" or "abort" or "_Unwind_Resume"
            or "__stack_chk_fail"
        || name.Contains("il2cpp_codegen_raise_", StringComparison.Ordinal)
        || name.Contains("raise_exception", StringComparison.Ordinal);

    private static bool IsFunctionPrologueAfterCall(in Arm64Instruction ins) =>
        ins.Mnemonic is Arm64Mnemonic.BTI or Arm64Mnemonic.PACIASP
        || (ins.Mnemonic is Arm64Mnemonic.STR or Arm64Mnemonic.STP
            && ins.OperandCount >= 2
            && ins.GetOperand(ins.OperandCount - 1) is { Kind: Arm64OperandKind.Memory } mop
            && ((Arm64MemoryOperand)mop).Accessor is { BaseRegister.Kind: Arm64RegisterKind.SP, IsPreIncrement: true })
        || (ins.Mnemonic == Arm64Mnemonic.SUB && ins.OperandCount >= 3
            && ins.GetOperand(0) is { Kind: Arm64OperandKind.Register } op0 && ((Arm64RegisterOperand)op0).Value.Kind == Arm64RegisterKind.SP
            && ins.GetOperand(1) is { Kind: Arm64OperandKind.Register } op1 && ((Arm64RegisterOperand)op1).Value.Kind == Arm64RegisterKind.SP);

    private static Arm64HelperKind InspectHelper(
        Binary.VirtualReader reader, ulong va, int depth, IReadOnlyDictionary<ulong, string>? symbolNames)
    {
        if (symbolNames is not null && symbolNames.TryGetValue(va, out var directName) && IsKnownNoReturnSymbol(directName))
            return Arm64HelperKind.NoReturn;
        var impl = FollowBThunks(reader, va);
        if (symbolNames is not null && symbolNames.TryGetValue(impl, out var implName))
        {
            if (IsKnownNoReturnSymbol(implName)) return Arm64HelperKind.NoReturn;
            if (implName.Contains("wbarrier", StringComparison.OrdinalIgnoreCase)) return Arm64HelperKind.WriteBarrier;
            if (implName.Contains("runtime_class_init", StringComparison.OrdinalIgnoreCase)) return Arm64HelperKind.ClassInit;
            if (implName == "il2cpp_object_new") return Arm64HelperKind.ObjectNew;
            if (implName == "il2cpp_object_unbox") return Arm64HelperKind.Unbox;
        }
        var scanVa = impl;
        var unboxProbe = reader.Slice(impl, 24);
        if (unboxProbe.Length >= 8)
        {
            var probeIdx = 0;
            Arm64Instruction? firstOp = null;
            for (var off = 0; off + 4 <= unboxProbe.Length; off += 4)
            {
                var pIns = Arm64Instruction.Decode(BinaryPrimitives.ReadUInt32LittleEndian(unboxProbe.Slice(off, 4)));
                if (pIns.Id == Arm64InstructionId.Invalid) break;
                if (pIns.Mnemonic is Arm64Mnemonic.BTI or Arm64Mnemonic.PACIASP or Arm64Mnemonic.HINT or Arm64Mnemonic.NOP) continue;
                if (probeIdx == 0) { firstOp = pIns; probeIdx++; continue; }
                if (probeIdx == 1 && firstOp is { Mnemonic: Arm64Mnemonic.ADD, OperandCount: >= 3 } a0
                    && a0.GetOperand(0).Kind == Arm64OperandKind.Register && ((Arm64RegisterOperand)a0.GetOperand(0)).Value is { Kind: Arm64RegisterKind.X, Index: 0 }
                    && a0.GetOperand(1).Kind == Arm64OperandKind.Register && ((Arm64RegisterOperand)a0.GetOperand(1)).Value is { Kind: Arm64RegisterKind.X, Index: 0 }
                    && a0.GetOperand(2).Kind == Arm64OperandKind.Immediate && ((Arm64ImmediateOperand)a0.GetOperand(2)).Value == 16
                    && pIns.Mnemonic == Arm64Mnemonic.RET)
                    return Arm64HelperKind.Unbox;
                break;
            }
        }
        var head = reader.Slice(scanVa, 160);
        if (head.Length >= 8)
        {
            var sawBl = false;
            var sawRet = false;
            var sawBr = false;
            var sawCond = false;
            var sawExternalB = false;
            var scanBytes = 0;
            List<ulong>? blTargets = depth < 3 ? [] : null;
            for (var off = 0; off + 4 <= head.Length; off += 4)
            {
                var raw = BinaryPrimitives.ReadUInt32LittleEndian(head.Slice(off, 4));
                if (raw == 0) break;
                var ins = Arm64Instruction.Decode(raw);
                if (ins.Id == Arm64InstructionId.Invalid) break;
                var m = ins.Mnemonic;
                if (sawBl && IsFunctionPrologueAfterCall(ins))
                    break;
                scanBytes = off + 4;
                if (m is Arm64Mnemonic.RET or Arm64Mnemonic.BR)
                {
                    if (m == Arm64Mnemonic.RET) sawRet = true;
                    else sawBr = true;
                    break;
                }
                if (m == Arm64Mnemonic.B && ins.OperandCount == 1)
                {
                    var bTarget = Arm64Lifter.BranchTarget(scanVa + (ulong)off, ins, 0);
                    if (bTarget < scanVa || bTarget >= scanVa + 160)
                    {
                        if (sawBl && !sawCond && blTargets is not null)
                            blTargets.Add(bTarget);
                        else
                            sawExternalB = true;
                        break;
                    }
                }
                if (m is Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ
                    || (m == Arm64Mnemonic.B && ins.OperandCount == 2))
                {
                    sawCond = true;
                }
                else if (m == Arm64Mnemonic.BL)
                {
                    sawBl = true;
                    if (blTargets is not null)
                    {
                        var target = Arm64Lifter.BranchTarget(scanVa + (ulong)off, ins, 0);
                        if (target != scanVa && target != va) blTargets.Add(target);
                    }
                }
                else if (sawBl && m is Arm64Mnemonic.UDF or Arm64Mnemonic.BRK)
                {
                    return Arm64HelperKind.NoReturn;
                }
            }
            if (sawBl && !sawRet && !sawBr && !sawExternalB)
            {
                if (!sawCond && scanBytes <= 16) return Arm64HelperKind.NoReturn;
                if (blTargets is not null)
                {
                    foreach (var target in blTargets)
                    {
                        if (InspectHelper(reader, target, depth + 1, symbolNames) == Arm64HelperKind.NoReturn)
                            return Arm64HelperKind.NoReturn;
                    }
                }
            }
        }
        if (depth > 0) return Arm64HelperKind.Unknown;

        var body = reader.Slice(impl, 224);
        if (body.Length < 8) return Arm64HelperKind.Unknown;

        var hasAtomicLoad = false;
        var hasAtomicStore = false;
        var hasCall = false;
        var hasBitMask = false;
        var hasMetadataTagDecode = false;
        var ubfxFromArgCount = 0;
        var lsrFromArgCount = 0;
        var checksCctorFlag = false;
        var storesKlassPtr = false;
        var storesKlassPostInc = false;
        var loadsInstanceSize = false;
        var loadsZeroOffset = false;
        var loadsElemClassToX1 = false;
        var cbzCount = 0;
        var hasRetInBody = false;

        var preRetInsns = 0;
        var fsubSingle = 0;
        var fmulSingle = 0;
        var faddSingle = 0;
        var fmaddSingle = 0;
        var hasFsqrtSingle = false;
        var hasFcvtStoD = false;
        var hasFcmp = false;
        var fcvtzsCount = 0;
        var hasTst1 = false;
        var hasFcsel = false;
        var hasFrintm = false;
        var stoppedByPrologue = false;

        for (var off = 0; off + 4 <= body.Length; off += 4)
        {
            var raw = BinaryPrimitives.ReadUInt32LittleEndian(body.Slice(off, 4));
            if (raw == 0) break;
            var ins = Arm64Instruction.Decode(raw);
            if (ins.Id == Arm64InstructionId.Invalid) break;
            if (hasRetInBody && !stoppedByPrologue && IsFunctionPrologueAfterCall(ins))
                stoppedByPrologue = true;
            if (!stoppedByPrologue)
            {
                if (!hasRetInBody)
                    preRetInsns++;
                switch (ins.Mnemonic)
                {
                    case Arm64Mnemonic.FRINTM:
                        hasFrintm = true; break;
                }
            }
            if (!hasRetInBody)
            {
                switch (ins.Mnemonic)
                {
                    case Arm64Mnemonic.FSUB when ins.OperandCount >= 1 && ins.GetOperand(0).Kind == Arm64OperandKind.Register
                        && ((Arm64RegisterOperand)ins.GetOperand(0)).Value.VKind == Arm64RegisterVKind.S:
                        fsubSingle++; break;
                    case Arm64Mnemonic.FMUL when ins.OperandCount >= 1 && ins.GetOperand(0).Kind == Arm64OperandKind.Register
                        && ((Arm64RegisterOperand)ins.GetOperand(0)).Value.VKind == Arm64RegisterVKind.S:
                        fmulSingle++; break;
                    case Arm64Mnemonic.FADD when ins.OperandCount >= 1 && ins.GetOperand(0).Kind == Arm64OperandKind.Register
                        && ((Arm64RegisterOperand)ins.GetOperand(0)).Value.VKind == Arm64RegisterVKind.S:
                        faddSingle++; break;
                    case Arm64Mnemonic.FMADD when ins.OperandCount >= 1 && ins.GetOperand(0).Kind == Arm64OperandKind.Register
                        && ((Arm64RegisterOperand)ins.GetOperand(0)).Value.VKind == Arm64RegisterVKind.S:
                        fmaddSingle++; break;
                    case Arm64Mnemonic.FSQRT when ins.OperandCount >= 1 && ins.GetOperand(0).Kind == Arm64OperandKind.Register
                        && ((Arm64RegisterOperand)ins.GetOperand(0)).Value.VKind == Arm64RegisterVKind.S:
                        hasFsqrtSingle = true; break;
                    case Arm64Mnemonic.FCVT when ins.OperandCount >= 2
                        && ins.GetOperand(0).Kind == Arm64OperandKind.Register && ((Arm64RegisterOperand)ins.GetOperand(0)).Value.VKind == Arm64RegisterVKind.D
                        && ins.GetOperand(1).Kind == Arm64OperandKind.Register && ((Arm64RegisterOperand)ins.GetOperand(1)).Value.VKind == Arm64RegisterVKind.S:
                        hasFcvtStoD = true; break;
                    case Arm64Mnemonic.FCMP or Arm64Mnemonic.FCMPE:
                        hasFcmp = true; break;
                    case Arm64Mnemonic.FCVTZS:
                        fcvtzsCount++; break;
                    case Arm64Mnemonic.TST when ins.OperandCount >= 2
                        && ins.GetOperand(1).Kind == Arm64OperandKind.Immediate && ((Arm64ImmediateOperand)ins.GetOperand(1)).Value == 1:
                        hasTst1 = true; break;
                    case Arm64Mnemonic.ANDS when ins.OperandCount >= 3
                        && ins.GetOperand(0).Kind == Arm64OperandKind.Register && ((Arm64RegisterOperand)ins.GetOperand(0)).IsZeroRegister
                        && ins.GetOperand(2).Kind == Arm64OperandKind.Immediate && ((Arm64ImmediateOperand)ins.GetOperand(2)).Value == 1:
                        hasTst1 = true; break;
                    case Arm64Mnemonic.FCSEL:
                        hasFcsel = true; break;
                }
            }
            switch (ins.Mnemonic)
            {
                case Arm64Mnemonic.LDXR or Arm64Mnemonic.LDAXR: hasAtomicLoad = true; break;
                case Arm64Mnemonic.STXR or Arm64Mnemonic.STLXR: hasAtomicStore = true; break;
                case Arm64Mnemonic.UBFX:
                    hasBitMask = true;
                    if (ins.OperandCount >= 2 && ins.GetOperand(1).Kind == Arm64OperandKind.Register
                        && Arm64Lifter.RegKey((Arm64RegisterOperand)ins.GetOperand(1)) == 0)
                    {
                        ubfxFromArgCount++;
                        if (ins.OperandCount >= 4
                            && ins.GetOperand(2).Kind == Arm64OperandKind.Immediate
                            && ins.GetOperand(3).Kind == Arm64OperandKind.Immediate)
                        {
                            var lsb = ((Arm64ImmediateOperand)ins.GetOperand(2)).Value;
                            var width = ((Arm64ImmediateOperand)ins.GetOperand(3)).Value;
                            if ((lsb == 29 && width == 3) || (lsb == 1 && width == 28))
                                hasMetadataTagDecode = true;
                        }
                    }
                    break;
                case Arm64Mnemonic.LSR:
                    hasBitMask = true;
                    if (ins.OperandCount >= 2 && ins.GetOperand(1).Kind == Arm64OperandKind.Register
                        && Arm64Lifter.RegKey((Arm64RegisterOperand)ins.GetOperand(1)) == 0)
                        lsrFromArgCount++;
                    break;
                case Arm64Mnemonic.ORR: hasBitMask = true; break;
                case Arm64Mnemonic.BL or Arm64Mnemonic.BLR: hasCall = true; break;
                case Arm64Mnemonic.CBZ: cbzCount++; break;
                case Arm64Mnemonic.RET: hasRetInBody = true; break;
                case Arm64Mnemonic.LDR when ins.OperandCount >= 2 && ins.GetOperand(0).Kind == Arm64OperandKind.Register
                    && ins.GetOperand(1).Kind == Arm64OperandKind.Memory:
                    var ldrAcc = ((Arm64MemoryOperand)ins.GetOperand(1)).Accessor;
                    if (ldrAcc.BaseRegister.Kind != Arm64RegisterKind.SP)
                    {
                        if (ldrAcc.Immediate == 0) loadsZeroOffset = true;
                        else if (ldrAcc.Immediate == 64 && Arm64Lifter.RegKey((Arm64RegisterOperand)ins.GetOperand(0)) == 1)
                            loadsElemClassToX1 = true;
                    }
                    break;
                case Arm64Mnemonic.LDRB when ins.OperandCount >= 2 && ins.GetOperand(1).Kind == Arm64OperandKind.Memory
                    && ((Arm64MemoryOperand)ins.GetOperand(1)).Accessor.Immediate == 303:
                    checksCctorFlag = true; break;
                case Arm64Mnemonic.STP when ins.OperandCount >= 3 && ins.GetOperand(2).Kind == Arm64OperandKind.Memory
                    && ((Arm64MemoryOperand)ins.GetOperand(2)).Accessor is { BaseRegister.Index: 0, Immediate: 0 }
                    && ins.GetOperand(1).Kind == Arm64OperandKind.Register && ((Arm64RegisterOperand)ins.GetOperand(1)).IsZeroRegister:
                    storesKlassPtr = true; break;
                case Arm64Mnemonic.STR when ins.OperandCount >= 2 && ins.GetOperand(1).Kind == Arm64OperandKind.Memory
                    && ((Arm64MemoryOperand)ins.GetOperand(1)).Accessor is { BaseRegister.Index: 0, Immediate: 0 }:
                    storesKlassPtr = true; break;
                // Allocation variant: descriptor stored at the fresh object
                // header with post-increment past it (str xKlass, [xObj], #16).
                case Arm64Mnemonic.STR when ins.OperandCount >= 3 && ins.GetOperand(1).Kind == Arm64OperandKind.Memory
                    && ((Arm64MemoryOperand)ins.GetOperand(1)).Accessor.BaseRegister.Kind == Arm64RegisterKind.X
                    && ins.GetOperand(0).Kind == Arm64OperandKind.Register
                    && !((Arm64RegisterOperand)ins.GetOperand(0)).IsZeroRegister
                    && ins.GetOperand(2).Kind == Arm64OperandKind.Immediate
                    && ((Arm64ImmediateOperand)ins.GetOperand(2)).Value == 16:
                    storesKlassPostInc = true; break;
                case Arm64Mnemonic.LDRSW when ins.OperandCount >= 2 && ins.GetOperand(1).Kind == Arm64OperandKind.Memory
                    && ((Arm64MemoryOperand)ins.GetOperand(1)).Accessor is { BaseRegister.Kind: Arm64RegisterKind.X } sizeAcc
                    && sizeAcc.Immediate is >= 0x80 and <= 0x140:
                    loadsInstanceSize = true; break;
            }
        }

        if (hasRetInBody && !storesKlassPtr && !hasCall && preRetInsns <= 6
            && IsCompactArm64ClassInitStub(body))
            return Arm64HelperKind.ClassInit;
        if (hasMetadataTagDecode)
            return Arm64HelperKind.ClassInit;
        if (hasAtomicLoad && hasAtomicStore && hasBitMask && !hasCall)
            return Arm64HelperKind.WriteBarrier;
        // MSVC Windows ARM64 & Unity 6000 Android ARM64 card-table mark (il2cpp_gc_wbarrier_generic_internal): ubfx/lsr slices on x0.
        if ((ubfxFromArgCount >= 2 || (ubfxFromArgCount >= 1 && lsrFromArgCount >= 1)) && hasBitMask && !checksCctorFlag && !storesKlassPtr)
            return Arm64HelperKind.WriteBarrier;
        if (loadsZeroOffset && loadsElemClassToX1 && cbzCount >= 2 && hasCall && hasRetInBody && !checksCctorFlag && !storesKlassPtr)
            return Arm64HelperKind.ArrayCheck;
        if (checksCctorFlag && hasAtomicLoad)
            return Arm64HelperKind.ClassInit;
        if (storesKlassPtr && hasCall && !checksCctorFlag)
            return Arm64HelperKind.ObjectNew;
        if (storesKlassPostInc && loadsInstanceSize && hasCall && hasRetInBody && !checksCctorFlag)
            return Arm64HelperKind.ObjectNew;
        if (hasRetInBody && !storesKlassPtr && !checksCctorFlag && !hasAtomicLoad && !hasMetadataTagDecode
            && preRetInsns <= 48 && fsubSingle == 3 && fmulSingle + fmaddSingle == 3 && faddSingle + fmaddSingle == 2 && hasFsqrtSingle)
            return Arm64HelperKind.Vector3Distance;
        if (hasRetInBody && hasCall && hasFcvtStoD && hasFcmp && fcvtzsCount >= 2 && hasTst1 && hasFcsel && hasFrintm
            && !storesKlassPtr && !checksCctorFlag)
            return Arm64HelperKind.MathfRoundToInt;
        return Arm64HelperKind.Unknown;
    }

    internal static bool IsCompactArm64ClassInitStub(ReadOnlySpan<byte> body)
    {
        if (body.Length < 16) return false;
        var i0 = Arm64Instruction.Decode(BinaryPrimitives.ReadUInt32LittleEndian(body[..4]));
        var i1 = Arm64Instruction.Decode(BinaryPrimitives.ReadUInt32LittleEndian(body[4..8]));
        var i2 = Arm64Instruction.Decode(BinaryPrimitives.ReadUInt32LittleEndian(body[8..12]));
        var i3 = Arm64Instruction.Decode(BinaryPrimitives.ReadUInt32LittleEndian(body[12..16]));
        if (i0.Id == Arm64InstructionId.Invalid || i1.Id == Arm64InstructionId.Invalid
            || i2.Id == Arm64InstructionId.Invalid || i3.Id == Arm64InstructionId.Invalid)
            return false;
        if (i0.Mnemonic != Arm64Mnemonic.LDR || i0.OperandCount < 2
            || i0.GetOperand(0).Kind != Arm64OperandKind.Register
            || ((Arm64RegisterOperand)i0.GetOperand(0)).Value.Kind != Arm64RegisterKind.W
            || i0.GetOperand(1).Kind != Arm64OperandKind.Memory)
            return false;
        var acc = ((Arm64MemoryOperand)i0.GetOperand(1)).Accessor;
        if (acc.BaseRegister.Kind != Arm64RegisterKind.X || acc.BaseRegister.Index != 0)
            return false;
        if (acc.Immediate is not (0xD8 or 0xDC or 0xE0 or 0xE4 or 0x12C or 0x12F or 0x130 or 0x134))
            return false;
        return i1.Mnemonic == Arm64Mnemonic.CBNZ
            && i2.Mnemonic == Arm64Mnemonic.B
            && i3.Mnemonic == Arm64Mnemonic.RET;
    }

    internal static string HeadShape(Binary.VirtualReader reader, ulong va)
    {
        var s = reader.Slice(va, 24);
        var parts = new List<string>();
        for (var off = 0; off + 4 <= s.Length && parts.Count < 4; off += 4)
        {
            var ins = Arm64Instruction.Decode(BinaryPrimitives.ReadUInt32LittleEndian(s.Slice(off, 4)));
            if (ins.Id == Arm64InstructionId.Invalid) { parts.Add("invalid"); break; }
            var m = ins.Mnemonic;
            if (m is Arm64Mnemonic.BTI or Arm64Mnemonic.PACIASP or Arm64Mnemonic.HINT or Arm64Mnemonic.NOP) continue;
            if (m == Arm64Mnemonic.ADD && ins.OperandCount >= 3
                && ins.GetOperand(0).Kind == Arm64OperandKind.Register && ins.GetOperand(1).Kind == Arm64OperandKind.Register
                && Arm64Lifter.RegKey((Arm64RegisterOperand)ins.GetOperand(0)) == 0
                && Arm64Lifter.RegKey((Arm64RegisterOperand)ins.GetOperand(1)) == 0
                && ins.GetOperand(2).Kind == Arm64OperandKind.Immediate)
                parts.Add($"addx0#{((Arm64ImmediateOperand)ins.GetOperand(2)).Value}");
            else if (m == Arm64Mnemonic.B && ins.OperandCount == 1) { parts.Add("b"); break; }
            else if (m == Arm64Mnemonic.BR) { parts.Add("br"); break; }
            else if (m == Arm64Mnemonic.RET) { parts.Add("ret"); break; }
            else parts.Add(m.ToString().ToLowerInvariant());
        }
        return parts.Count == 0 ? "empty" : string.Join("+", parts);
    }

    private static int FindStaticMethodIndex(MetadataModel md, string typeFullName, string methodName, int paramCount)
    {
        foreach (var t in md.Types)
        {
            if (t.FullName != typeFullName) continue;
            foreach (var m in t.Methods)
                if (m.Name == methodName && m.ParameterTypeIndices.Count == paramCount)
                    return m.Index;
        }
        return -1;
    }

    private static ulong FollowBThunks(Binary.VirtualReader reader, ulong va)
    {
        for (var hop = 0; hop < 4; hop++)
        {
            var s = reader.Slice(va, 20);
            if (s.Length < 4) break;
            var followed = false;
            for (var off = 0; off + 4 <= Math.Min(16, s.Length); off += 4)
            {
                var ins = Arm64Instruction.Decode(BinaryPrimitives.ReadUInt32LittleEndian(s.Slice(off, 4)));
                if (ins.Mnemonic is Arm64Mnemonic.MOV or Arm64Mnemonic.BTI or Arm64Mnemonic.HINT or Arm64Mnemonic.NOP) continue;
                if (ins.Mnemonic == Arm64Mnemonic.B && ins.OperandCount == 1 && ins.GetOperand(0).Kind == Arm64OperandKind.Label)
                {
                    va = Arm64Lifter.BranchTarget(va + (ulong)off, ins, 0);
                    followed = true;
                }
                break;
            }
            if (!followed) break;
        }
        return va;
    }

    private Expr? BuildArm64Math(string name)
    {
        if (!Runtime.CrtMath.IsKnown(name)) return null;
        var args = Runtime.CrtMath.ArgCount(name);
        var single = name.EndsWith('f');
        var list = new Expr[args];
        for (var i = 0; i < args; i++) list[i] = single ? new ConvExpr(GetRegRaw(32 + i), _f.Double) : GetRegRaw(32 + i);
        var call = Runtime.CrtMath.BuildFromDoubleArgs(name, list, _f);
        return call is null ? null : single ? new ConvExpr(call, _f.Single) : call;
    }

}
