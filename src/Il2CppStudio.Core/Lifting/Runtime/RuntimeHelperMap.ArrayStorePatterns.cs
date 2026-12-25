using System.Buffers.Binary;
using Iced.Intel;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Disassembly;

namespace Il2CppStudio.Core.Lifting.Runtime;

public sealed partial class RuntimeHelperMap
{
    private static bool IsArrayElementStore(X64Disassembler disasm, ulong va, int arrayLenOffset, int arrayDataOffset)
    {
        var fn = disasm.Disassemble(va, 0x100).Instructions;
        if (fn.Count is < 5 or > 25) return false;
        var hasBounds = false;
        var hasStore = false;
        var hasRet8 = false;
        foreach (var ins in fn)
        {
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Int3) break;
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Cmp && ins.MemoryBase == Iced.Intel.Register.ECX
                && ins.MemoryIndex == Iced.Intel.Register.None && (long)ins.MemoryDisplacement64 == arrayLenOffset)
                hasBounds = true;
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Mov && ins.Op0Kind == Iced.Intel.OpKind.Memory
                && ins.MemoryBase == Iced.Intel.Register.ECX && ins.MemoryIndexScale == 4
                && (long)ins.MemoryDisplacement64 == arrayDataOffset)
                hasStore = true;
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Ret && ins.OpCount == 1 && ins.GetImmediate(0) == 8)
                hasRet8 = true;
        }
        return hasBounds && hasStore && hasRet8;
    }

    /// <summary>
    /// SysV shape of the reference array-store helper: <c>arr[index] = value</c> in (rcx, edx, r8), bounds-checked
    /// against <c>[rcx+len]</c>. Two barrier shapes occur: the element address formed with
    /// <c>lea base,[rcx+index*8]</c> and the write barrier reached by a tail jump, or the direct
    /// store <c>[rcx+index*8+data]</c> followed by the inline card-marking loop
    /// (<c>lock cmpxchg</c> setting the card bit) and a plain return. CIL's <c>stelem</c> performs
    /// the same store and barrier, so the call has no CIL of its own.
    /// </summary>
    internal static bool IsSysVBoehmWriteBarrier(X64Disassembler disasm, ulong va) =>
        IsSysVBoehmWriteBarrierInstructions(disasm.Disassemble(va, 0x80).Instructions);

    internal static bool IsSysVBoehmWriteBarrierInstructions(IReadOnlyList<Instruction> fn)
    {
        if (fn.Count is < 8 or > 32) return false;
        var hasGuardCmp = false;
        var hasJe = false;
        var hasShr12 = false;
        var hasShr15 = false;
        var hasShr18 = false;
        var hasCardMask = false;
        var hasQwordCardMask = false;
        var hasLockOr = false;
        var hasRet = false;
        foreach (var ins in fn)
        {
            if (ins.Mnemonic == Mnemonic.Int3) break;
            if (ins.Mnemonic == Mnemonic.Call) return false;
            if (ins is { Mnemonic: Mnemonic.Cmp, Op0Kind: OpKind.Memory, MemorySize: MemorySize.UInt32,
                    IsIPRelativeMemoryOperand: true, Op1Kind: OpKind.Immediate8to32 or OpKind.Immediate32 }
                && ins.GetImmediate(1) == 0)
                hasGuardCmp = true;
            else if (hasGuardCmp && ins.Mnemonic == Mnemonic.Je)
                hasJe = true;
            else if (ins.Mnemonic == Mnemonic.Shr && ins.Op1Kind == OpKind.Immediate8 && ins.Immediate8 == 0xC)
                hasShr12 = true;
            else if (ins.Mnemonic == Mnemonic.Shr && ins.Op1Kind == OpKind.Immediate8 && ins.Immediate8 == 0xF)
                hasShr15 = true;
            else if (ins.Mnemonic == Mnemonic.Shr && ins.Op1Kind == OpKind.Immediate8 && ins.Immediate8 == 0x12)
                hasShr18 = true;
            else if (ins.Mnemonic == Mnemonic.And && ins.Op1Kind is OpKind.Immediate32 or OpKind.Immediate8to32 && ins.GetImmediate(1) == 0x3FFF8)
                hasCardMask = true;
            else if (ins.Mnemonic == Mnemonic.And && ins.Op1Kind is OpKind.Immediate32 or OpKind.Immediate8to32 && ins.GetImmediate(1) == 0x7FFF)
                hasQwordCardMask = true;
            else if (ins.HasLockPrefix && ins.Mnemonic == Mnemonic.Or && ins.Op0Kind == OpKind.Memory)
                hasLockOr = true;
            else if (ins.Mnemonic == Mnemonic.Ret)
            {
                hasRet = true;
                break;
            }
        }
        var hasCardIndex = (hasShr15 && hasCardMask) || (hasShr18 && hasQwordCardMask);
        return hasGuardCmp && hasJe && hasShr12 && hasCardIndex && hasLockOr && hasRet;
    }

    private static bool IsArrayElementStoreSysV(X64Disassembler disasm, ulong va, int arrayLenOffset, int arrayDataOffset)
    {
        var fn = disasm.Disassemble(va, 0x100).Instructions;
        if (fn.Count is < 6 or > 32) return false;
        var indexReg = Iced.Intel.Register.None;
        var leaReg = Iced.Intel.Register.None;
        var hasBounds = false;
        var hasStore = false;
        var hasDirectStore = false;
        var hasBarrierTail = false;
        var hasLockCmpxchg = false;
        var hasRet = false;
        foreach (var ins in fn)
        {
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Int3) break;
            if (ins.HasLockPrefix && ins.Mnemonic == Iced.Intel.Mnemonic.Cmpxchg) hasLockCmpxchg = true;
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Ret) hasRet = true;
            if (!hasBounds)
            {
                if (ins.Mnemonic == Iced.Intel.Mnemonic.Cmp
                    && ins.Op0Kind == Iced.Intel.OpKind.Register && ins.Op1Kind == Iced.Intel.OpKind.Memory
                    && ins.MemoryBase.GetFullRegister() == Iced.Intel.Register.RCX
                    && ins.MemoryIndex == Iced.Intel.Register.None
                    && (long)ins.MemoryDisplacement64 == arrayLenOffset)
                {
                    indexReg = ins.Op0Register.GetFullRegister();
                    hasBounds = true;
                }
                continue;
            }
            if (!hasStore && ins.Mnemonic == Iced.Intel.Mnemonic.Mov
                && ins.Op0Kind == Iced.Intel.OpKind.Memory && ins.Op1Kind == Iced.Intel.OpKind.Register
                && ins.Op1Register.GetFullRegister() == Iced.Intel.Register.R8
                && ins.MemoryBase.GetFullRegister() == leaReg && leaReg != Iced.Intel.Register.None
                && ins.MemoryIndex == Iced.Intel.Register.None
                && ((long)ins.MemoryDisplacement64 == 0 || (long)ins.MemoryDisplacement64 == arrayDataOffset))
                hasStore = true;
            if (!hasDirectStore && ins.Mnemonic == Iced.Intel.Mnemonic.Mov
                && ins.Op0Kind == Iced.Intel.OpKind.Memory && ins.Op1Kind == Iced.Intel.OpKind.Register
                && ins.Op1Register.GetFullRegister() == Iced.Intel.Register.R8
                && ins.MemoryBase.GetFullRegister() == Iced.Intel.Register.RCX
                && ins.MemoryIndex.GetFullRegister() == indexReg && ins.MemoryIndexScale == 8
                && (long)ins.MemoryDisplacement64 == arrayDataOffset)
                hasDirectStore = true;
            if (leaReg == Iced.Intel.Register.None)
            {
                if (ins.Mnemonic == Iced.Intel.Mnemonic.Lea
                    && ins.Op0Kind == Iced.Intel.OpKind.Register
                    && ins.MemoryBase.GetFullRegister() == Iced.Intel.Register.RCX
                    && ins.MemoryIndex.GetFullRegister() == indexReg
                    && ins.MemoryIndexScale == 8)
                    leaReg = ins.Op0Register.GetFullRegister();
                continue;
            }
            if (ins.FlowControl == Iced.Intel.FlowControl.UnconditionalBranch)
            {
                hasBarrierTail = true;
                break;
            }
        }
        return hasBounds
            && ((hasStore && hasBarrierTail) || (hasDirectStore && hasLockCmpxchg && hasRet));
    }

    /// <summary>
    /// Win64 bounds-checked array element store <c>arr[index] = value</c> in (rcx, edx, r8) for any element
    /// width (1/2/4/8-byte stores; the element type comes from the array signature at emit time, which
    /// also covers the reference-array write-barrier variant that tail-jumps with a lock-cmpxchg card mark).
    /// Shape: cmp edx,[rcx+len]; jae trap; mov [rcx+index*scale+data], r8{,b,w,d}; ret — or the same store
    /// followed by the inline card-marking loop and a ret.
    /// </summary>
    internal static bool IsWin64ByteArrayStore(VirtualReader reader, ulong va, int arrayLength, int arrayData,
        IReadOnlyDictionary<ulong, string> exports)
    {
        var body = reader.Slice(va, 25);
        if (body is not [0x48, 0x83, 0xEC, 0x28, 0x3B, 0x51, var lengthOffset, 0x73, 0x0A,
            0x44, 0x88, 0x44, 0x0A, var dataOffset, 0x48, 0x83, 0xC4, 0x28, 0xC3, 0xE8, _, _, _, _, 0xCC]
            || lengthOffset != arrayLength || dataOffset != arrayData) return false;

        var trapVa = Rel32(va, body, 20);
        var trap = reader.Slice(trapVa, 10);
        if (!reader.IsExecutable(trapVa) || trap is not [0x48, 0x83, 0xEC, 0x28, 0xE8, _, _, _, _, 0xCC]) return false;
        var raiseVa = Rel32(trapVa, trap, 5);
        var raise = reader.Slice(raiseVa, 20);
        if (!reader.IsExecutable(raiseVa) || raise is not [0x48, 0x83, 0xEC, 0x28, 0xE8, _, _, _, _,
            0x48, 0x8B, 0xC8, 0x33, 0xD2, 0xE8, _, _, _, _, 0xCC]
            || !ReachesExport(Rel32(raiseVa, raise, 15), "il2cpp_raise_exception")) return false;

        var factoryVa = Rel32(raiseVa, raise, 5);
        var factory = reader.Slice(factoryVa, 62);
        if (!reader.IsExecutable(factoryVa) || factory is not [0x40, 0x53, 0x48, 0x83, 0xEC, 0x20,
            0x48, 0x8B, 0x0D, _, _, _, _, 0x4C, 0x8D, 0x05, _, _, _, _, 0x48, 0x8D, 0x15, _, _, _, _,
            0xE8, _, _, _, _, 0x48, 0x8B, 0xC8, 0xE8, _, _, _, _, 0x33, 0xD2,
            0x48, 0x8B, 0xC8, 0x48, 0x8B, 0xD8, 0xE8, _, _, _, _, 0x48, 0x8B, 0xC3, 0x48, 0x83, 0xC4, 0x20, 0x5B, 0xC3]
            || !ReachesExport(Rel32(factoryVa, factory, 28), "il2cpp_class_from_name")
            || !ReachesExport(Rel32(factoryVa, factory, 36), "il2cpp_object_new")
            || !ReachesExport(Rel32(factoryVa, factory, 49), "il2cpp_runtime_object_init_exception")
            || reader.ReadCString(Rel32(factoryVa, factory, 16), 25) != "IndexOutOfRangeException"
            || reader.ReadCString(Rel32(factoryVa, factory, 23), 7) != "System") return false;

        var corlibVa = ExportVa("il2cpp_get_corlib");
        var corlib = reader.Slice(corlibVa, 8);
        return corlibVa != 0 && corlib is [0x48, 0x8B, 0x05, _, _, _, _, 0xC3]
            && Rel32(corlibVa, corlib, 3) == Rel32(factoryVa, factory, 9);

        ulong ExportVa(string name) => exports.FirstOrDefault(entry => entry.Value == name).Key;
        bool ReachesExport(ulong target, string name) => ExportVa(name) is not 0 and var export
            && reader.IsExecutable(target) && (export == target || RuntimeHelperAnchors.ResolveImplementation(reader, export, maxHops: 1) == target);
        static ulong Rel32(ulong address, ReadOnlySpan<byte> code, int offset) =>
            unchecked(address + (ulong)(offset + 4) + (ulong)BinaryPrimitives.ReadInt32LittleEndian(code[offset..]));
    }

    internal static bool IsWin64ArrayElementStoreInstructions(IReadOnlyList<Instruction> fn, int arrayLenOffset, int arrayDataOffset) =>
        IsArrayElementStoreInstructions(fn, arrayLenOffset, arrayDataOffset, NativeAbi.Win64);

    internal static bool IsArrayElementStoreInstructions(IReadOnlyList<Instruction> fn, int arrayLenOffset, int arrayDataOffset, NativeAbi abi)
    {
        if (fn.Count is < 5 or > 32) return false;
        var arg0 = abi == NativeAbi.SysV ? Register.RDI : Register.RCX;
        var arg2 = abi == NativeAbi.SysV ? Register.RDX : Register.R8;
        var indexReg = Register.None;
        var indexAlias = Register.None;
        var hasBounds = false;
        var hasStore = false;
        var hasRet = false;
        foreach (var ins in fn)
        {
            if (ins.Mnemonic == Mnemonic.Int3) break;
            if (ins.Mnemonic == Mnemonic.Ret) hasRet = true;
            if (!hasBounds)
            {
                if (ins.Mnemonic == Mnemonic.Cmp && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Memory
                    && ins.MemoryBase.GetFullRegister() == arg0 && ins.MemoryIndex == Register.None
                    && (long)ins.MemoryDisplacement64 == arrayLenOffset)
                {
                    indexReg = ins.Op0Register.GetFullRegister();
                    indexAlias = indexReg;
                    hasBounds = true;
                }
                continue;
            }
            if (ins.Mnemonic is Mnemonic.Movsxd or Mnemonic.Movzx or Mnemonic.Mov
                && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register
                && ins.Op1Register.GetFullRegister() == indexReg && ins.Op0Register.IsGPR())
            {
                indexAlias = ins.Op0Register.GetFullRegister();
                continue;
            }
            if (!hasStore && ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == OpKind.Memory && ins.Op1Kind == OpKind.Register
                && ins.Op1Register.GetFullRegister() == arg2
                && ((ins.MemoryBase.GetFullRegister() == arg0 && (ins.MemoryIndex.GetFullRegister() == indexReg || ins.MemoryIndex.GetFullRegister() == indexAlias))
                    || ((ins.MemoryBase.GetFullRegister() == indexReg || ins.MemoryBase.GetFullRegister() == indexAlias) && ins.MemoryIndex.GetFullRegister() == arg0))
                && (long)ins.MemoryDisplacement64 == arrayDataOffset
                && ins.MemoryIndexScale is 1 or 2 or 4 or 8)
                hasStore = true;
        }
        return hasBounds && hasStore && hasRet;
    }

    internal static bool IsWin64Array2DElementLoadInstructions(IReadOnlyList<Instruction> fn, int arrayDataOffset) =>
        MatchArray2DElement(fn, arrayDataOffset, isStore: false, NativeAbi.Win64);

    internal static bool IsWin64Array2DElementStoreInstructions(IReadOnlyList<Instruction> fn, int arrayDataOffset) =>
        MatchArray2DElement(fn, arrayDataOffset, isStore: true, NativeAbi.Win64);

    internal static bool IsArray2DElementLoadInstructions(IReadOnlyList<Instruction> fn, int arrayDataOffset, NativeAbi abi) =>
        MatchArray2DElement(fn, arrayDataOffset, isStore: false, abi);

    internal static bool IsArray2DElementStoreInstructions(IReadOnlyList<Instruction> fn, int arrayDataOffset, NativeAbi abi) =>
        MatchArray2DElement(fn, arrayDataOffset, isStore: true, abi);

    private static bool MatchArray2DElement(IReadOnlyList<Instruction> fn, int arrayDataOffset, bool isStore, NativeAbi abi)
    {
        fn = UpToFirstRet(fn);
        var maxCount = isStore ? 48 : 20;
        if (fn.Count < 8 || fn.Count > maxCount) return false;
        var arg0 = abi == NativeAbi.SysV ? Register.RDI : Register.RCX;
        var arg1 = abi == NativeAbi.SysV ? Register.RSI : Register.RDX;
        var arg2 = abi == NativeAbi.SysV ? Register.RDX : Register.R8;
        var arg3 = abi == NativeAbi.SysV ? Register.RCX : Register.R9;
        var boundsReg = Register.None;
        var len1Reg = Register.None;
        var idxReg = Register.None;
        var step = 0; // 0: bounds load, 1: cmp dim0, 2: jae, 3: len1 load, 4: cmp dim1, 5: jae, 6: imul, 7: add/lea, 8: load/store, 9: ret
        foreach (var ins in fn)
        {
            if (ins.Mnemonic == Mnemonic.Int3) break;
            if (ins.Mnemonic == Mnemonic.Ret && step == 9) return true;
            switch (step)
            {
                case 0:
                    if (ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Memory
                        && ins.MemoryBase.GetFullRegister() == arg0 && ins.MemoryIndex == Register.None
                        && (long)ins.MemoryDisplacement64 == 0x10)
                    {
                        boundsReg = ins.Op0Register.GetFullRegister();
                        step = 1;
                    }
                    break;
                case 1:
                    if (ins.Mnemonic == Mnemonic.Cmp && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Memory
                        && ins.Op0Register.GetFullRegister() == arg1
                        && ins.MemoryBase.GetFullRegister() == boundsReg && ins.MemoryIndex == Register.None
                        && (long)ins.MemoryDisplacement64 == 0)
                        step = 2;
                    else return false;
                    break;
                case 2:
                    if (ins.Mnemonic == Mnemonic.Jae) step = 3;
                    else return false;
                    break;
                case 3:
                    if (ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Memory
                        && ins.MemoryBase.GetFullRegister() == boundsReg && ins.MemoryIndex == Register.None
                        && (long)ins.MemoryDisplacement64 == 0x10)
                    {
                        len1Reg = ins.Op0Register.GetFullRegister();
                        step = 4;
                    }
                    else return false;
                    break;
                case 4:
                    if (ins.Mnemonic == Mnemonic.Cmp && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register
                        && ins.Op0Register.GetFullRegister() == arg2
                        && ins.Op1Register.GetFullRegister() == len1Reg)
                        step = 5;
                    else return false;
                    break;
                case 5:
                    if (ins.Mnemonic == Mnemonic.Jae) step = 6;
                    else return false;
                    break;
                case 6:
                    if (ins.Mnemonic == Mnemonic.Imul && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register)
                    {
                        var r0 = ins.Op0Register.GetFullRegister();
                        var r1 = ins.Op1Register.GetFullRegister();
                        if ((r0 == len1Reg && r1 == arg1) || (r0 == arg1 && r1 == len1Reg))
                        {
                            idxReg = r0;
                            step = 7;
                        }
                        else return false;
                    }
                    else return false;
                    break;
                case 7:
                    if (ins.Mnemonic == Mnemonic.Add && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register
                        && ins.Op0Register.GetFullRegister() == idxReg && ins.Op1Register.GetFullRegister() == arg2)
                        step = 8;
                    else if (ins.Mnemonic == Mnemonic.Lea && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Memory
                        && ins.MemoryDisplacement64 == 0
                        && ((ins.MemoryBase.GetFullRegister() == idxReg && ins.MemoryIndex.GetFullRegister() == arg2)
                            || (ins.MemoryBase.GetFullRegister() == arg2 && ins.MemoryIndex.GetFullRegister() == idxReg))
                        && ins.MemoryIndexScale == 1)
                    {
                        idxReg = ins.Op0Register.GetFullRegister();
                        step = 8;
                    }
                    else if (isStore && ins.Mnemonic == Mnemonic.Cmp && ins.IsIPRelativeMemoryOperand)
                        continue; // optional GC write-barrier flag check interleaved before lea
                    else return false;
                    break;
                case 8:
                    if (!isStore && ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Memory
                        && ins.Op0Register.GetFullRegister() == Register.RAX
                        && ins.MemoryBase.GetFullRegister() == arg0 && ins.MemoryIndex.GetFullRegister() == idxReg
                        && ins.MemoryIndexScale == 8 && (long)ins.MemoryDisplacement64 == arrayDataOffset)
                        step = 9;
                    else if (isStore && ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == OpKind.Memory && ins.Op1Kind == OpKind.Register
                        && ins.Op1Register.GetFullRegister() == arg3
                        && ins.MemoryBase.GetFullRegister() == arg0 && ins.MemoryIndex.GetFullRegister() == idxReg
                        && ins.MemoryIndexScale == 8 && (long)ins.MemoryDisplacement64 == arrayDataOffset)
                        step = 9;
                    else return false;
                    break;
            }
        }
        return false;
    }

    /// <summary>Instructions up to and including the first ret/int3 — the disassembler keeps alignment
    /// padding (int3 runs) after a tiny helper's ret, which exact-shape checks must ignore.</summary>
    private static IReadOnlyList<Instruction> UpToFirstRet(IReadOnlyList<Instruction> fn)
    {
        for (var k = 0; k < fn.Count; k++)
            if (fn[k].Mnemonic is Mnemonic.Ret or Mnemonic.Retf or Mnemonic.Int3)
                return fn.Take(k + 1).ToArray();
        return fn;
    }

}
