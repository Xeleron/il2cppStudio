using System.Buffers.Binary;
using Iced.Intel;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Disassembly;

namespace Il2CppStudio.Core.Lifting.Runtime;

public sealed partial class RuntimeHelperMap
{
    private static readonly byte[] Win64InternalCallResolver = Convert.FromHexString(
        "48895C2408488974241848897C2420554154415541564157488D6C24C94881EC90000000"
        + "488BD933C00F57C00F11450F4889451F4889452749C7C0FFFFFFFF9049FFC04238040175F7"
        + "488BD3488D4D0FE8000000004C8D450F488D55D7E8000000004C8B3D00000000"
        + "4C8B6D27488B7D0F488B75E7807E19007550");

    internal static bool IsWin64InternalCallResolver(ReadOnlySpan<byte> code)
    {
        // The resolver builds a native string from RCX and searches its internal-call table.
        // The two relative callees and the tree sentinel address vary across builds.
        var pattern = Win64InternalCallResolver.AsSpan();
        return code.Length >= pattern.Length
            && code[..0x51].SequenceEqual(pattern[..0x51])
            && code[0x55..0x5E].SequenceEqual(pattern[0x55..0x5E])
            && code[0x62..0x65].SequenceEqual(pattern[0x62..0x65])
            && code[0x69..pattern.Length].SequenceEqual(pattern[0x69..]);
    }

    /// <summary>
    /// Class-init gate: <c>cmp dword [rcx+disp],0; je &lt;class-init&gt;; ret</c> — the fast path
    /// returns when the klass initialised flag is set and branches to the anchored class-init
    /// implementation otherwise. The branch target must itself be proven class-init (anchor
    /// adjacency), so an unrelated flag gate is not classified. The flag offset is a parameter
    /// of the shape, not part of its identity.
    /// </summary>
    internal static bool IsClassInitGate(IReadOnlyList<Instruction> fn, Func<ulong, bool> isClassInitTarget)
    {
        var i = 0;
        if (i < fn.Count && fn[i].Mnemonic is Mnemonic.Sub or Mnemonic.Add && fn[i].Op0Register == Register.RSP) i++;
        if (i + 2 >= fn.Count) return false;
        var cmp = fn[i];
        if (cmp.Mnemonic != Mnemonic.Cmp || cmp.Op0Kind != OpKind.Memory
            || cmp.MemoryBase != Register.RCX || cmp.MemoryIndex != Register.None
            || cmp.MemorySize.GetSize() != 4
            || cmp.Op1Kind is not (OpKind.Immediate8 or OpKind.Immediate8to32 or OpKind.Immediate32) || cmp.GetImmediate(1) != 0)
            return false;
        var je = fn[i + 1];
        if (je.Mnemonic != Mnemonic.Je || je.Op0Kind is not (OpKind.NearBranch64 or OpKind.NearBranch32))
            return false;
        var j = i + 2;
        if (j < fn.Count && fn[j].Mnemonic is Mnemonic.Add or Mnemonic.Sub && fn[j].Op0Register == Register.RSP) j++;
        if (j >= fn.Count || fn[j].Mnemonic != Mnemonic.Ret) return false;
        return isClassInitTarget(je.NearBranchTarget);
    }

    /// <summary>
    /// Win64 null-check gate: the body tests its first argument, traps only on null, and returns otherwise,
    /// leaving the checked value in place. The trap target must itself be a no-return body in this build
    /// (follow a direct call there and require <see cref="NeverReturns"/>), so an unrelated conditional-return
    /// helper whose failure path returns normally is not classified.
    /// </summary>
    internal static bool IsWin64NullCheckGate(X64Disassembler disasm, ulong va, RuntimeHelperMap map) =>
        IsNullCheckGate(disasm, va, map, NativeAbi.Win64);

    internal static bool IsNullCheckGate(X64Disassembler disasm, ulong va, RuntimeHelperMap map, NativeAbi abi)
    {
        var fn = disasm.Disassemble(va, 0x40).Instructions;
        var arg0 = abi == NativeAbi.SysV ? Register.RDI : Register.RCX;
        return IsNullCheckGateInstructions(fn, target => NeverReturns(disasm, target) || map.KindOf(target) is RuntimeHelperKind.ThrowHelper or RuntimeHelperKind.Raise, arg0);
    }

    internal static bool IsWin64NullCheckGateInstructions(IReadOnlyList<Instruction> fn, Func<ulong, bool> trapNeverReturns) =>
        IsNullCheckGateInstructions(fn, trapNeverReturns, Register.RCX);

    internal static bool IsNullCheckGateInstructions(IReadOnlyList<Instruction> fn, Func<ulong, bool> trapNeverReturns, Register arg0)
    {
        // Optional stack adjustment, then `test arg0, arg0` / `je <trap>` / optional stack restore / `ret`,
        // with the trap block right after the ret: `call <noreturn>; int3`.
        var i = 0;
        if (i < fn.Count && fn[i].Mnemonic is Mnemonic.Sub or Mnemonic.Add && fn[i].Op0Register == Register.RSP) i++;
        if (i >= fn.Count || fn[i] is not { Mnemonic: Mnemonic.Test, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }
            || fn[i].Op0Register != arg0 || fn[i].Op1Register != arg0) return false;
        i++;
        if (i >= fn.Count || fn[i].Mnemonic != Mnemonic.Je
            || fn[i].Op0Kind is not (OpKind.NearBranch64 or OpKind.NearBranch32)) return false;
        var trapVa = fn[i].NearBranchTarget;
        i++;
        if (i < fn.Count && fn[i].Mnemonic is Mnemonic.Add or Mnemonic.Sub && fn[i].Op0Register == Register.RSP) i++;
        if (i >= fn.Count || fn[i].Mnemonic != Mnemonic.Ret) return false;
        i++;
        if (trapVa != (i < fn.Count ? fn[i].IP : 0)) return false;
        if (i >= fn.Count || fn[i].Mnemonic != Mnemonic.Call
            || fn[i].Op0Kind is not (OpKind.NearBranch64 or OpKind.NearBranch32)) return false;
        return trapNeverReturns(fn[i].NearBranchTarget);
    }

    /// <summary>Full memory barrier body: <c>lock or dword [rsp],0; ret</c> and nothing else.</summary>
    internal static bool IsMemoryBarrierInstructions(IReadOnlyList<Instruction> fn)
    {
        if (fn.Count < 2) return false;
        var or = fn[0];
        return or.Mnemonic == Mnemonic.Or && or.HasLockPrefix
            && or.Op0Kind == OpKind.Memory && or.MemoryBase == Register.RSP
            && or.MemoryIndex == Register.None && or.MemoryDisplacement64 == 0
            && or.MemorySize.GetSize() == 4
            && or.Op1Kind is OpKind.Immediate8 or OpKind.Immediate8to32 or OpKind.Immediate32
            && or.GetImmediate(1) == 0
            && fn[1].Mnemonic is Mnemonic.Ret or Mnemonic.Retf;
    }

    /// <summary>
    /// Null-returning wrapper: <c>test rcx,rcx; jne &lt;impl&gt;; xor eax,eax; ret</c> with the
    /// impl block tail-jumping to a proven target, or the mirrored
    /// <c>test rcx,rcx; je &lt;null-ret&gt;; jmp &lt;impl&gt;</c>. The body proves null-in/null-out;
    /// the tail target must itself be proven, so an unrelated conditional wrapper declines.
    /// </summary>
    internal static bool IsNullWrapperInstructions(IReadOnlyList<Instruction> fn, Func<ulong, bool> isProvenTarget)
    {
        if (fn.Count < 4) return false;
        if (fn[0] is not { Mnemonic: Mnemonic.Test, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }
            || fn[0].Op0Register != Register.RCX || fn[0].Op1Register != Register.RCX) return false;
        bool IsNullRet(int k) => k + 1 < fn.Count
            && fn[k].Mnemonic == Mnemonic.Xor && fn[k].Op0Register == Register.EAX
            && fn[k].Op1Register == Register.EAX
            && fn[k + 1].Mnemonic is Mnemonic.Ret or Mnemonic.Retf;
        bool IsTailToProven(int k) => k < fn.Count
            && fn[k].Mnemonic == Mnemonic.Jmp
            && fn[k].Op0Kind is OpKind.NearBranch64 or OpKind.NearBranch32
            && isProvenTarget(fn[k].NearBranchTarget);
        // test; jne impl; xor eax,eax; ret; impl: jmp proven
        if (fn[1].Mnemonic == Mnemonic.Jne && fn[1].Op0Kind is OpKind.NearBranch64 or OpKind.NearBranch32
            && IsNullRet(2))
        {
            var implVa = fn[1].NearBranchTarget;
            var k = fn.ToList().FindIndex(ins => ins.IP == implVa);
            return k >= 0 && IsTailToProven(k);
        }
        // test; je null-ret; jmp proven; null-ret: xor eax,eax; ret
        if (fn[1].Mnemonic == Mnemonic.Je && fn[1].Op0Kind is OpKind.NearBranch64 or OpKind.NearBranch32
            && IsTailToProven(2))
        {
            var nullVa = fn[1].NearBranchTarget;
            var k = fn.ToList().FindIndex(ins => ins.IP == nullVa);
            return k >= 0 && IsNullRet(k);
        }
        return false;
    }

    /// <summary>
    /// Byte-broadcast prologue of a memset implementation: the fill byte in DL is
    /// zero-extended and replicated (movzx + 0x0101… multiply or equivalent) before
    /// the vector stores. A managed clear-style method with the same call-site shape
    /// reads an object/array header instead and never broadcasts DL, so this body
    /// fact vetoes it.
    /// </summary>
    internal static bool IsMemsetBroadcastBody(IReadOnlyList<Instruction> fn)
    {
        var broadcast = false;
        foreach (var ins in fn.Take(16))
        {
            if (ins.Mnemonic == Mnemonic.Movzx && ins.Op1Kind == OpKind.Register
                && ins.Op1Register == Register.DL)
                broadcast = true;
            if (ins.Mnemonic == Mnemonic.Mov && ins.Op1Kind == OpKind.Immediate64
                && ins.GetImmediate(1) == 0x0101010101010101UL)
                broadcast = true;
            // Reading a klass/array header through the destination contradicts memset.
            if (ins.Op1Kind == OpKind.Memory && ins.MemoryBase == Register.RCX
                && ins.MemoryIndex == Register.None && ins.MemoryDisplacement64 is 0 or 0x18)
                return false;
        }
        return broadcast;
    }

    internal static bool IsWin64MemZeroThunk(VirtualReader reader, ulong thunkVa, ulong implVa)
    {
        if (!TryGetWin64MemZeroDirectTarget(reader.SliceMemory(thunkVa, 10).Span, thunkVa, out var directTarget))
            return false;
        if (directTarget != implVa && RuntimeHelperAnchors.ResolveImplementation(reader, directTarget) != implVa)
            return false;
        return IsWin64MemZeroTarget(reader.SliceMemory(implVa, 0x27).Span);
    }

    internal static bool IsWin64MemZeroThunk(ReadOnlySpan<byte> thunk, ReadOnlySpan<byte> target, ulong thunkVa, ulong targetVa) =>
        TryGetWin64MemZeroDirectTarget(thunk, thunkVa, out var directTarget)
        && directTarget == targetVa
        && IsWin64MemZeroTarget(target);

    private static bool TryGetWin64MemZeroDirectTarget(ReadOnlySpan<byte> thunk, ulong thunkVa, out ulong directTarget)
    {
        ReadOnlySpan<byte> wrapper = [0x4C, 0x8B, 0xC2, 0x33, 0xD2, 0xE9];
        if (thunk.Length >= 10 && thunk.StartsWith(wrapper))
        {
            directTarget = unchecked((ulong)((long)thunkVa + 10 + BinaryPrimitives.ReadInt32LittleEndian(thunk[6..])));
            return true;
        }
        directTarget = 0;
        return false;
    }

    private static bool IsWin64MemZeroTarget(ReadOnlySpan<byte> target)
    {
        ReadOnlySpan<byte> destination = [0x48, 0x8B, 0xC1, 0x4C, 0x8B, 0xC9, 0x4C, 0x8D, 0x15];
        ReadOnlySpan<byte> broadcast = [0x0F, 0xB6, 0xD2, 0x49, 0xBB, 1, 1, 1, 1, 1, 1, 1, 1,
            0x4C, 0x0F, 0xAF, 0xDA, 0x66, 0x49, 0x0F, 0x6E, 0xC3, 0x49, 0x83, 0xF8, 0x0F];
        return target.StartsWith(destination) && target.Length >= 13 && target[13..].StartsWith(broadcast);
    }

    // The allocation paths use the class's instance size, initialize its object header,
    // and join at the return of the new object. Only relative call and global operands vary.
    private static readonly byte[] Win64ObjectAllocation = Convert.FromHexString(
        "48895C2418574883EC30488BD9E80000000048837B6000740DF68335010000087404488B5B40F68335010000208B8BF8"
        + "000000755D33D2E80000000033D2488BF8488918488D48104889500881BBF800000080000000448B83F80000007328"
        + "4903C04C8BC04C2BC14983C00749C1E803483BC84C0F47C24D85C0743A49C1E003E800000000EB2F4983C0F0"
        + "E800000000EB2448837B0800740D488BD3E800000000488BF8EB18BA01000000E800000000488BF8488918"
        + "F048FF0500000000F6833601000002741E488D442440488BCF4C8D4C24484889442420488D1500000000"
        + "E800000000F6050000000080740B488BD3488BCFE800000000488BCBE800000000488B5C2450488BC74883C4305FC3");

    internal static bool IsWin64ObjectAllocation(ReadOnlySpan<byte> code)
    {
        if (code.Length < Win64ObjectAllocation.Length) return false;
        ReadOnlySpan<int> displacements = [0xE, 0x38, 0x81, 0x8C, 0x9D, 0xAC, 0xBA, 0xDC, 0xE1, 0xE7, 0xF5, 0xFD];
        var start = 0;
        foreach (var displacement in displacements)
        {
            if (!code[start..displacement].SequenceEqual(Win64ObjectAllocation.AsSpan(start, displacement - start)))
                return false;
            start = displacement + sizeof(int);
        }
        return code[start..Win64ObjectAllocation.Length].SequenceEqual(Win64ObjectAllocation.AsSpan(start));
    }

    internal static bool IsInterfaceInvokeDataLookup(ReadOnlySpan<byte> code)
    {
        // (object, interface, uint16 slot). Both successful paths leave the invoke-data
        // pointer in RAX. The fallback reads its MethodInfo for class initialization.
        // Match the whole wrapper, with only the four relative call operands variable.
        ReadOnlySpan<byte> classLookup = [
            0x48, 0x89, 0x5C, 0x24, 8, 0x48, 0x89, 0x6C, 0x24, 0x10, 0x48, 0x89, 0x74, 0x24, 0x18,
            0x57, 0x48, 0x83, 0xEC, 0x20, 0x48, 0x8B, 0x39, 0x48, 0x8B, 0xD9, 0x48, 0x8B, 0xCF,
            0x41, 0x0F, 0xB7, 0xF0, 0x48, 0x8B, 0xEA, 0xE8];
        ReadOnlySpan<byte> objectLookup = [
            0x48, 0x85, 0xC0, 0x75, 0x36, 0xF6, 0x87, 0x36, 1, 0, 0, 0x10, 0x74, 0x42,
            0x48, 0x39, 0x43, 0x10, 0x74, 0x3C, 0x44, 0x0F, 0xB7, 0xC6, 0x48, 0x8B, 0xD5, 0x48, 0x8B, 0xCB, 0xE8];
        ReadOnlySpan<byte> initializeClass = [
            0x48, 0x8B, 0xD8, 0x48, 0x85, 0xC0, 0x74, 0x25, 0x48, 0x8B, 0x48, 8, 0x48, 0x8B, 0x49, 0x20, 0xE8];
        ReadOnlySpan<byte> returnOrThrow = [
            0x48, 0x8B, 0xC3, 0x48, 0x8B, 0x5C, 0x24, 0x30, 0x48, 0x8B, 0x6C, 0x24, 0x38, 0x48, 0x8B,
            0x74, 0x24, 0x40, 0x48, 0x83, 0xC4, 0x20, 0x5F, 0xC3, 0x44, 0x0F, 0xB7, 0xC6, 0x48, 0x8B,
            0xD5, 0x48, 0x8B, 0xCF, 0xE8];

        var objectOffset = classLookup.Length + sizeof(int);
        var initOffset = objectOffset + objectLookup.Length + sizeof(int);
        var returnOffset = initOffset + initializeClass.Length + sizeof(int);
        var trapOffset = returnOffset + returnOrThrow.Length + sizeof(int);
        return code.Length > trapOffset && code.StartsWith(classLookup)
            && code[objectOffset..].StartsWith(objectLookup)
            && code[initOffset..].StartsWith(initializeClass)
            && code[returnOffset..].StartsWith(returnOrThrow)
            && code[trapOffset] == 0xCC;
    }

    internal static bool IsInterfaceMethodInfoLookup(ReadOnlySpan<byte> code)
    {
        // Win64 implementation of (obj, uint16 slot, iface). Match the full body, allowing the two
        // relative call displacements to vary. Returning [invokeData + 8] differs from returning the
        // record itself or its first field (the code pointer).
        ReadOnlySpan<byte> search = [
            0x40, 0x57, 0x48, 0x83, 0xEC, 0x20, 0x4D, 0x8B, 0xD0, 0x0F, 0xB7, 0xFA, 0x4C, 0x8B, 0xD9,
            0x48, 0x85, 0xC9, 0x0F, 0x84, 0x86, 0, 0, 0, 0x48, 0x89, 0x5C, 0x24, 0x30, 0x48, 0x8B, 0x19,
            0x33, 0xC9, 0x44, 0x0F, 0xB7, 0x83, 0x2E, 1, 0, 0, 0x66, 0x41, 0x3B, 0xC8, 0x73, 0x27,
            0x4C, 0x8B, 0x8B, 0xB0, 0, 0, 0, 0x66, 0x0F, 0x1F, 0x84, 0, 0, 0, 0, 0,
            0x0F, 0xB7, 0xD1, 0x8B, 0xC2, 0x48, 0x03, 0xC0, 0x4D, 0x39, 0x14, 0xC1, 0x74, 0x27, 0x66,
            0xFF, 0xC1, 0x66, 0x41, 0x3B, 0xC8, 0x72, 0xE9, 0x44, 0x0F, 0xB7, 0xC7, 0x49, 0x8B, 0xD2,
            0x49, 0x8B, 0xCB, 0xE8];
        ReadOnlySpan<byte> returns = [
            0x48, 0x8B, 0x5C, 0x24, 0x30, 0x48, 0x8B, 0x40, 8, 0x48, 0x83, 0xC4, 0x20, 0x5F, 0xC3,
            0x48, 0x03, 0xD2, 0x0F, 0xB7, 0xC7, 0x41, 0x03, 0x44, 0xD1, 8, 0x48, 0x98, 0x48, 0xC1, 0xE0,
            4, 0x48, 0x05, 0x38, 1, 0, 0, 0x48, 0x03, 0xC3, 0x48, 0x8B, 0x5C, 0x24, 0x30, 0x48, 0x8B,
            0x40, 8, 0x48, 0x83, 0xC4, 0x20, 0x5F, 0xC3, 0xE8];
        var afterSlowCall = search.Length + sizeof(int);
        var trap = afterSlowCall + returns.Length + sizeof(int);
        return code.Length > trap && code.StartsWith(search) && code[afterSlowCall..].StartsWith(returns)
            && code[trap] == 0xCC;
    }

    internal static ulong? ReferenceCompareExchangeBarrier(ReadOnlySpan<byte> code, ulong va)
    {
        // Save R8, seed RAX, execute lock cmpxchg [RCX],RDX, and keep the observed value across the barrier call.
        ReadOnlySpan<byte> before = [0x40, 0x53, 0x48, 0x83, 0xEC, 0x20, 0x49, 0x8B, 0xD8, 0x49, 0x8B, 0xC0,
            0xF0, 0x48, 0x0F, 0xB1, 0x11, 0x48, 0x0F, 0x45, 0xD8, 0xE8];
        ReadOnlySpan<byte> after = [0x48, 0x8B, 0xC3, 0x48, 0x83, 0xC4, 0x20, 0x5B, 0xC3];
        var callEnd = before.Length + sizeof(int);
        if (code.Length < callEnd + after.Length || !code.StartsWith(before) || !code[callEnd..].StartsWith(after))
            return null;
        return unchecked(va + (ulong)callEnd + (ulong)BinaryPrimitives.ReadInt32LittleEndian(code[before.Length..]));
    }

    /// <summary>Whether the discriminating feature agrees at enough sites to classify: at least 80 %
    /// for small samples, and never below a strict majority however many sites are observed. The
    /// per-kind <paramref name="loose"/> value can only raise that floor, not lower it: a feature
    /// seen at a minority of sites is evidence against the classification, not for it, and one
    /// misclassification rewrites every call to the address.</summary>
    internal static bool Agrees(int n, CallSiteStats s, double loose) =>
        s.Sites >= 2 && Ratio(n, s) >= (s.Sites >= 10 ? Math.Max(loose, 0.5) : 0.8);

    private static double Ratio(int n, CallSiteStats s) => s.Sites == 0 ? 0 : (double)n / s.Sites;

}
