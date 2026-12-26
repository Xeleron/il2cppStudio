using System.Buffers.Binary;
using Iced.Intel;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Disassembly;

namespace Il2CppStudio.Core.Lifting.Runtime;

public sealed partial class RuntimeHelperMap
{
    /// <summary><c>mov rax,[arg0+staticFieldsOffset]; ret</c> — returns the klass's static-fields block.</summary>
    internal static bool IsStaticFieldsLoadInstructions(IReadOnlyList<Instruction> fn, int staticFieldsOffset, NativeAbi abi = NativeAbi.Win64)
    {
        fn = UpToFirstRet(fn);
        if (fn.Count != 2) return false;
        var arg0 = abi == NativeAbi.SysV ? Register.RDI : Register.RCX;
        var load = fn[0];
        return load.Mnemonic == Mnemonic.Mov && load.Op0Register == Register.RAX && load.Op1Kind == OpKind.Memory
            && load.MemoryBase == arg0 && load.MemoryIndex == Register.None
            && (long)load.MemoryDisplacement64 == staticFieldsOffset
            && fn[1].Mnemonic is Mnemonic.Ret or Mnemonic.Retf;
    }

    /// <summary><c>lea eax,[arg0+arg1]; ret</c> — 32-bit add thunk of the first two integer args.</summary>
    internal static bool IsCheckedAddInstructions(IReadOnlyList<Instruction> fn, NativeAbi abi = NativeAbi.Win64)
    {
        fn = UpToFirstRet(fn);
        if (fn.Count != 2) return false;
        var arg0 = abi == NativeAbi.SysV ? Register.RDI : Register.RCX;
        var arg1 = abi == NativeAbi.SysV ? Register.RSI : Register.RDX;
        var lea = fn[0];
        return lea.Mnemonic == Mnemonic.Lea && lea.Op0Register == Register.EAX && lea.Op1Kind == OpKind.Memory
            && ((lea.MemoryBase == arg0 && lea.MemoryIndex == arg1)
                || (abi == NativeAbi.SysV && lea.MemoryBase == arg1 && lea.MemoryIndex == arg0))
            && lea.MemoryIndexScale == 1
            && lea.MemoryDisplacement64 == 0
            && fn[1].Mnemonic is Mnemonic.Ret or Mnemonic.Retf;
    }

    /// <summary><c>sub arg0,arg1; mov rax,arg0; ret</c> — subtract thunk of the first two integer
    /// args, at the width both instructions agree on (4 or 8 bytes). Any other width pairing,
    /// operand order or extra instruction declines.</summary>
    internal static bool IsCheckedSubtractInstructions(IReadOnlyList<Instruction> fn, NativeAbi abi, out int width)
    {
        width = 0;
        fn = UpToFirstRet(fn);
        if (fn.Count != 3) return false;
        var arg0 = abi == NativeAbi.SysV ? Register.RDI : Register.RCX;
        var arg1 = abi == NativeAbi.SysV ? Register.RSI : Register.RDX;
        var sub = fn[0];
        if (sub.Mnemonic != Mnemonic.Sub || sub.Op0Kind != OpKind.Register || sub.Op1Kind != OpKind.Register
            || sub.Op0Register.GetFullRegister() != arg0 || sub.Op1Register.GetFullRegister() != arg1)
            return false;
        var mov = fn[1];
        if (mov.Mnemonic != Mnemonic.Mov || mov.Op0Kind != OpKind.Register || mov.Op1Kind != OpKind.Register
            || mov.Op0Register.GetFullRegister() != Register.RAX
            || mov.Op1Register.GetFullRegister() != arg0
            || mov.Op0Register.GetSize() != sub.Op0Register.GetSize()
            || mov.Op1Register.GetSize() != sub.Op0Register.GetSize())
            return false;
        width = sub.Op0Register.GetSize();
        return width is 4 or 8 && fn[2].Mnemonic is Mnemonic.Ret or Mnemonic.Retf;
    }

    /// <summary>
    /// Exact Win64 integer <c>Interlocked</c> accessor bodies: the address arrives in rcx, the
    /// value in rdx and the comparand in r8, and the whole body is the locked operation plus
    /// its return shuffle — nothing else. Each shape is matched instruction for instruction
    /// (register, width and lock prefix), so a near-miss body declines instead of borrowing
    /// the operation's name.
    /// </summary>
    internal static bool IsInterlockedIntegerInstructions(IReadOnlyList<Instruction> fn, out string op, out int width)
    {
        op = "";
        width = 0;
        fn = UpToFirstRet(fn);
        if (fn.Count is < 3 or > 5 || fn[^1].Mnemonic is not (Mnemonic.Ret or Mnemonic.Retf)) return false;
        var body = fn.Take(fn.Count - 1).ToList();

        bool Reg(Instruction ins, Mnemonic mnemonic, Register dst, Register src) =>
            ins.Mnemonic == mnemonic && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register
            && ins.Op0Register == dst && ins.Op1Register == src;
        bool LockedMem(Instruction ins, Mnemonic mnemonic, Register src, bool lockPrefix) =>
            ins.Mnemonic == mnemonic && ins.HasLockPrefix == lockPrefix
            && ins.Op0Kind == OpKind.Memory && ins.MemoryBase == Register.RCX
            && ins.MemoryIndex == Register.None && ins.MemoryDisplacement64 == 0
            && ins.MemorySize.GetSize() == src.GetSize()
            && ins.Op1Kind == OpKind.Register && ins.Op1Register == src;
        bool Imm(Instruction ins, Register dst, long value) =>
            ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == OpKind.Register && ins.Op0Register == dst
            && ins.Op1Kind is OpKind.Immediate8 or OpKind.Immediate8to32 or OpKind.Immediate32
            && (ins.Op1Kind == OpKind.Immediate32
                ? (int)ins.GetImmediate(1)
                : (long)ins.GetImmediate(1)) == value;

        foreach (var (acc, val, cmp, w) in new[]
        {
            (Register.EAX, Register.EDX, Register.R8D, 4),
            (Register.RAX, Register.RDX, Register.R8, 8),
        })
        {
            // CompareExchange: mov eax,r8d; lock cmpxchg [rcx],edx; cmovne r8d,eax; mov eax,r8d
            if (body.Count == 4 && Reg(body[0], Mnemonic.Mov, acc, cmp)
                && LockedMem(body[1], Mnemonic.Cmpxchg, val, lockPrefix: true)
                && Reg(body[2], Mnemonic.Cmovne, cmp, acc)
                && Reg(body[3], Mnemonic.Mov, acc, cmp))
            { op = "CompareExchange"; width = w; return true; }
            // Exchange: xchg [rcx],edx; mov eax,edx (xchg with memory is implicitly locked)
            if (body.Count == 2 && body[0].Mnemonic == Mnemonic.Xchg && !body[0].HasLockPrefix
                && body[0].Op0Kind == OpKind.Memory && body[0].MemoryBase == Register.RCX
                && body[0].MemoryIndex == Register.None && body[0].MemoryDisplacement64 == 0
                && body[0].MemorySize.GetSize() == w
                && body[0].Op1Kind == OpKind.Register && body[0].Op1Register == val
                && Reg(body[1], Mnemonic.Mov, acc, val))
            { op = "Exchange"; width = w; return true; }
            // Add: mov eax,edx; lock xadd [rcx],eax; add eax,edx
            if (body.Count == 3 && Reg(body[0], Mnemonic.Mov, acc, val)
                && LockedMem(body[1], Mnemonic.Xadd, acc, lockPrefix: true)
                && Reg(body[2], Mnemonic.Add, acc, val))
            { op = "Add"; width = w; return true; }
            // Increment: mov eax,1; lock xadd [rcx],eax; inc eax
            if (body.Count == 3 && Imm(body[0], acc, 1)
                && LockedMem(body[1], Mnemonic.Xadd, acc, lockPrefix: true)
                && body[2].Mnemonic == Mnemonic.Inc && body[2].Op0Kind == OpKind.Register
                && body[2].Op0Register == acc)
            { op = "Increment"; width = w; return true; }
            // Decrement: mov eax,-1; lock xadd [rcx],eax; dec eax
            if (body.Count == 3 && Imm(body[0], acc, -1)
                && LockedMem(body[1], Mnemonic.Xadd, acc, lockPrefix: true)
                && body[2].Mnemonic == Mnemonic.Dec && body[2].Op0Kind == OpKind.Register
                && body[2].Op0Register == acc)
            { op = "Decrement"; width = w; return true; }
            // Read (64-bit only in the managed API): xor eax,eax; lock xadd [rcx],rax
            if (w == 8 && body.Count == 2 && Reg(body[0], Mnemonic.Xor, Register.EAX, Register.EAX)
                && LockedMem(body[1], Mnemonic.Xadd, acc, lockPrefix: true))
            { op = "Read"; width = w; return true; }
        }
        return false;
    }

    /// <summary>
    /// Virtual-slot tail thunk, slot passed in arg0 (`rcx` on Win64, `rdi` on SysV), receiver in arg1 (`rdx`/`rsi`).
    /// </summary>
    internal static bool IsWin64VirtSlotTailCallInstructions(IReadOnlyList<Instruction> fn, int vtableOffset, out int slotArgPosition) =>
        IsVirtSlotTailCallInstructions(fn, vtableOffset, NativeAbi.Win64, out slotArgPosition);

    internal static bool IsVirtSlotTailCallInstructions(IReadOnlyList<Instruction> fn, int vtableOffset, NativeAbi abi, out int slotArgPosition)
    {
        slotArgPosition = -1;
        fn = UpToFirstRet(fn);
        // The tail jump ends the helper; alignment padding and the next function may
        // follow it inside the disassembly window (function bounds are not exact for
        // tiny thunks in every build), so truncate at the first indirect branch.
        var tail = -1;
        for (var k = 0; k < fn.Count; k++)
            if (fn[k].FlowControl == FlowControl.IndirectBranch) { tail = k; break; }
        if (tail < 0) return false;
        fn = fn.Take(tail + 1).ToArray();
        if (fn.Count is < 6 or > 10) return false;
        if (fn.Any(i => i.Mnemonic is Mnemonic.Call or Mnemonic.Ret or Mnemonic.Retf)) return false;
        if (abi == NativeAbi.SysV)
        {
            if (!fn.Any(i => i.Mnemonic == Mnemonic.Movzx && i.Op1Kind == OpKind.Register
                && i.Op1Register is Register.DI or Register.RDI)) return false;
            var hasBaseLoad = fn.Any(i => i.Op1Kind == OpKind.Memory && i.MemoryIndexScale == 8
                && (long)i.MemoryDisplacement64 == vtableOffset);
            var hasInfoLoad = fn.Any(i => i.Op1Kind == OpKind.Memory && i.MemoryIndexScale == 8
                && (long)i.MemoryDisplacement64 == vtableOffset + 8);
            if (!hasBaseLoad || !hasInfoLoad) return false;
            slotArgPosition = 0;
            return true;
        }
        if (!fn.Any(i => i.Mnemonic == Mnemonic.Movzx && i.Op1Kind == OpKind.Register
            && i.Op0Register.GetFullRegister() == Register.RDX && i.Op1Register == Register.CX)) return false;
        if (!fn.Any(i => i.Mnemonic == Mnemonic.Mov && i.Op0Register == Register.R9 && i.Op1Register == Register.RDX)) return false;
        bool HasInvokeLoad(long disp) => fn.Any(i => i.Op1Kind == OpKind.Memory
            && i.MemoryBase.GetFullRegister() == Register.RAX && i.MemoryIndex.GetFullRegister() == Register.RDX
            && i.MemoryIndexScale == 8 && (long)i.MemoryDisplacement64 == disp);
        if (!HasInvokeLoad(vtableOffset) || !HasInvokeLoad(vtableOffset + 8)) return false;
        slotArgPosition = 0;
        return true;
    }

    internal static bool IsWin64FixedSlotTailCallInstructions(IReadOnlyList<Instruction> fn, int vtableOffset, out int fixedSlot) =>
        IsFixedSlotTailCallInstructions(fn, vtableOffset, NativeAbi.Win64, out fixedSlot);

    internal static bool IsFixedSlotTailCallInstructions(IReadOnlyList<Instruction> fn, int vtableOffset, NativeAbi abi, out int fixedSlot)
    {
        fixedSlot = -1;
        // Exact five-instruction prefix; padding/next function after the tail jump
        // inside the window does not change the helper's identity.
        if (fn.Count < 5) return false;
        fn = fn.Take(5).ToArray();
        if (fn[^1].FlowControl != FlowControl.IndirectBranch) return false;
        if (fn.Any(i => i.Mnemonic is Mnemonic.Call or Mnemonic.Ret or Mnemonic.Retf)) return false;
        var arg0 = abi == NativeAbi.SysV ? Register.RDI : Register.RCX;
        var arg1 = abi == NativeAbi.SysV ? Register.RSI : Register.RDX;
        if (fn[0] is not { Mnemonic: Mnemonic.Mov } m0 || m0.Op0Register != arg0 || m0.Op1Register != arg1) return false;
        if (fn[1] is not { Mnemonic: Mnemonic.Mov, Op1Kind: OpKind.Memory, MemoryDisplacement64: 0 } m1
            || m1.Op0Register != arg1 || m1.MemoryBase != arg1) return false;
        if (fn[2] is not { Mnemonic: Mnemonic.Mov, Op0Register: Register.RAX, Op1Kind: OpKind.Memory, MemoryIndex: Register.None } m2
            || m2.MemoryBase != arg1) return false;
        var disp = (long)m2.MemoryDisplacement64;
        if (disp < vtableOffset || (disp - vtableOffset) % 16 != 0) return false;
        if (fn[3] is not { Mnemonic: Mnemonic.Mov, Op1Kind: OpKind.Memory, MemoryIndex: Register.None } m3
            || m3.Op0Register != arg1 || m3.MemoryBase != arg1
            || (long)m3.MemoryDisplacement64 != disp + 8) return false;
        if (fn[4] is not { Mnemonic: Mnemonic.Jmp, Op0Register: Register.RAX }) return false;
        fixedSlot = (int)((disp - vtableOffset) / 16);
        return true;
    }

    private static bool IsVirtOrFixedSlotTailCall(X64Disassembler disasm, ulong va, int vtableOffset, NativeAbi abi, out int fixedSlot)
    {
        fixedSlot = -1;
        if (IsVirtSlotTailCallInstructions(disasm.Disassemble(va, 0x60).Instructions, vtableOffset, abi, out _)) return true;
        return IsFixedSlotTailCallInstructions(disasm.Disassemble(va, 0x30).Instructions, vtableOffset, abi, out fixedSlot);
    }

    /// <summary>
    /// SysV <c>isinst</c> helper (optionally wrapped in a single Clang <c>fs:0x28</c> stack-canary trampoline):
    /// <c>test rdi,rdi; je null; mov rbx,rdi; mov rax,[rdi]; mov rdi,rsi; mov rsi,rax; call assignable; test al,al; cmovne rax,rbx; ret</c>.
    /// </summary>
    internal static bool IsSysVIsInst(X64Disassembler disasm, ulong va)
    {
        var fn = disasm.Disassemble(va, 0x50).Instructions;
        if (TryUnwrapSysVCanaryTrampoline(fn, out var targetVa))
            fn = disasm.Disassemble(targetVa, 0x60).Instructions;
        return IsSysVIsInstInstructions(fn);
    }

    internal static bool IsSysVIsInstInstructions(IReadOnlyList<Instruction> fn)
    {
        if (fn.Count is < 10 or > 30) return false;
        var hasNullTest = false;
        var hasKlassLoad = false;
        var hasCall = false;
        var hasCmovne = false;
        var hasRet = false;
        foreach (var ins in fn)
        {
            if (ins.Mnemonic == Mnemonic.Int3) break;
            if (ins.Mnemonic == Mnemonic.Test && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register
                && ins.Op0Register == Register.RDI && ins.Op1Register == Register.RDI)
                hasNullTest = true;
            if (hasNullTest && ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Memory
                && ins.MemoryBase == Register.RDI && ins.MemoryIndex == Register.None && ins.MemoryDisplacement64 == 0)
                hasKlassLoad = true;
            if (hasKlassLoad && ins.Mnemonic == Mnemonic.Call)
                hasCall = true;
            if (hasCall && ins.Mnemonic == Mnemonic.Cmovne && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register
                && ins.Op0Register == Register.RAX)
                hasCmovne = true;
            if (hasCmovne && ins.Mnemonic == Mnemonic.Ret)
                hasRet = true;
        }
        return hasNullTest && hasKlassLoad && hasCall && hasCmovne && hasRet;
    }

    /// <summary>
    /// Unwraps a Clang <c>fs:0x28</c> stack-canary forwarding trampoline:
    /// <c>push rax; mov rax,fs:0x28; mov [rsp],rax; [xor edx,edx]; call target; mov rcx,fs:0x28; cmp [rsp],rcx; jne fail; pop rcx; ret</c>.
    /// </summary>
    internal static bool TryUnwrapSysVCanaryTrampoline(IReadOnlyList<Instruction> fn, out ulong targetVa)
    {
        targetVa = 0;
        var i = 0;
        if (i + 5 >= fn.Count) return false;
        if (fn[i].Mnemonic != Mnemonic.Push || fn[i].Op0Register != Register.RAX) return false;
        i++;
        if (fn[i] is not { Mnemonic: Mnemonic.Mov, SegmentPrefix: Register.FS, MemoryDisplacement64: 0x28 }) return false;
        i++;
        if (fn[i] is not { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Memory, MemoryBase: Register.RSP, MemoryDisplacement64: 0 }) return false;
        i++;
        if (i < fn.Count && fn[i] is { Mnemonic: Mnemonic.Xor, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }
            && fn[i].Op0Register == fn[i].Op1Register && fn[i].Op0Register is Register.EDX or Register.RDX)
            i++;
        if (i + 4 >= fn.Count || fn[i] is not { Mnemonic: Mnemonic.Call, Op0Kind: OpKind.NearBranch64 or OpKind.NearBranch32 })
            return false;
        targetVa = fn[i].NearBranchTarget;
        i++;
        if (fn[i] is not { Mnemonic: Mnemonic.Mov, SegmentPrefix: Register.FS, MemoryDisplacement64: 0x28 }) return false;
        i++;
        if (fn[i] is not { Mnemonic: Mnemonic.Cmp, Op0Kind: OpKind.Memory, MemoryBase: Register.RSP, MemoryDisplacement64: 0 }) return false;
        i++;
        if (fn[i].Mnemonic != Mnemonic.Jne) return false;
        i++;
        if (fn[i].Mnemonic != Mnemonic.Pop) return false;
        i++;
        return i < fn.Count && fn[i].Mnemonic == Mnemonic.Ret;
    }

    /// <summary>
    /// SysV <c>ClassInit</c> helper: <c>push rbx; mov rbx,rdi; call init; mov/cmp [rbx+initExcOff]; test/jne raise; mov rax,rbx; pop rbx; ret</c>.
    /// </summary>
    internal static bool IsSysVClassInit(X64Disassembler disasm, ulong va, int initExcOff) =>
        IsSysVClassInitInstructions(disasm.Disassemble(va, 0x40).Instructions, initExcOff);

    internal static bool IsSysVClassInitInstructions(IReadOnlyList<Instruction> fn, int initExcOff)
    {
        if (fn.Count is < 7 or > 18) return false;
        if (fn[0].Mnemonic != Mnemonic.Push || fn[0].Op0Register != Register.RBX) return false;
        if (fn[1] is not { Mnemonic: Mnemonic.Mov, Op0Register: Register.RBX, Op1Register: Register.RDI }) return false;
        if (fn[2].Mnemonic != Mnemonic.Call) return false;
        var checksExc = false;
        var returnsKlass = false;
        var hasRet = false;
        for (var i = 3; i < fn.Count; i++)
        {
            var ins = fn[i];
            if (ins.Mnemonic == Mnemonic.Int3) break;
            if ((ins.Mnemonic is Mnemonic.Mov or Mnemonic.Cmp)
                && ins.MemoryBase == Register.RBX && ins.MemoryIndex == Register.None
                && (long)ins.MemoryDisplacement64 == initExcOff)
                checksExc = true;
            if (checksExc && ins.Mnemonic == Mnemonic.Mov && ins.Op0Register == Register.RAX && ins.Op1Register == Register.RBX)
                returnsKlass = true;
            if (returnsKlass && ins.Mnemonic == Mnemonic.Ret)
                hasRet = true;
        }
        return checksExc && returnsKlass && hasRet;
    }

    private static bool IsVirtSlotCall(X64Disassembler disasm, ulong va, int vtableOffset)
    {
        var fn = disasm.Disassemble(va, 0x100).Instructions;
        if (fn.Count is < 6 or > 24) return false;
        var hasSlotLoad = false;
        var hasVtableRead = false;
        var hasIndirectCall = false;
        foreach (var ins in fn)
        {
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Int3) break;
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Movzx && ins.Op1Kind == Iced.Intel.OpKind.Memory
                && ins.MemoryBase == Iced.Intel.Register.EBP && ins.MemoryIndex == Iced.Intel.Register.None && (long)ins.MemoryDisplacement32 == 8)
                hasSlotLoad = true;
            if (ins.Op1Kind == Iced.Intel.OpKind.Memory && ins.MemoryIndexScale == 8 && (long)ins.MemoryDisplacement32 == vtableOffset)
                hasVtableRead = true;
            if (ins.FlowControl == Iced.Intel.FlowControl.IndirectCall)
                hasIndirectCall = true;
        }
        return hasSlotLoad && hasVtableRead && hasIndirectCall;
    }

    private static bool IsIfaceSlotCall(X64Disassembler disasm, ulong va, int ifaceCountOff, out ulong slowLookupVa)
    {
        slowLookupVa = 0;
        var fn = disasm.Disassemble(va, 0x180).Instructions;
        if (fn.Count is < 10 or > 45) return false;
        var hasIfaceCount = false;
        var hasSlotArg = false;
        var hasIndirectCall = false;
        foreach (var ins in fn)
        {
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Int3) break;
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Movzx && ins.Op1Kind == Iced.Intel.OpKind.Memory
                && ins.MemoryIndex == Iced.Intel.Register.None && (long)ins.MemoryDisplacement64 == ifaceCountOff)
                hasIfaceCount = true;
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Push && ins.Op0Kind == Iced.Intel.OpKind.Memory
                && ins.MemoryBase == Iced.Intel.Register.EBP && ins.MemoryIndex == Iced.Intel.Register.None && (long)ins.MemoryDisplacement32 == 8)
                hasSlotArg = true;
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Call && ins.Op0Kind is Iced.Intel.OpKind.NearBranch32 or Iced.Intel.OpKind.NearBranch64 && slowLookupVa == 0)
                slowLookupVa = ins.NearBranchTarget;
            if (ins.FlowControl == Iced.Intel.FlowControl.IndirectCall)
                hasIndirectCall = true;
        }
        return hasIfaceCount && hasSlotArg && hasIndirectCall;
    }

    /// <summary>
    /// Interface invoker that dispatches to the method itself: it walks the interface table (<c>[klass+interfaces_count]</c>),
    /// moves <c>this</c>/<c>MethodInfo*</c> into place and tail-jumps, so the body has an indirect branch and no return.
    /// </summary>
    private static bool IsIfaceTailDispatch(X64Disassembler disasm, ulong va, int ifaceCountOffset) =>
        IsIfaceTailDispatchInstructions(disasm.Disassemble(va, 0x180).Instructions, ifaceCountOffset);

    /// <summary>The 64-bit klass layout places <c>interfaces_count</c> at 0x12E in current
    /// builds and four bytes earlier in older ones (a 4-byte field before it is absent);
    /// the interface-offset table pointer and vtable offsets are the same in both. The
    /// alternate offset is accepted only alongside the table load that proves the walk.</summary>
    internal static bool IsIfaceCountLoad(in Instruction ins, int ifaceCountOffset) =>
        ins.Mnemonic == Mnemonic.Movzx && ins.Op1Kind == OpKind.Memory
        && ins.MemoryIndex == Register.None
        && ((long)ins.MemoryDisplacement64 == ifaceCountOffset
            || ifaceCountOffset == 0x12E && (long)ins.MemoryDisplacement64 == 0x12A);

    internal static bool IsIfaceTailDispatchInstructions(IReadOnlyList<Instruction> fn, int ifaceCountOffset)
    {
        if (fn.Count is < 10 or > 60) return false;
        var hasIfaceCount = false;
        var hasIfaceTable = false;
        var hasTailBranch = false;
        var hasCall = false;
        foreach (var ins in fn)
        {
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Int3) break;
            if (ins.Mnemonic is Iced.Intel.Mnemonic.Ret or Iced.Intel.Mnemonic.Retf) return false;
            if (IsIfaceCountLoad(ins, ifaceCountOffset))
                hasIfaceCount = true;
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Mov && ins.Op1Kind == Iced.Intel.OpKind.Memory
                && !ins.IsIPRelativeMemoryOperand && ins.MemoryIndex == Iced.Intel.Register.None
                && ins.MemoryDisplacement64 == 0xB0)
                hasIfaceTable = true;
            if (ins.FlowControl == Iced.Intel.FlowControl.IndirectBranch) hasTailBranch = true;
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Call) hasCall = true;
        }
        // The 64-bit shape must also load the interface-offset table it walks; the
        // 32-bit shape keeps its established obligations.
        return hasIfaceCount && hasTailBranch && hasCall
            && (ifaceCountOffset != 0x12E || hasIfaceTable);
    }

    internal static int ProveInterfaceTailArity(IReadOnlyList<Instruction> instructions, int countOffset, int vtableOffset)
    {
        var body = instructions.TakeWhile(ins => ins.Mnemonic != Mnemonic.Int3).ToArray();
        if (body.Length is < 10 or > 60 || body.Any(ins => ins.FlowControl == FlowControl.Return)
            || !body.Any(ins => IsIfaceCountLoad(ins, countOffset))
            || !body.Any(ins => ins.Mnemonic == Mnemonic.Mov && ins.Op1Kind == OpKind.Memory
                && !ins.IsIPRelativeMemoryOperand && ins.MemoryIndex == Register.None && ins.MemoryDisplacement64 == 0xB0)
            || !body.Any(ins => ins.Mnemonic == Mnemonic.Add && ins.Op1Kind is OpKind.Immediate32 or OpKind.Immediate32to64
                && (long)ins.GetImmediate(1) == vtableOffset)
            || !body.Any(ins => ins.Mnemonic == Mnemonic.Shl && ins.Op1Kind == OpKind.Immediate8 && ins.Immediate8 == 4)
            || !body.Any(ins => ins.FlowControl == FlowControl.Call))
            return -1;

        var tail = Array.FindIndex(body, ins => ins.FlowControl == FlowControl.IndirectBranch);
        if (tail < 2 || body.Skip(tail + 1).Any(ins => ins.FlowControl == FlowControl.IndirectBranch))
            return -1;

        var factory = new InstructionInfoFactory();
        bool Writes(Instruction ins, Register register)
        {
            foreach (var use in factory.GetInfo(ins).GetUsedRegisters())
                if (use.Register.GetFullRegister() == register
                    && use.Access is OpAccess.Write or OpAccess.ReadWrite or OpAccess.CondWrite or OpAccess.ReadCondWrite)
                    return true;
            return false;
        }

        var lastRdx = Array.FindLastIndex(body, tail - 1, ins => Writes(ins, Register.RDX));
        if (lastRdx < 1 || body[lastRdx] is not { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op0Register: Register.RDX }
            || body.Take(lastRdx).Any(ins => ins.FlowControl is FlowControl.ConditionalBranch or FlowControl.UnconditionalBranch
                && ins.NearBranchTarget > body[lastRdx].IP && ins.NearBranchTarget <= body[tail].IP))
            return -1;

        // The helper installs MethodInfo in the argument register after the last forwarded value.
        if (IsMethodInfoLoad(body[lastRdx], Register.RDX)) return 0;
        var lastR8 = Array.FindLastIndex(body, tail - 1, ins => Writes(ins, Register.R8));
        if (lastR8 < 0 || body[lastRdx] is not { Op1Kind: OpKind.Register, Op1Register: var saved }
            || saved is not (Register.RBX or Register.RBP or Register.RDI or Register.RSI or >= Register.R12 and <= Register.R15))
            return -1;

        var capture = Array.FindLastIndex(body, lastRdx - 1, ins => Writes(ins, saved));
        if (capture < 0 || body[capture] is not { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op0Register: var dst,
                Op1Kind: OpKind.Register, Op1Register: Register.R9 } || dst != saved
            || body.Take(capture).Any(ins => ins.FlowControl is FlowControl.Call or FlowControl.IndirectCall || Writes(ins, Register.R9)))
            return -1;
        if (IsMethodInfoLoad(body[lastR8], Register.R8)) return 1;

        // A two-argument wrapper can forward its fifth incoming argument as a byte to R8D, and
        // install MethodInfo in R9. Prove the stack load addresses the incoming argument home.
        var lastR9 = Array.FindLastIndex(body, tail - 1, ins => Writes(ins, Register.R9));
        var lastRcx = Array.FindLastIndex(body, tail - 1, ins => Writes(ins, Register.RCX));
        if (lastR9 < 0 || !IsMethodInfoLoad(body[lastR9], Register.R9)
            || lastRcx < 1 || body[lastRcx] is not { Mnemonic: Mnemonic.Mov, Op0Register: Register.RCX,
                Op1Kind: OpKind.Register, Op1Register: var savedReceiver }
            || savedReceiver == saved
            || savedReceiver is not (Register.RBX or Register.RBP or Register.RDI or Register.RSI or >= Register.R12 and <= Register.R15)
            || body[lastR8] is not { Mnemonic: Mnemonic.Movzx, Op0Register: Register.R8D, Op1Kind: OpKind.Memory,
                MemoryBase: Register.RSP, MemoryIndex: Register.None, MemorySize: MemorySize.UInt8 }
            || body[tail] is not { Mnemonic: Mnemonic.Jmp, Op0Kind: OpKind.Memory, MemoryBase: Register.RAX,
                MemoryIndex: Register.None, MemoryDisplacement64: 0 })
            return -1;

        var receiverCapture = Array.FindLastIndex(body, lastRcx - 1, ins => Writes(ins, savedReceiver));
        var firstBind = Math.Min(Math.Min(lastR8, lastR9), Math.Min(lastRcx, lastRdx));
        if (receiverCapture < 0 || body[receiverCapture] is not { Mnemonic: Mnemonic.Mov,
                Op1Kind: OpKind.Register, Op1Register: Register.R8 }
            || body.Take(receiverCapture).Any(ins => ins.FlowControl is FlowControl.Call or FlowControl.IndirectCall || Writes(ins, Register.R8))
            || body.Any(ins => ins.FlowControl is FlowControl.ConditionalBranch or FlowControl.UnconditionalBranch
                && ins.NearBranchTarget > body[firstBind].IP && ins.NearBranchTarget <= body[tail].IP))
            return -1;

        const int fifthArgument = 0x28; // return address and four Win64 register homes
        var frameSize = 0L;
        var inPrologue = true;
        for (var i = 0; i < lastR8; i++)
        {
            var ins = body[i];
            if (ins.FlowControl != FlowControl.Next) inPrologue = false;
            if (inPrologue && ins is { Mnemonic: Mnemonic.Push, Op0Kind: OpKind.Register }) frameSize += 8;
            else if (inPrologue && ins is { Mnemonic: Mnemonic.Sub, Op0Register: Register.RSP,
                Op1Kind: OpKind.Immediate8to64 or OpKind.Immediate32to64 } && (long)ins.GetImmediate(1) > 0)
                frameSize += (long)ins.GetImmediate(1);
            else if (ins.FlowControl == FlowControl.Call) continue; // the slow lookup returns at the same stack depth
            else if (Writes(ins, Register.RSP)) return -1;

            foreach (var use in factory.GetInfo(ins).GetUsedMemory())
                if (use.Access is OpAccess.Write or OpAccess.ReadWrite or OpAccess.CondWrite or OpAccess.ReadCondWrite
                    && (use.Base != Register.RSP || use.Index != Register.None
                        || (long)use.Displacement - frameSize + use.MemorySize.GetSize() > fifthArgument))
                    return -1;
        }
        return (long)body[lastR8].MemoryDisplacement64 == frameSize + fifthArgument ? 2 : -1;
    }

    private static bool IsMethodInfoLoad(in Instruction ins, Register dest) =>
        ins is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory,
            MemoryBase: Register.RAX, MemoryIndex: Register.None, MemoryDisplacement64: 8 } && ins.Op0Register == dest;

    private static bool IsArrayElementAddress(X64Disassembler disasm, ulong va, int arrayLenOffset)
    {
        for (var hop = 0; hop < 3; hop++)
        {
            var fn = disasm.Disassemble(va, 0x100).Instructions;
            if (fn.Count == 0) return false;
            if (fn.Count <= 2 && fn[0].Mnemonic == Iced.Intel.Mnemonic.Jmp && fn[0].Op0Kind is Iced.Intel.OpKind.NearBranch64 or Iced.Intel.OpKind.NearBranch32)
            { va = fn[0].NearBranchTarget; continue; }

            var retIdx = -1;
            for (var k = 0; k < Math.Min(fn.Count, 24); k++)
            {
                if (fn[k].Mnemonic is Iced.Intel.Mnemonic.Ret or Iced.Intel.Mnemonic.Retf) { retIdx = k; break; }
                if (fn[k].Mnemonic == Iced.Intel.Mnemonic.Call) return false;
            }
            if (retIdx < 2) return false;
            var retIp = fn[retIdx].IP;
            for (var k = 0; k < retIdx - 1; k++)
            {
                var cmp = fn[k];
                if (cmp.Mnemonic != Iced.Intel.Mnemonic.Cmp) continue;
                var memOp = cmp.Op0Kind == Iced.Intel.OpKind.Memory ? 0 : cmp.Op1Kind == Iced.Intel.OpKind.Memory ? 1 : -1;
                if (memOp < 0 || cmp.IsIPRelativeMemoryOperand || cmp.MemoryIndex != Iced.Intel.Register.None || (long)cmp.MemoryDisplacement64 != arrayLenOffset)
                    continue;
                var j = fn[k + 1];
                if (j.Mnemonic is Iced.Intel.Mnemonic.Jae or Iced.Intel.Mnemonic.Ja or Iced.Intel.Mnemonic.Jb or Iced.Intel.Mnemonic.Jbe
                    && j.Op0Kind is Iced.Intel.OpKind.NearBranch64 or Iced.Intel.OpKind.NearBranch32
                    && j.NearBranchTarget > retIp)
                    return true;
            }
            return false;
        }
        return false;
    }

    private static bool IsArrayElementCopy(X64Disassembler disasm, ulong va, int arrayLenOffset, int arrayDataOffset)
    {
        for (var hop = 0; hop < 3; hop++)
        {
            var fn = disasm.Disassemble(va, 0x140).Instructions;
            if (fn.Count == 0) return false;
            if (fn.Count <= 2 && fn[0].Mnemonic == Iced.Intel.Mnemonic.Jmp && fn[0].Op0Kind is Iced.Intel.OpKind.NearBranch64 or Iced.Intel.OpKind.NearBranch32)
            { va = fn[0].NearBranchTarget; continue; }

            var retIdx = -1;
            for (var k = 0; k < fn.Count; k++)
            {
                if (fn[k].Mnemonic is Iced.Intel.Mnemonic.Ret or Iced.Intel.Mnemonic.Retf) { retIdx = k; break; }
                if (fn[k].Mnemonic == Iced.Intel.Mnemonic.Call) return false;
            }
            if (retIdx < 4) return false;
            var startIp = fn[0].IP;
            var retIp = fn[retIdx].IP;
            var hasBounds = false;
            var hasDataOffset = false;
            var hasStore = false;
            for (var k = 0; k < retIdx; k++)
            {
                var ins = fn[k];
                if (ins.Mnemonic == Iced.Intel.Mnemonic.Jmp
                    && ins.Op0Kind is Iced.Intel.OpKind.NearBranch64 or Iced.Intel.OpKind.NearBranch32
                    && (ins.NearBranchTarget < startIp || ins.NearBranchTarget > retIp))
                    return false;
                if (ins.Mnemonic is Iced.Intel.Mnemonic.Inc or Iced.Intel.Mnemonic.Dec && ins.Op0Kind == Iced.Intel.OpKind.Memory)
                    return false;
                if (ins.Mnemonic == Iced.Intel.Mnemonic.Cmp && k + 1 < retIdx)
                {
                    var memOp = ins.Op0Kind == Iced.Intel.OpKind.Memory ? 0 : ins.Op1Kind == Iced.Intel.OpKind.Memory ? 1 : -1;
                    if (memOp >= 0 && !ins.IsIPRelativeMemoryOperand && ins.MemoryIndex == Iced.Intel.Register.None
                        && (long)ins.MemoryDisplacement64 == arrayLenOffset)
                    {
                        var j = fn[k + 1];
                        if (j.Mnemonic is Iced.Intel.Mnemonic.Jae or Iced.Intel.Mnemonic.Ja or Iced.Intel.Mnemonic.Jb or Iced.Intel.Mnemonic.Jbe
                            && j.Op0Kind is Iced.Intel.OpKind.NearBranch64 or Iced.Intel.OpKind.NearBranch32
                            && j.NearBranchTarget > retIp)
                            hasBounds = true;
                    }
                }
                if ((ins.Mnemonic == Iced.Intel.Mnemonic.Add && ins.Op1Kind is Iced.Intel.OpKind.Immediate8 or Iced.Intel.OpKind.Immediate8to64 or Iced.Intel.OpKind.Immediate32 or Iced.Intel.OpKind.Immediate32to64
                        && (long)ins.GetImmediate(1) == arrayDataOffset)
                    || (ins.Op1Kind == Iced.Intel.OpKind.Memory && !ins.IsIPRelativeMemoryOperand && (long)ins.MemoryDisplacement64 >= arrayDataOffset))
                    hasDataOffset = true;
                if (ins.Op0Kind == Iced.Intel.OpKind.Memory && !ins.IsIPRelativeMemoryOperand && ins.MemoryBase != Iced.Intel.Register.RSP
                    && ins.Mnemonic is Iced.Intel.Mnemonic.Movups or Iced.Intel.Mnemonic.Movdqu or Iced.Intel.Mnemonic.Movaps or Iced.Intel.Mnemonic.Movsd or Iced.Intel.Mnemonic.Movq or Iced.Intel.Mnemonic.Mov)
                    hasStore = true;
            }
            return hasBounds && hasDataOffset && hasStore;
        }
        return false;
    }

}
