using System.Buffers.Binary;
using Iced.Intel;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Disassembly;

namespace Il2CppStudio.Core.Lifting.Runtime;

public sealed partial class RuntimeHelperMap
{
    /// <summary>
    /// No-return helper (raise / throw null-reference / index-out-of-range): following direct jumps (thunks), the body
    /// contains no <c>ret</c> and no indirect jump, and ends in calls. Compilers without trap padding (Clang) need this,
    /// since call sites are not followed by <c>int3</c>.
    /// </summary>
    private static bool IsSysVNoReturnThunk(X64Disassembler disasm, ulong va)
    {
        var fn = disasm.Disassemble(va, 0x20).Instructions;
        if (fn.Count < 2) return false;
        if (fn[0].Mnemonic != Mnemonic.Push || fn[0].Op0Kind != OpKind.Register || fn[0].Op0Register != Register.RAX)
            return false;
        if (fn[1].Mnemonic != Mnemonic.Call || fn[1].Op0Kind is not (OpKind.NearBranch64 or OpKind.NearBranch32))
            return false;
        return NeverReturns(disasm, fn[1].NearBranchTarget);
    }

    private static bool NeverReturns(X64Disassembler disasm, ulong va)
    {
        for (var hop = 0; hop < 3; hop++)
        {
            var fn = disasm.Disassemble(va, 0x400).Instructions;
            if (fn.Count == 0) return false;
            if (fn.Count <= 2 && fn[0].Mnemonic == Iced.Intel.Mnemonic.Jmp && fn[0].Op0Kind is Iced.Intel.OpKind.NearBranch64 or Iced.Intel.OpKind.NearBranch32)
            { va = fn[0].NearBranchTarget; continue; }
            var calls = 0;
            ulong furthestTarget = 0;
            for (var k = 0; k < fn.Count; k++)
            {
                var i = fn[k];
                if (i.Mnemonic is Iced.Intel.Mnemonic.Ret or Iced.Intel.Mnemonic.Retf) return false;
                if (i.Mnemonic == Iced.Intel.Mnemonic.Jmp && i.Op0Kind is not (Iced.Intel.OpKind.NearBranch64 or Iced.Intel.OpKind.NearBranch32)) return false;
                if (i.FlowControl is Iced.Intel.FlowControl.ConditionalBranch or Iced.Intel.FlowControl.UnconditionalBranch
                    && i.Op0Kind is Iced.Intel.OpKind.NearBranch64 or Iced.Intel.OpKind.NearBranch32)
                {
                    if (i.NearBranchTarget < fn[0].IP || i.NearBranchTarget > fn[^1].IP) return false;   // tail jump elsewhere may return
                    furthestTarget = Math.Max(furthestTarget, i.NearBranchTarget);
                }
                if (i.Mnemonic != Iced.Intel.Mnemonic.Call) continue;
                calls++;
                // Function end without a function table: a call followed by padding with no branch beyond it.
                var next = k + 1 < fn.Count ? fn[k + 1] : default;
                if ((k + 1 >= fn.Count || next.Mnemonic is Iced.Intel.Mnemonic.Nop or Iced.Intel.Mnemonic.Int3 or Iced.Intel.Mnemonic.Ud2) && furthestTarget <= i.IP)
                    return true;
            }
            return calls > 0 && fn.Count < 200;
        }
        return false;
    }

    private static bool EndsInInt3Trap(X64Disassembler disasm, ulong va)
    {
        var fn = disasm.Disassemble(va, 0x40).Instructions;
        if (fn.Count is < 2 or > 12) return false;
        return fn[^1].Mnemonic is Iced.Intel.Mnemonic.Int3 or Iced.Intel.Mnemonic.Ud2
            && fn.Any(i => i.Mnemonic == Iced.Intel.Mnemonic.Call)
            && !fn.Any(i => i.Mnemonic is Iced.Intel.Mnemonic.Ret or Iced.Intel.Mnemonic.Retf);
    }

    private static bool IsScopeGuardDestructor(X64Disassembler disasm, ulong va, int ifaceCountOff)
    {
        var ins = disasm.Disassemble(va, 0x200).Instructions;
        return ins.Count <= 60 && ins.Any(i => i.Mnemonic == Iced.Intel.Mnemonic.Movzx && i.Op1Kind == Iced.Intel.OpKind.Memory && (long)i.MemoryDisplacement64 == ifaceCountOff);
    }

    /// <summary>
    /// The out-of-line array-store covariance check: null-test the value, read <c>arr->klass->element_class</c>, call the
    /// cast helper and trap through an exception factory when it returns null. It writes nothing, so eliding it leaves the
    /// <c>stelem.ref</c> - which performs the same check - as the only observable behavior.
    /// </summary>
    private static bool IsArrayStoreCheck(X64Disassembler disasm, ulong va, int elementClassOffset)
    {
        var fn = disasm.Disassemble(va, 0x100).Instructions;
        if (fn.Count is < 6 or > 30) return false;
        var testsValueForNull = false;
        var readsElementClass = false;
        var callsCastHelper = false;
        var returns = false;
        foreach (var ins in fn)
        {
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Int3) break;
            if (ins.Mnemonic is Iced.Intel.Mnemonic.Ret or Iced.Intel.Mnemonic.Retf) returns = true;
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Test && ins.Op0Kind == Iced.Intel.OpKind.Register
                && ins.Op1Kind == Iced.Intel.OpKind.Register && ins.Op0Register == ins.Op1Register
                && ins.Op0Register is Iced.Intel.Register.RDX or Iced.Intel.Register.EDX)
                testsValueForNull = true;
            if (ins.Op1Kind == Iced.Intel.OpKind.Memory && ins.MemoryIndex == Iced.Intel.Register.None
                && (long)ins.MemoryDisplacement64 == elementClassOffset && elementClassOffset != 0)
                readsElementClass = true;
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Call) callsCastHelper = true;
        }
        return returns && testsValueForNull && readsElementClass && callsCastHelper;
    }

    /// <summary>
    /// The type-test helper that returns the object itself or null: it null-tests the first argument, reads
    /// <c>[object]</c> for the object's class, calls the assignability routine, and has at least one path that returns
    /// zero. Throwing variants call a raise helper instead, so requiring a zeroed return path keeps them out.
    /// </summary>
    private static bool IsInstHelper(X64Disassembler disasm, ulong va)
    {
        var fn = disasm.Disassemble(va, 0x400).Instructions;
        // The call target is often a `jmp` thunk: the shape lives in the implementation it points at.
        for (var hop = 0; hop < 4 && fn.Count > 0 && fn.Count <= 2
             && fn[0].Mnemonic == Iced.Intel.Mnemonic.Jmp && fn[0].NearBranchTarget != 0; hop++)
            fn = disasm.Disassemble(fn[0].NearBranchTarget, 0x400).Instructions;
        if (fn.Count is < 12 or > 240) return false;
        var testsObject = false;
        var readsObjectClass = false;
        var callsAssignability = false;
        var returnsNull = false;
        var returnsObject = false;
        var rets = 0;
        for (var i = 0; i < fn.Count; i++)
        {
            var ins = fn[i];
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Int3) break;
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Test && i + 1 < fn.Count
                && ins.Op0Kind == Iced.Intel.OpKind.Register && ins.Op0Register == Iced.Intel.Register.RCX
                && ins.Op1Kind == Iced.Intel.OpKind.Register && ins.Op1Register == Iced.Intel.Register.RCX)
                testsObject = true;
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Mov && ins.Op1Kind == Iced.Intel.OpKind.Memory
                && ins.MemoryIndex == Iced.Intel.Register.None && ins.MemoryDisplacement64 == 0
                && ins.MemoryBase == Iced.Intel.Register.RCX)
                readsObjectClass = true;
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Call) callsAssignability = true;
            // xor eax,eax is the "not assignable → null" path; the compiler may still restore callee-saved
            // registers between it and the ret.
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Xor && ins.Op0Kind == Iced.Intel.OpKind.Register
                && ins.Op0Register == Iced.Intel.Register.EAX && ins.Op1Register == Iced.Intel.Register.EAX)
                returnsNull = true;
            if (ins.Mnemonic is Iced.Intel.Mnemonic.Ret or Iced.Intel.Mnemonic.Retf) rets++;
            // The object may be saved in any callee-saved register and returned by
            // mov or cmove depending on the build's allocation.
            if (ins.Mnemonic is Iced.Intel.Mnemonic.Mov or Iced.Intel.Mnemonic.Cmove && ins.Op0Kind == Iced.Intel.OpKind.Register
                && ins.Op0Register == Iced.Intel.Register.RAX && ins.Op1Kind == Iced.Intel.OpKind.Register)
                returnsObject = true;
        }
        return testsObject && readsObjectClass && callsAssignability && returnsNull && returnsObject && rets >= 2;
    }

    /// <summary>
    /// <c>__chkstk</c>-style stack probe: it walks the guard pages down from the TEB stack limit before a dynamic stack
    /// allocation, so it has no CIL and cannot fail. The <c>gs:[10]</c> read is MSVC's stack-limit access on Win64,
    /// while Win32 uses <c>__alloca_probe_16</c> / <c>__alloca_probe_8</c> or <c>fs:[4/8]</c>.
    /// </summary>
    internal static bool IsStackProbe(X64Disassembler disasm, ulong va)
    {
        for (var hop = 0; hop < 3; hop++)
        {
            var fn = disasm.Disassemble(va, 0x80).Instructions;
            var res = ClassifyStackProbe(fn, out var tailTarget);
            if (res == true) return true;
            if (tailTarget != 0) { va = tailTarget; continue; }
            return false;
        }
        return false;
    }

    internal static bool IsPreservingStackProbe(ReadOnlySpan<byte> code)
    {
        // This Win64 leaf preserves RAX and both scratch registers. Match the complete body,
        // including both internal branches and the balanced return, before eliding its clobbers.
        ReadOnlySpan<byte> body = [
            0x48, 0x83, 0xEC, 0x10, 0x4C, 0x89, 0x14, 0x24, 0x4C, 0x89, 0x5C, 0x24, 8,
            0x4D, 0x33, 0xDB, 0x4C, 0x8D, 0x54, 0x24, 0x18, 0x4C, 0x2B, 0xD0, 0x4D, 0x0F, 0x42, 0xD3,
            0x65, 0x4C, 0x8B, 0x1C, 0x25, 0x10, 0, 0, 0, 0x4D, 0x3B, 0xD3, 0xF2, 0x73, 0x17,
            0x66, 0x41, 0x81, 0xE2, 0, 0xF0, 0x4D, 0x8D, 0x9B, 0, 0xF0, 0xFF, 0xFF, 0x41, 0xC6, 3, 0,
            0x4D, 0x3B, 0xD3, 0xF2, 0x75, 0xEF, 0x4C, 0x8B, 0x14, 0x24, 0x4C, 0x8B, 0x5C, 0x24, 8,
            0x48, 0x83, 0xC4, 0x10, 0xF2, 0xC3];
        return code.StartsWith(body);
    }

    internal static bool ClassifyStackProbe(IReadOnlyList<Instruction> fn, out ulong tailTarget)
    {
        tailTarget = 0;
        if (fn.Count is < 4 or > 40) return false;
        var hasProbeMask = false;
        var hasPageTouch = false;
        ulong jmpTarget = 0;
        foreach (var ins in fn)
        {
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Int3) break;
            if (ins.SegmentPrefix == Iced.Intel.Register.GS
                && (ins.Op0Kind == Iced.Intel.OpKind.Memory || ins.Op1Kind == Iced.Intel.OpKind.Memory)
                && (long)ins.MemoryDisplacement64 == 0x10)
                return true;
            if (ins.SegmentPrefix == Iced.Intel.Register.FS
                && (ins.Op0Kind == Iced.Intel.OpKind.Memory || ins.Op1Kind == Iced.Intel.OpKind.Memory)
                && ins.MemoryDisplacement32 is 4 or 8)
                return true;
            if (ins.Mnemonic == Mnemonic.Sub && ins.Op0Kind == OpKind.Register && ins.Op0Register == Register.EAX
                && ins.Op1Kind is OpKind.Immediate32 or OpKind.Immediate16 && ins.GetImmediate(1) == 0x1000
                && fn.Any(i => i.Mnemonic == Mnemonic.Test && i.Op0Kind == OpKind.Memory && i.MemoryBase == Register.EAX))
                hasPageTouch = true;
            if (ins.Mnemonic == Iced.Intel.Mnemonic.And && ins.Op0Kind == Iced.Intel.OpKind.Register
                && ins.Op1Kind is Iced.Intel.OpKind.Immediate8 or Iced.Intel.OpKind.Immediate8to32 or Iced.Intel.OpKind.Immediate32
                && ins.GetImmediate(1) is 7 or 0xF)
                hasProbeMask = true;
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Jmp && ins.Op0Kind is Iced.Intel.OpKind.NearBranch32 or Iced.Intel.OpKind.NearBranch64)
            { jmpTarget = ins.NearBranchTarget; break; }
        }
        if (hasPageTouch) return true;
        if (hasProbeMask && fn.Any(i => i.Mnemonic == Iced.Intel.Mnemonic.Sbb) && jmpTarget != 0)
        { tailTarget = jmpTarget; return false; }
        return hasProbeMask && fn.Any(i => i.Mnemonic is Iced.Intel.Mnemonic.Lea) && fn.Any(i => i.Mnemonic is Iced.Intel.Mnemonic.Sbb);
    }

    internal static bool IsWin32CastClass(X64Disassembler disasm, ulong va)
    {
        for (var hop = 0; hop < 3; hop++)
        {
            var fn = disasm.Disassemble(va, 0x100).Instructions;
            if (fn.Count == 0) return false;
            if (fn.Count <= 2 && fn[0].Mnemonic == Iced.Intel.Mnemonic.Jmp && fn[0].Op0Kind is Iced.Intel.OpKind.NearBranch32 or Iced.Intel.OpKind.NearBranch64)
            { va = fn[0].NearBranchTarget; continue; }
            return IsWin32CastClassInstructions(fn);
        }
        return false;
    }

    internal static bool IsWin32CastClassInstructions(IReadOnlyList<Instruction> fn)
    {
        if (fn.Count is < 10 or > 40) return false;
        var readsArg0 = false;
        var readsArg1 = false;
        var testsArg0 = false;
        var readsDepth = false;
        var checksHierarchy = false;
        var returns = false;
        var callsOrTraps = false;
        foreach (var ins in fn)
        {
            if (ins.Op1Kind == OpKind.Memory && ins.MemoryBase == Register.EBP && ins.MemoryIndex == Register.None)
            {
                if ((long)ins.MemoryDisplacement32 == 8) readsArg0 = true;
                else if ((long)ins.MemoryDisplacement32 == 0xC) readsArg1 = true;
            }
            if (ins.Mnemonic == Mnemonic.Test && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register && ins.Op0Register == ins.Op1Register)
                testsArg0 = true;
            if (ins.MemorySize == MemorySize.UInt8 && ins.Op1Kind == OpKind.Memory && ins.MemoryIndex == Register.None
                && (long)ins.MemoryDisplacement32 >= 0x80)
                readsDepth = true;
            if (ins.Mnemonic == Mnemonic.Cmp && (ins.Op0Kind == OpKind.Memory || ins.Op1Kind == OpKind.Memory)
                && ins.MemoryIndexScale == 4 && unchecked((int)ins.MemoryDisplacement32) == -4)
                checksHierarchy = true;
            if (ins.Mnemonic is Mnemonic.Ret or Mnemonic.Retf) returns = true;
            if (ins.Mnemonic is Mnemonic.Call or Mnemonic.Int3) callsOrTraps = true;
        }
        return readsArg0 && readsArg1 && testsArg0 && readsDepth && checksHierarchy && returns && callsOrTraps;
    }

/// <summary>Whether every memory store in the body targets the frame (stack slots), so the
    /// helper cannot mutate managed state. Pushes are frame stores by construction.</summary>
    private static bool StoresOnlyToFrame(IReadOnlyList<Instruction> fn)
    {
        foreach (var ins in fn)
        {
            // Only actual stores count: cmp/test read their memory operand.
            if (ins.Op0Kind != OpKind.Memory) continue;
            if (ins.Mnemonic is not (Mnemonic.Mov or Mnemonic.Movaps or Mnemonic.Movups or Mnemonic.Movsd
                    or Mnemonic.Movss or Mnemonic.Movdqa or Mnemonic.Movdqu or Mnemonic.Inc or Mnemonic.Dec
                    or Mnemonic.Add or Mnemonic.Sub or Mnemonic.And or Mnemonic.Or or Mnemonic.Xor
                    or Mnemonic.Xchg or Mnemonic.Cmpxchg or Mnemonic.Xadd))
                continue;
            if (ins.MemoryIndex != Register.None) return false;
            if (BlockGraph.Normalize(ins.MemoryBase) is not (Register.RSP or Register.RBP)) return false;
        }
        return true;
    }

    /// <summary>
    /// Win64 castclass with hierarchy depth: <c>castclass(obj, klass, depth)</c>. The body reads
    /// <c>[obj]</c> for the object's klass, zero-extends the depth argument in <c>r8w</c>, calls the
    /// assignability routine, and on failure either takes a slow path or reaches a call+int3 throw
    /// tail; it never returns null for a failed cast (that is the IsInst shape) and writes nothing
    /// outside the frame. The byte test at a klass flag offset and the cached-pointer comparison at
    /// <c>[obj+0x10]</c> are the slow-path gate. Argument shape alone (a TypeInfo in rdx) is not
    /// treated as proof; this body shape is.
    /// </summary>
    internal static bool IsCastClassWithDepthInstructions(IReadOnlyList<Instruction> fn)
    {
        if (fn.Count is < 20 or > 90) return false;
        var readsObjectClass = false;
        var readsDepth = false;
        var calls = 0;
        var testsResult = false;
        var flagGate = false;
        var cachedPtrCompare = false;
        var throwTail = false;
        var returns = false;
        var returnsNull = false;
        for (var i = 0; i < fn.Count; i++)
        {
            var ins = fn[i];
            if (ins.Mnemonic == Mnemonic.Mov && ins.Op1Kind == OpKind.Memory
                && ins.MemoryBase == Register.RCX && ins.MemoryIndex == Register.None
                && ins.MemoryDisplacement64 == 0)
                readsObjectClass = true;
            if (ins.Mnemonic == Mnemonic.Movzx && ins.Op1Kind == OpKind.Register
                && ins.Op1Register == Register.R8W)
                readsDepth = true;
            if (ins.Mnemonic == Mnemonic.Call) calls++;
            if (ins.Mnemonic == Mnemonic.Test && ins.Op0Register == Register.RAX
                && ins.Op1Register == Register.RAX)
                testsResult = true;
            if (ins.Mnemonic == Mnemonic.Test && ins.Op0Kind == OpKind.Memory
                && ins.MemorySize == MemorySize.UInt8 && ins.MemoryIndex == Register.None
                && (long)ins.MemoryDisplacement64 is >= 0x120 and <= 0x150
                && ins.Op1Kind is OpKind.Immediate8 or OpKind.Immediate8to32
                && ins.GetImmediate(1) == 0x10)
                flagGate = true;
            if (ins.Mnemonic == Mnemonic.Cmp && ins.Op0Kind == OpKind.Memory
                && ins.MemoryIndex == Register.None && (long)ins.MemoryDisplacement64 == 0x10)
                cachedPtrCompare = true;
            if (ins.Mnemonic == Mnemonic.Int3 && i > 0 && fn[i - 1].Mnemonic == Mnemonic.Call)
                throwTail = true;
            if (ins.Mnemonic is Mnemonic.Ret or Mnemonic.Retf) returns = true;
            if (ins.Mnemonic == Mnemonic.Xor && ins.Op0Register == Register.EAX
                && ins.Op1Register == Register.EAX)
                returnsNull = true;
        }
        return readsObjectClass && readsDepth && calls >= 3 && testsResult && flagGate
            && cachedPtrCompare && throwTail && returns && !returnsNull && StoresOnlyToFrame(fn);
    }

    /// <summary>
    /// Class-initialisation helper that returns the klass: saves <c>rcx</c>, calls the runtime
    /// initialiser, throws through a call+int3 tail when the stored cctor-exception slot at
    /// <c>[klass+0xD8]</c> is set, otherwise returns the saved klass unchanged and writes nothing
    /// outside the frame. The slot check is either a direct <c>cmp [saved+0xD8],0</c> or the
    /// load-and-test form (<c>mov ecx,[saved+0xD8]; test ecx,ecx</c>) whose loaded handle feeds
    /// the throw tail; the test must immediately follow the load so no other value can be the
    /// one tested. Eliding it is the ClassInit contract; the result is the argument.
    /// </summary>
    internal static bool IsClassInitReturnsKlassInstructions(IReadOnlyList<Instruction> fn)
    {
        if (fn.Count is < 10 or > 45) return false;
        Register saved = Register.None;
        var calls = 0;
        var exceptionSlotCheck = false;
        var returnsSaved = false;
        var throwTail = false;
        var returns = false;
        for (var i = 0; i < fn.Count; i++)
        {
            var ins = fn[i];
            if (saved == Register.None && ins.Mnemonic == Mnemonic.Mov
                && ins.Op0Kind == OpKind.Register && ins.Op1Register == Register.RCX
                && BlockGraph.Normalize(ins.Op0Register) is Register.RBX or Register.RBP
                    or Register.RSI or Register.RDI or >= Register.R12 and <= Register.R15)
                saved = BlockGraph.Normalize(ins.Op0Register);
            if (ins.Mnemonic == Mnemonic.Call) calls++;
            if (saved != Register.None && ins.Mnemonic == Mnemonic.Cmp
                && ins.Op0Kind == OpKind.Memory && BlockGraph.Normalize(ins.MemoryBase) == saved
                && ins.MemoryIndex == Register.None && (long)ins.MemoryDisplacement64 == 0xD8
                && ins.Op1Kind is OpKind.Immediate8 or OpKind.Immediate8to32 or OpKind.Immediate8to64
                && ins.GetImmediate(1) == 0)
                exceptionSlotCheck = true;
            if (saved != Register.None && calls >= 1 && i + 1 < fn.Count
                && ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == OpKind.Register
                && BlockGraph.Normalize(ins.Op0Register) != saved
                && ins.Op1Kind == OpKind.Memory && BlockGraph.Normalize(ins.MemoryBase) == saved
                && ins.MemoryIndex == Register.None && (long)ins.MemoryDisplacement64 == 0xD8
                && ins.MemorySize.GetSize() is 4 or 8
                && fn[i + 1].Mnemonic == Mnemonic.Test
                && fn[i + 1].Op0Kind == OpKind.Register && fn[i + 1].Op1Kind == OpKind.Register
                && BlockGraph.Normalize(fn[i + 1].Op0Register) == BlockGraph.Normalize(ins.Op0Register)
                && BlockGraph.Normalize(fn[i + 1].Op1Register) == BlockGraph.Normalize(ins.Op0Register))
                exceptionSlotCheck = true;
            if (saved != Register.None && ins.Mnemonic == Mnemonic.Mov
                && ins.Op0Register == Register.RAX && ins.Op1Kind == OpKind.Register
                && BlockGraph.Normalize(ins.Op1Register) == saved)
                returnsSaved = true;
            if (ins.Mnemonic == Mnemonic.Int3 && i > 0 && fn[i - 1].Mnemonic == Mnemonic.Call)
                throwTail = true;
            if (ins.Mnemonic is Mnemonic.Ret or Mnemonic.Retf) returns = true;
        }
        return saved != Register.None && calls >= 2 && exceptionSlotCheck && returnsSaved
            && throwTail && returns && StoresOnlyToFrame(fn);
    }

    /// <summary>
    /// Bounded struct copy by size (the CRT memcpy shape): <c>dst</c> in rcx (also returned in
    /// rax), <c>src</c> in rdx, byte size in r8 dispatched at 15 through a jump table for the
    /// small cases. Scalar loads/stores stay in the <c>[src/dst+0..15]</c> window, the large-size
    /// path copies only through vector registers on dst/src-derived cursors, and there are no
    /// calls. The emitter still only reconstructs a copy whose constant size and exact struct
    /// type are proven on both sides; anything else declines to named residue.
    /// </summary>
    internal static bool IsStructCopyBySizeInstructions(IReadOnlyList<Instruction> fn)
    {
        if (fn.Count is < 15 or > 560) return false;
        var returnsDst = false;
        var boundsSize = false;
        var tableJump = false;
        var copies = 0;
        var rets = 0;
        foreach (var ins in fn)
        {
            if (ins.Mnemonic == Mnemonic.Call) return false;
            if (ins.Mnemonic == Mnemonic.Mov && ins.Op0Register == Register.RAX
                && ins.Op1Register == Register.RCX)
                returnsDst = true;
            if (ins.Mnemonic == Mnemonic.Cmp && ins.Op0Register == Register.R8
                && ins.Op1Kind is OpKind.Immediate8 or OpKind.Immediate8to32 or OpKind.Immediate8to64
                && ins.GetImmediate(1) == 0xF)
                boundsSize = true;
            if (ins.Mnemonic == Mnemonic.Jmp && ins.Op0Kind == OpKind.Register)
                tableJump = true;
            if (ins.Mnemonic is Mnemonic.Ret or Mnemonic.Retf) rets++;
            if (ins.Mnemonic == Mnemonic.Nop) continue; // multi-byte nop carries a dummy memory operand
            for (var op = 0; op < ins.OpCount; op++)
            {
                if (ins.GetOpKind(op) != OpKind.Memory || ins.IsIPRelativeMemoryOperand) continue;
                // Every access is through a dst/src/size-derived register: rcx/rax (dst),
                // rdx (src), r8 (size), r9-r11 (cursors and jump-table bases). A global or
                // frame access other than the frame itself declines.
                var baseReg = BlockGraph.Normalize(ins.MemoryBase);
                var index = BlockGraph.Normalize(ins.MemoryIndex);
                if (baseReg is Register.RSP or Register.RBP) continue;
                if (baseReg is not (Register.RCX or Register.RDX or Register.RAX
                        or Register.R8 or Register.R9 or Register.R10 or Register.R11))
                    return false;
                if (index is not (Register.None or Register.RCX or Register.RDX
                        or Register.R8 or Register.R9 or Register.R11))
                    return false;
                var disp = (long)ins.MemoryDisplacement64;
                var vector = ins.Mnemonic is Mnemonic.Movups or Mnemonic.Movaps
                    or Mnemonic.Movdqu or Mnemonic.Movdqa or Mnemonic.Vmovdqu or Mnemonic.Vmovdqa
                    or Mnemonic.Vmovups or Mnemonic.Vmovaps or Mnemonic.Vmovntdq or Mnemonic.Movntdq;
                if (ins.Mnemonic == Mnemonic.Lea) continue;
                if (index != Register.None)
                {
                    // Jump-table loads and cursor+size tail copies.
                    if ((disp is < -0x100 or > 0x70) && ins.MemoryIndexScale != 4) return false;
                    continue;
                }
                // Scalar accesses are the bounded small-size cases (window 0..15); the
                // large-size path copies through vector registers at wider displacements.
                if (vector ? disp is < -0x20 or > 0xE0 : disp is < 0 or > 15) return false;
                if (op == 0) copies++;
            }
        }
        return returnsDst && boundsSize && tableJump && copies >= 2 && rets >= 3;
    }

    internal static bool IsWin32CompareExchange(X64Disassembler disasm, ulong va)
    {
        for (var hop = 0; hop < 3; hop++)
        {
            var fn = disasm.Disassemble(va, 0x80).Instructions;
            if (fn.Count == 0) return false;
            if (fn.Count <= 2 && fn[0].Mnemonic == Iced.Intel.Mnemonic.Jmp && fn[0].Op0Kind is Iced.Intel.OpKind.NearBranch32 or Iced.Intel.OpKind.NearBranch64)
            { va = fn[0].NearBranchTarget; continue; }
            return IsWin32CompareExchangeInstructions(fn);
        }
        return false;
    }

    internal static bool IsWin32CompareExchangeInstructions(IReadOnlyList<Instruction> fn)
    {
        if (fn.Count is < 4 or > 28) return false;
        var hasLockCmpxchg = false;
        var hasRet = false;
        foreach (var ins in fn)
        {
            if (ins.Mnemonic == Mnemonic.Int3) break;
            if (ins.HasLockPrefix && ins.Mnemonic == Mnemonic.Cmpxchg) hasLockCmpxchg = true;
            if (ins.Mnemonic is Mnemonic.Ret or Mnemonic.Retf) hasRet = true;
        }
        return hasLockCmpxchg && hasRet;
    }

}
