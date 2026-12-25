using System.Collections.Concurrent;
using Iced.Intel;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Core.Lifting.Runtime;

/// <summary>Per-target call-site statistics gathered by <see cref="CallSiteScanner"/>.</summary>
public sealed class CallSiteStats
{
    public int Sites, WriteBarrierShape, FollowedByInt3, FollowedByTrap, RcxSetJustBefore, RdxFromTypeInfo, RcxLeaUsage, RaxUsedAfter, FollowedByIndirectCallAtRax, RcxLeaStack, RcxFromTypeInfo, Xmm0SetBefore, Xmm1SetBefore, FollowedByRad2Deg, FollowedByInitFlagWrite, MemZeroShape, RcxFromStringLiteral, RcxFromIl2CppType, RdxFromIl2CppType, RdxConst, ResultKlassUse, ResultByvalUse;
    // Trait-census additions: result consumed through a memory operand based on RAX
    // (lea/mov reg,[rax+disp]) which RaxUsedAfter does not see; constant-zero second
    // argument and constant third argument (memset(dst, 0, size) shape); stack-address
    // first argument within a small window rather than only immediately before the call.
    public int ResultDerefAfter, RdxConstZero, R8Const, RcxLeaStackWindow;
    public readonly ConcurrentDictionary<ulong, int> NextCalls = new();
    public void Inc(ref int field) => Interlocked.Increment(ref field);
}

/// <summary>
/// Scans the code of every metadata method and records, for each call target that is not itself a metadata
/// method, how it is called. Thresholds over these counts classify helpers on any Unity version.
/// </summary>
public static class CallSiteScanner
{
    public static ConcurrentDictionary<ulong, CallSiteStats> Scan(NativeSymbolizer sym, Disassembly.X64Disassembler disasm, NativeAbi abi = NativeAbi.Win64, IcfCrossCallerProfile? icfProfile = null)
    {
        var stats = new ConcurrentDictionary<ulong, CallSiteStats>();
        var syms = sym.Map.Symbols.Values.Where(s => s.MethodSpecIndex < 0).GroupBy(s => s.Va)
            .Select(g => g.OrderBy(s => s.MethodIndex).First()).OrderBy(s => s.Va).ToList();
        Parallel.ForEach(syms, callerSym =>
        {
            var fn = disasm.Disassemble(callerSym.Va, 0x4000);
            var ins = fn.Instructions;
            for (var i = 0; i < ins.Count; i++)
            {
                var isCall = ins[i].Mnemonic == Mnemonic.Call;
                var isTailJmp = !isCall && ins[i].Mnemonic == Mnemonic.Jmp
                    && ins[i].Op0Kind is OpKind.NearBranch64 or OpKind.NearBranch32
                    && (ins[i].NearBranchTarget < fn.StartVa || ins[i].NearBranchTarget >= fn.EndVa);
                if (!isCall && !isTailJmp) continue;
                if (ins[i].Op0Kind is not (OpKind.NearBranch64 or OpKind.NearBranch32)) continue;
                var target = ins[i].NearBranchTarget;
                if (sym.Map.SymbolAt(target) is not null)
                {
                    if (icfProfile is not null && sym.Map.CandidatesAt(target).Count > 1)
                        RecordFoldedCallSite(icfProfile, target, callerSym.MethodIndex, ins, i, sym, abi);
                    continue;
                }
                Record(stats.GetOrAdd(target, _ => new CallSiteStats()), ins, i, sym, ArgumentLocations.IntArg(0, abi), ArgumentLocations.IntArg(1, abi), isTailJmp, ArgumentLocations.IntArg(2, abi));
            }
        });
        return stats;
    }

    private static void RecordFoldedCallSite(
        IcfCrossCallerProfile profile, ulong targetVa, int callerMethodIndex, IReadOnlyList<Instruction> ins, int i, NativeSymbolizer sym, NativeAbi abi)
    {
        var fs = profile.GetOrAdd(targetVa);
        fs.Inc(ref fs.SiteCount);

        if ((uint)callerMethodIndex < (uint)sym.Metadata.Methods.Length)
        {
            var callerTd = sym.Metadata.Methods[callerMethodIndex].DeclaringType;
            if ((uint)callerTd < (uint)sym.Metadata.TypeDefinitions.Length)
            {
                fs.CallerTypeDefCounts.AddOrUpdate(callerTd, 1, static (_, c) => c + 1);
                var img = IcfResolver.ResolveImageIndex(sym.Metadata, callerTd);
                if (img >= 0) fs.CallerAssemblyCounts.AddOrUpdate(img, 1, static (_, c) => c + 1);
                var ns = sym.Metadata.GetString(sym.Metadata.TypeDefinitions[callerTd].NamespaceIndex);
                if (!string.IsNullOrEmpty(ns)) fs.CallerNamespaceCounts.AddOrUpdate(ns, 1, static (_, c) => c + 1);
            }
        }

        // Track post-receiver float parameter registers set shortly before call (bit i for arg pos i+1)
        if (abi != NativeAbi.Win32)
        {
            var floatMask = 0;
            for (var k = i - 1; k >= Math.Max(0, i - 6); k--)
            {
                var x = ins[k];
                if (x.FlowControl != FlowControl.Next) break;
                if (x.Op0Kind != OpKind.Register) continue;
                var full = x.Op0Register.GetFullRegister();
                if (full == Register.ZMM1) floatMask |= 1 << 0;
                else if (full == Register.ZMM2) floatMask |= 1 << 1;
                else if (full == Register.ZMM3) floatMask |= 1 << 2;
            }
            if (floatMask != 0)
                fs.ObservedFloatArgMaskCounts.AddOrUpdate(floatMask, 1, static (_, c) => c + 1);
        }

        // Track return register usage immediately following call
        var intUsed = false;
        var intOverwritten = false;
        var floatUsed = false;
        var floatOverwritten = false;
        for (var k = i + 1; k < Math.Min(ins.Count, i + 8); k++)
        {
            var x = ins[k];
            if (!floatUsed && !floatOverwritten)
            {
                if (ReadsFloatRet(x, abi)) { floatUsed = true; break; }
                if (WritesXmm0WithoutReading(x)) floatOverwritten = true;
            }
            if (!intUsed && !intOverwritten)
            {
                if (OverwritesRaxWithoutReading(x)) intOverwritten = true;
                else if (ReadsRax(x)) { intUsed = true; break; }
            }
            if (x.Mnemonic is Mnemonic.Call or Mnemonic.Jmp or Mnemonic.Ret or Mnemonic.Retf) break;
        }
        if (floatUsed) fs.Inc(ref fs.ReturnFloatUsedCount);
        else if (intUsed) fs.Inc(ref fs.ReturnIntUsedCount);
        else if (intOverwritten || floatOverwritten) fs.Inc(ref fs.ReturnUnusedCount);
    }

    private static bool ReadsRax(in Instruction x) =>
        (x.Op1Kind == OpKind.Register && x.Op1Register.GetFullRegister() == Register.RAX)
        || (x.Mnemonic == Mnemonic.Push && x.Op0Kind == OpKind.Register && x.Op0Register.GetFullRegister() == Register.RAX)
        || (x.Mnemonic is Mnemonic.Test or Mnemonic.Cmp && (
            (x.Op0Kind == OpKind.Register && x.Op0Register.GetFullRegister() == Register.RAX)
            || (x.Op1Kind == OpKind.Register && x.Op1Register.GetFullRegister() == Register.RAX)));

    private static bool ReadsFloatRet(in Instruction x, NativeAbi abi)
    {
        if (x.Op1Kind == OpKind.Register && x.Op1Register.GetFullRegister() == Register.ZMM0)
            return true;
        if (x.Op0Kind == OpKind.Register && x.Op0Register.GetFullRegister() == Register.ZMM0
            && x.Mnemonic is Mnemonic.Ucomiss or Mnemonic.Ucomisd or Mnemonic.Comiss or Mnemonic.Comisd
                or Mnemonic.Addss or Mnemonic.Addsd or Mnemonic.Subss or Mnemonic.Subsd
                or Mnemonic.Mulss or Mnemonic.Mulsd or Mnemonic.Divss or Mnemonic.Divsd)
            return true;
        if (abi == NativeAbi.Win32 && x.Mnemonic is Mnemonic.Fstp or Mnemonic.Fst or Mnemonic.Fadd or Mnemonic.Fmul or Mnemonic.Fsub or Mnemonic.Fdiv or Mnemonic.Fcomip or Mnemonic.Fucomip)
            return true;
        return false;
    }

    private static bool WritesXmm0WithoutReading(in Instruction x)
    {
        if (x.Op0Kind != OpKind.Register || x.Op0Register.GetFullRegister() != Register.ZMM0) return false;
        if (x.Mnemonic is Mnemonic.Xorps or Mnemonic.Xorpd or Mnemonic.Pxor && x.Op1Kind == OpKind.Register && x.Op1Register.GetFullRegister() == Register.ZMM0)
            return true;
        if (x.Mnemonic is not (Mnemonic.Movss or Mnemonic.Movsd or Mnemonic.Movaps or Mnemonic.Movups or Mnemonic.Cvtsi2ss or Mnemonic.Cvtsi2sd))
            return false;
        return x.Op1Kind != OpKind.Register || x.Op1Register.GetFullRegister() != Register.ZMM0;
    }

    private static void Record(CallSiteStats s, IReadOnlyList<Instruction> ins, int i, NativeSymbolizer sym, Register a0, Register a1, bool isTailJmp = false, Register a2 = Register.None)
    {
        var is32 = sym.Registration.Reader.PointerSize == 4;
        s.Inc(ref s.Sites);
        if (i + 1 < ins.Count && ins[i + 1].Mnemonic == Mnemonic.Int3) s.Inc(ref s.FollowedByInt3);
        // Cold trap blocks chain several no-return calls back to back (call A; call B; int3).
        // Clang emits no int3 after a no-return call: the next bytes are another trap call or nop padding.
        if (isTailJmp && (i + 1 >= ins.Count || ins[i + 1].Mnemonic is Mnemonic.Int3 or Mnemonic.Nop or Mnemonic.Ud2))
            s.Inc(ref s.FollowedByTrap);
        else if (!isTailJmp && (i + 1 >= ins.Count || ins[i + 1].Mnemonic is Mnemonic.Int3 or Mnemonic.Call or Mnemonic.Nop or Mnemonic.Ud2))
            s.Inc(ref s.FollowedByTrap);

        if (a0 != Register.None)
        {
            if (i > 0 && ins[i - 1].Op0Kind == OpKind.Register && ins[i - 1].Op0Register.GetFullRegister() == a0) s.Inc(ref s.RcxSetJustBefore);

            // Write barrier: `mov [B+D], r` and `lea rcx, [B+D]` among the preceding instructions.
            Instruction? lea = null;
            for (var k = i - 1; k >= Math.Max(0, i - 4); k--)
                if (ins[k].Mnemonic == Mnemonic.Lea && ins[k].Op0Register == a0 && !ins[k].IsIPRelativeMemoryOperand) { lea = ins[k]; break; }
            if (lea is { } l)
                for (var k = i - 1; k >= Math.Max(0, i - 5); k--)
                    if (ins[k].Mnemonic == Mnemonic.Mov && ins[k].Op0Kind == OpKind.Memory && ins[k].MemoryBase == l.MemoryBase && ins[k].MemorySize.GetSize() == 8
                        && ins[k].MemoryIndex == l.MemoryIndex && ins[k].MemoryDisplacement64 == l.MemoryDisplacement64 + LeaAdjust(ins, i, a0)) { s.Inc(ref s.WriteBarrierShape); break; }

            var a1Usage = SourceUsage(ins, i, a1, sym);
            if (a1Usage is { Kind: MetadataUsageKind.TypeInfo }) s.Inc(ref s.RdxFromTypeInfo);
            if (a1Usage is { Kind: MetadataUsageKind.Il2CppType }) s.Inc(ref s.RdxFromIl2CppType);
            var a0Usage = SourceUsage(ins, i, a0, sym);
            if (a0Usage is { Kind: MetadataUsageKind.TypeInfo }) s.Inc(ref s.RcxFromTypeInfo);
            if (a0Usage is { Kind: MetadataUsageKind.StringLiteral }) s.Inc(ref s.RcxFromStringLiteral);
            if (a0Usage is { Kind: MetadataUsageKind.Il2CppType }) s.Inc(ref s.RcxFromIl2CppType);
            if (a1 != Register.None && IsConstSetBefore(ins, i, a1)) s.Inc(ref s.RdxConst);
            if (a1 != Register.None && ConstValueBefore(ins, i, a1) == 0) s.Inc(ref s.RdxConstZero);
            if (a2 != Register.None && ConstValueBefore(ins, i, a2) is > 0) s.Inc(ref s.R8Const);
            for (var k = i - 1; k >= Math.Max(0, i - 6); k--)
            {
                if (ins[k].FlowControl != FlowControl.Next) break;
                if (ins[k].Op0Kind != OpKind.Register || ins[k].Op0Register.GetFullRegister() != a0) continue;
                if (ins[k].Mnemonic == Mnemonic.Lea && ins[k].MemoryBase == Register.RSP && ins[k].MemoryIndex == Register.None)
                    s.Inc(ref s.RcxLeaStackWindow);
                break;
            }
            var klassUse = ResultUsedAsKlass(ins, i);
            if (klassUse > 0) s.Inc(ref s.ResultKlassUse);
            if (klassUse == 2) s.Inc(ref s.ResultByvalUse);
            if (i > 0 && ins[i - 1].Mnemonic == Mnemonic.Lea && ins[i - 1].Op0Register == a0 && ins[i - 1].MemoryBase == Register.RSP)
                s.Inc(ref s.RcxLeaStack);
            var rcxUsage = false;
            for (var k = i - 1; k >= Math.Max(0, i - 3); k--)
            {
                if (ins[k].Mnemonic == Mnemonic.Call) break;
                if (ins[k].Op0Register == a0 && ins[k].IsIPRelativeMemoryOperand
                    && (ins[k].Mnemonic == Mnemonic.Lea && sym.TryGetUsage(ins[k].IPRelativeMemoryAddress, out _)
                        || ins[k].Mnemonic == Mnemonic.Mov && sym.TryGetUsage(sym.Registration.Reader.ReadPointer(ins[k].IPRelativeMemoryAddress), out _)))   // PIC: GOT slot → usage
                { s.Inc(ref s.RcxLeaUsage); rcxUsage = true; break; }
            }
            if (!rcxUsage && SourceUsage(ins, i, a0, sym, window: 6) is not null) s.Inc(ref s.RcxLeaUsage);
        }
        else
        {
            RecordWin32Args(s, ins, i, sym);
        }

        var xmm0Seen = false;
        var xmm1Seen = false;
        for (var k = i - 1; k >= Math.Max(0, i - 6); k--)
        {
            if (ins[k].Op0Kind != OpKind.Register) continue;
            var full = ins[k].Op0Register.GetFullRegister();
            if (!xmm0Seen && full == Register.ZMM0) { s.Inc(ref s.Xmm0SetBefore); xmm0Seen = true; }
            if (!xmm1Seen && full == Register.ZMM1) { s.Inc(ref s.Xmm1SetBefore); xmm1Seen = true; }
        }

        var flagCheckStart = i + 1;
        if (flagCheckStart < ins.Count && ins[flagCheckStart].Mnemonic == Mnemonic.Add
            && ins[flagCheckStart].Op0Kind == OpKind.Register && ins[flagCheckStart].Op0Register == Register.ESP)
            flagCheckStart++;
        if (flagCheckStart < ins.Count && ins[flagCheckStart].Mnemonic == Mnemonic.Mov && ins[flagCheckStart].MemorySize.GetSize() == 1
            && ins[flagCheckStart].Op1Kind is OpKind.Immediate8 or OpKind.Immediate32 && ins[flagCheckStart].GetImmediate(1) == 1)
        {
            var flagAddr = StaticAddr(ins[flagCheckStart], is32);
            if (flagAddr != 0 && sym.Registration.Reader.IsWritableData(flagAddr))
                s.Inc(ref s.FollowedByInitFlagWrite);
        }

        var raxSeen = false;
        var derefSeen = false;
        var resultHolders = new HashSet<Register> { Register.RAX };
        for (var k = i + 1; k < Math.Min(ins.Count, i + 10); k++)
        {
            if (k < i + 5 && ins[k].Mnemonic is Mnemonic.Mulss or Mnemonic.Vmulss)
            {
                var cAddr = StaticAddr(ins[k], is32);
                if (cAddr != 0)
                {
                    var fb = sym.Registration.Reader.Slice(cAddr, 4);
                    if (fb.Length == 4 && System.Buffers.Binary.BinaryPrimitives.ReadUInt32LittleEndian(fb) == 0x42652EE1u)
                        s.Inc(ref s.FollowedByRad2Deg);
                }
            }
            if (!raxSeen && OverwritesRaxWithoutReading(ins[k]))
            { raxSeen = true; }
            if (!derefSeen && ins[k].Op1Kind == OpKind.Memory && resultHolders.Contains(ins[k].MemoryBase.GetFullRegister())
                && ins[k].Mnemonic is Mnemonic.Mov or Mnemonic.Lea or Mnemonic.Movzx or Mnemonic.Movsx or Mnemonic.Cmp)
            { s.Inc(ref s.ResultDerefAfter); derefSeen = true; }
            if (ins[k].Mnemonic == Mnemonic.Mov && ins[k].Op0Kind == OpKind.Register
                && ins[k].Op1Kind == OpKind.Register && resultHolders.Contains(ins[k].Op1Register.GetFullRegister()))
                resultHolders.Add(ins[k].Op0Register.GetFullRegister());
            else if (ins[k].Op0Kind == OpKind.Register && resultHolders.Contains(ins[k].Op0Register.GetFullRegister())
                && ins[k].Mnemonic is not (Mnemonic.Cmp or Mnemonic.Test))
                resultHolders.Remove(ins[k].Op0Register.GetFullRegister());
            if (!raxSeen && ((ins[k].Op1Kind == OpKind.Register && ins[k].Op1Register.GetFullRegister() == Register.RAX)
                || (ins[k].Mnemonic == Mnemonic.Push && ins[k].Op0Kind == OpKind.Register && ins[k].Op0Register.GetFullRegister() == Register.RAX)
                || (ins[k].Mnemonic == Mnemonic.Test && ins[k].Op0Kind == OpKind.Register && ins[k].Op0Register.GetFullRegister() == Register.RAX)
                || (is32 && (ins[k].Op0Kind == OpKind.Memory || ins[k].Op1Kind == OpKind.Memory)
                    && (ins[k].MemoryBase.GetFullRegister() == Register.RAX || ins[k].MemoryIndex.GetFullRegister() == Register.RAX))))
            { s.Inc(ref s.RaxUsedAfter); raxSeen = true; }
            if (ins[k].Mnemonic is Mnemonic.Jmp or Mnemonic.Ret or Mnemonic.Retf) break;
            if (ins[k].Mnemonic == Mnemonic.Call)
            {
                if (ins[k].Op0Kind == OpKind.Memory && BlockGraph.Normalize(ins[k].MemoryBase) == Register.RAX && ins[k].MemoryDisplacement64 == 0)
                    s.Inc(ref s.FollowedByIndirectCallAtRax);
                if (ins[k].Op0Kind is OpKind.NearBranch64 or OpKind.NearBranch32) s.NextCalls.AddOrUpdate(ins[k].NearBranchTarget, 1, (_, n) => n + 1);
                break;
            }
        }
    }

    /// <summary>True when <paramref name="reg"/> is set to a small constant shortly before the call
    /// (<c>mov edx,1</c> / <c>xor edx,edx</c>), with no intervening write.</summary>
    /// <summary>Constant value <paramref name="reg"/> is set to shortly before the call, or null
    /// when the last write in the window is not a constant materialisation.</summary>
    private static long? ConstValueBefore(IReadOnlyList<Instruction> ins, int i, Register reg)
    {
        for (var k = i - 1; k >= Math.Max(0, i - 8); k--)
        {
            var x = ins[k];
            if (x.FlowControl != FlowControl.Next) return null;
            if (x.Op0Kind != OpKind.Register || x.Op0Register.GetFullRegister() != reg) continue;
            if (x.Mnemonic == Mnemonic.Mov && x.Op1Kind is OpKind.Immediate8 or OpKind.Immediate8to32
                or OpKind.Immediate32 or OpKind.Immediate32to64 or OpKind.Immediate64)
                return (long)x.GetImmediate(1);
            if (x.Mnemonic == Mnemonic.Xor && x.Op1Kind == OpKind.Register
                && x.Op1Register.GetFullRegister() == reg)
                return 0;
            return null;
        }
        return null;
    }

    private static bool IsConstSetBefore(IReadOnlyList<Instruction> ins, int i, Register reg)
    {
        for (var k = i - 1; k >= Math.Max(0, i - 6); k--)
        {
            var x = ins[k];
            if (x.FlowControl != FlowControl.Next) return false;
            if (x.Op0Kind != OpKind.Register || x.Op0Register.GetFullRegister() != reg) continue;
            return x.Mnemonic == Mnemonic.Mov && x.Op1Kind is OpKind.Immediate8 or OpKind.Immediate8to32 or OpKind.Immediate32
                || x.Mnemonic == Mnemonic.Xor && x.Op1Kind == OpKind.Register
                    && x.Op1Register.GetFullRegister() == reg;
        }
        return false;
    }

    /// <summary>
    /// True when the call result is consumed at a klass-descriptor offset shortly after the call:
    /// <c>lea rcx,[rax+20h]</c> (byval_arg), <c>mov reg,[rax+0B8h]</c> (static_fields),
    /// <c>mov reg,[rax+0C0h]</c> (rgctx_data), <c>mov reg,[rax+40h]</c> (element_class), or the
    /// same through one register copy of the result. A reflection Type object result is
    /// dereferenced as an object header / fields, never at these descriptor offsets, so this
    /// separates class-from-type from type-object where argument shape alone cannot.
    /// </summary>
    /// <returns>0 = no klass-descriptor use, 1 = descriptor-field load, 2 = byval_arg lea.</returns>
    private static int ResultUsedAsKlass(IReadOnlyList<Instruction> ins, int i)
    {
        var holders = new HashSet<Register> { Register.RAX };
        for (var k = i + 1; k < Math.Min(ins.Count, i + 12); k++)
        {
            var x = ins[k];
            if (x.FlowControl is FlowControl.Call or FlowControl.IndirectCall
                or FlowControl.Return or FlowControl.ConditionalBranch or FlowControl.UnconditionalBranch)
                return 0;
            if (x.Op1Kind == OpKind.Memory && x.MemoryIndex == Register.None
                && holders.Contains(x.MemoryBase.GetFullRegister()))
            {
                var disp = (long)x.MemoryDisplacement64;
                if (x.Mnemonic == Mnemonic.Lea && disp == 0x20) return 2;
                if (x.Mnemonic == Mnemonic.Mov && disp is 0xB8 or 0x98 or 0xC0 or 0xA0 or 0x40) return 1;
            }
            if (x.Op0Kind == OpKind.Register && x.Mnemonic == Mnemonic.Mov
                && x.Op1Kind == OpKind.Register && holders.Contains(x.Op1Register.GetFullRegister()))
                holders.Add(x.Op0Register.GetFullRegister());
            else if (x.Op0Kind == OpKind.Register && holders.Contains(x.Op0Register.GetFullRegister())
                && x.Mnemonic is not (Mnemonic.Cmp or Mnemonic.Test))
                holders.Remove(x.Op0Register.GetFullRegister());
            if (holders.Count == 0) return 0;
        }
        return 0;
    }

    private static bool OverwritesRaxWithoutReading(in Instruction ins)
    {
        if (ins.Op0Kind != OpKind.Register || ins.Op0Register.GetFullRegister() != Register.RAX) return false;
        if (ins.Mnemonic == Mnemonic.Xor && ins.Op1Kind == OpKind.Register && ins.Op1Register.GetFullRegister() == Register.RAX) return true;
        if (ins.Mnemonic is not (Mnemonic.Mov or Mnemonic.Movzx or Mnemonic.Movsx or Mnemonic.Lea)) return false;
        if (ins.Op1Kind == OpKind.Register && ins.Op1Register.GetFullRegister() == Register.RAX) return false;
        if (ins.Op1Kind == OpKind.Memory && (ins.MemoryBase.GetFullRegister() == Register.RAX || ins.MemoryIndex.GetFullRegister() == Register.RAX)) return false;
        return true;
    }

    private static ulong StaticAddr(in Instruction ins, bool is32)
    {
        if (ins.IsIPRelativeMemoryOperand) return ins.IPRelativeMemoryAddress;
        if (is32 && ins.MemoryBase == Register.None && ins.MemoryIndex == Register.None && ins.MemoryDisplacement32 != 0)
            return ins.MemoryDisplacement32;
        return 0;
    }

    private static void RecordWin32Args(CallSiteStats s, IReadOnlyList<Instruction> ins, int i, NativeSymbolizer sym)
    {
        // Collect up to 3 most-recent `push` arguments immediately preceding the call.
        Span<int> pushes = [-1, -1, -1];
        var pushCount = 0;
        for (var k = i - 1; k >= Math.Max(0, i - 10) && pushCount < 3; k--)
        {
            var x = ins[k];
            if (x.FlowControl != FlowControl.Next) break;
            if (x.Mnemonic == Mnemonic.Push) pushes[pushCount++] = k;
        }
        if (pushCount == 0) return;

        var p0 = pushes[0];
        s.Inc(ref s.RcxSetJustBefore);

        // arg0 usage: `push imm32` (MetadataInit) or `push dword ptr [TypeInfo]` / `mov r,[TypeInfo]; push r` (ObjectNew).
        var push0 = ins[p0];
        if (push0.Op0Kind is OpKind.Immediate32 or OpKind.Immediate8to32 && sym.TryGetUsage(unchecked((uint)push0.GetImmediate(0)), out _))
        {
            s.Inc(ref s.RcxLeaUsage);
        }
        else if (push0.Op0Kind == OpKind.Memory && push0.MemoryBase == Register.None && push0.MemoryIndex == Register.None
            && sym.TryGetUsage(push0.MemoryDisplacement32, out var pu))
        {
            s.Inc(ref s.RcxLeaUsage);
            if (pu.Kind == MetadataUsageKind.TypeInfo) s.Inc(ref s.RcxFromTypeInfo);
        }
        else if (push0.Op0Kind == OpKind.Register)
        {
            var r0 = push0.Op0Register.GetFullRegister();
            var srcU = SourceUsage(ins, p0, r0, sym, window: 6);
            if (srcU is { Kind: MetadataUsageKind.TypeInfo })
            {
                s.Inc(ref s.RcxLeaUsage);
                s.Inc(ref s.RcxFromTypeInfo);
            }
            else if (srcU is not null)
            {
                s.Inc(ref s.RcxLeaUsage);
            }

            // WriteBarrier: `mov [B+D], val; lea r, [B+D]; push r; call` OR `push ptrReg; mov [ptrReg], val; call`
            Instruction? lea = null;
            for (var k = p0 - 1; k >= Math.Max(0, p0 - 4); k--)
            {
                if (ins[k].FlowControl != FlowControl.Next) break;
                if (ins[k].Op0Kind == OpKind.Register && ins[k].Op0Register.GetFullRegister() == r0)
                {
                    if (ins[k].Mnemonic == Mnemonic.Lea && ins[k].MemoryBase != Register.None) lea = ins[k];
                    break;
                }
            }
            var wbar = false;
            if (lea is { } l)
            {
                if (l.MemoryBase is Register.EBP or Register.ESP && l.MemoryIndex == Register.None)
                    s.Inc(ref s.RcxLeaStack);
                for (var k = i - 1; k >= Math.Max(0, i - 7); k--)
                {
                    if (ins[k].Mnemonic == Mnemonic.Mov && ins[k].Op0Kind == OpKind.Memory && ins[k].MemorySize.GetSize() == 4
                        && ins[k].MemoryBase == l.MemoryBase && ins[k].MemoryIndex == l.MemoryIndex
                        && ins[k].MemoryDisplacement32 == l.MemoryDisplacement32)
                    { wbar = true; break; }
                }
            }
            else
            {
                for (var k = i - 1; k >= Math.Max(0, p0 - 3); k--)
                {
                    if (ins[k].Mnemonic == Mnemonic.Mov && ins[k].Op0Kind == OpKind.Memory && ins[k].MemorySize.GetSize() == 4
                        && ins[k].MemoryBase.GetFullRegister() == r0 && ins[k].MemoryIndex == Register.None && ins[k].MemoryDisplacement32 == 0)
                    { wbar = true; break; }
                }
            }
            if (wbar) s.Inc(ref s.WriteBarrierShape);
        }

        // arg1 (`pushes[1]`): Cast TypeInfo, or MemZero (dst=&stack, arg1=0, arg2=constSize)
        if (pushCount >= 2)
        {
            var p1 = pushes[1];
            var push1 = ins[p1];
            if (push1.Op0Kind == OpKind.Memory && push1.MemoryBase == Register.None && push1.MemoryIndex == Register.None
                && sym.TryGetUsage(push1.MemoryDisplacement32, out var pu1) && pu1.Kind == MetadataUsageKind.TypeInfo)
                s.Inc(ref s.RdxFromTypeInfo);
            else if (push1.Op0Kind == OpKind.Register && SourceUsage(ins, p1, push1.Op0Register.GetFullRegister(), sym, window: 6) is { Kind: MetadataUsageKind.TypeInfo })
                s.Inc(ref s.RdxFromTypeInfo);

            if (pushCount >= 3 && push0.Op0Kind == OpKind.Register && IsConstPush(push1, 0) && IsConstPush(ins[pushes[2]])
                && push0.Op0Register.GetFullRegister() is var dstR)
            {
                for (var k = p0 - 1; k >= Math.Max(0, p0 - 4); k--)
                {
                    if (ins[k].Mnemonic == Mnemonic.Lea && ins[k].Op0Register.GetFullRegister() == dstR)
                    {
                        s.Inc(ref s.MemZeroShape);
                        break;
                    }
                    if (ins[k].Op0Kind == OpKind.Register && ins[k].Op0Register.GetFullRegister() == dstR) break;
                }
            }
        }
    }

    private static bool IsConstPush(in Instruction ins, ulong? requiredValue = null)
    {
        if (ins.Op0Kind is not (OpKind.Immediate8 or OpKind.Immediate8to32 or OpKind.Immediate32 or OpKind.Immediate16))
            return false;
        return requiredValue is null || ins.GetImmediate(0) == requiredValue.Value;
    }

    /// <summary>Clang splits the barrier address: <c>lea rdi, [rax+rcx*8]; add rdi, 20h</c>. Sum of such adds before the call.</summary>
    private static ulong LeaAdjust(IReadOnlyList<Instruction> ins, int call, Register a0)
    {
        ulong sum = 0;
        for (var k = call - 1; k >= Math.Max(0, call - 4); k--)
        {
            if (ins[k].Mnemonic == Mnemonic.Lea && ins[k].Op0Register == a0) break;
            if (ins[k].Mnemonic == Mnemonic.Add && ins[k].Op0Kind == OpKind.Register && ins[k].Op0Register == a0 && ins[k].Op1Kind != OpKind.Register)
                sum += ins[k].GetImmediate(1);
        }
        return sum;
    }

    /// <summary>Runtime-metadata usage a register was loaded from shortly before index <paramref name="i"/> (one reg→reg hop).</summary>
    public static MetadataUsage? SourceUsage(IReadOnlyList<Instruction> ins, int i, Register reg, NativeSymbolizer sym, int window = 8)
    {
        var deref = false;   // PIC: `mov rdi, [rip+GOT]; mov rdi, [rdi]` - the GOT slot points at the usage global
        for (var k = i - 1; k >= Math.Max(0, i - window); k--)
        {
            var x = ins[k];
            if (x.Mnemonic == Mnemonic.Call) return null;
            if (x.Op0Kind != OpKind.Register || x.Op0Register.GetFullRegister() != reg) continue;
            if (x.Mnemonic is Mnemonic.Mov or Mnemonic.Lea)
            {
                var addr = StaticAddr(x, sym.Registration.Reader.PointerSize == 4);
                if (addr != 0)
                {
                    if (sym.TryGetUsage(addr, out var u)) return u;
                    if (deref && x.Mnemonic == Mnemonic.Mov && sym.TryGetUsage(sym.Registration.Reader.ReadPointer(addr), out var gu)) return gu;
                    return null;
                }
            }
            if (x.Mnemonic == Mnemonic.Mov && x.Op1Kind == OpKind.Immediate32 && sym.Registration.Reader.PointerSize == 4
                && sym.TryGetUsage(unchecked((uint)x.GetImmediate(1)), out var immU))
                return immU;
            if (x.Mnemonic == Mnemonic.Mov && x.Op1Kind == OpKind.Register) { reg = x.Op1Register.GetFullRegister(); continue; }
            if (!deref && x.Mnemonic == Mnemonic.Mov && x.Op1Kind == OpKind.Memory && x.MemoryIndex == Register.None && x.MemoryDisplacement64 == 0
                && x.MemoryBase != Register.RIP) { reg = x.MemoryBase.GetFullRegister(); deref = true; continue; }
            return null;
        }
        return null;
    }
}
