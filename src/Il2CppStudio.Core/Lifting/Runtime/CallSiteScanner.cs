using System.Collections.Concurrent;
using Iced.Intel;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Diagnostics;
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
    // Direct use-pattern evidence (Win64): each counter is a conjunction of two independent
    // site facts, never a single trait. GuardNullThrow/GuardBoundsThrow: a zero test or an
    // unsigned compare against the array-length field branches to (or falls through to) this
    // call immediately followed by a trap. AllocatorPattern: arg0 is the content of a
    // type-info slot and the result becomes arg0 of a constructor of that same class within
    // 12 instructions. IcallResolverPattern: arg0 is the address of a member-name string
    // that resolves to an internal-call method and the result is tested or cached in a static global.
    // SlotAddressArg: arg0 is the address of a metadata slot (lea), not its content.
    public int GuardNullThrow, GuardBoundsThrow, AllocatorPattern, IcallResolverPattern, SlotAddressArg;
    public readonly ConcurrentDictionary<ulong, int> NextCalls = new();
    public void Inc(ref int field) => Interlocked.Increment(ref field);
}

/// <summary>
/// Scans the code of every metadata method and records, for each call target that is not itself a metadata
/// method, how it is called. Thresholds over these counts classify helpers on any Unity version.
/// </summary>
public static class CallSiteScanner
{
    public static ConcurrentDictionary<ulong, CallSiteStats> Scan(NativeSymbolizer sym, Disassembly.X64Disassembler disasm, NativeAbi abi = NativeAbi.Win64, IcfCrossCallerProfile? icfProfile = null,
        Func<string, int>? resolveInternalCall = null)
    {
        var stats = new ConcurrentDictionary<ulong, CallSiteStats>();
        var syms = sym.Map.Symbols.Values.Where(s => s.MethodSpecIndex < 0).GroupBy(s => s.Va)
            .Select(g => g.OrderBy(s => s.MethodIndex).First()).OrderBy(s => s.Va).ToList();
        Parallel.ForEach(syms, callerSym =>
        {
            var fn = disasm.Disassemble(callerSym.Va, 0x4000);
            var ins = fn.Instructions;
            // Conditional-branch origins by target, for guard-thrower sites whose trap block
            // sits out of line: the branch into the call is the guard, wherever it lives.
            Dictionary<ulong, List<int>>? branchOrigins = null;
            if (abi == NativeAbi.Win64)
            {
                branchOrigins = [];
                for (var b = 0; b < ins.Count; b++)
                    if (ins[b].FlowControl == FlowControl.ConditionalBranch
                        && ins[b].Op0Kind is OpKind.NearBranch64 or OpKind.NearBranch32)
                    {
                        if (!branchOrigins.TryGetValue(ins[b].NearBranchTarget, out var list))
                            branchOrigins[ins[b].NearBranchTarget] = list = [];
                        list.Add(b);
                    }
            }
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
                Record(stats.GetOrAdd(target, _ => new CallSiteStats()), ins, i, sym, ArgumentLocations.IntArg(0, abi), ArgumentLocations.IntArg(1, abi), isTailJmp, ArgumentLocations.IntArg(2, abi),
                    branchOrigins, resolveInternalCall);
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

    private static void Record(CallSiteStats s, IReadOnlyList<Instruction> ins, int i, NativeSymbolizer sym, Register a0, Register a1, bool isTailJmp = false, Register a2 = Register.None,
        Dictionary<ulong, List<int>>? branchOrigins = null, Func<string, int>? resolveInternalCall = null)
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

        var (xmm0Seen, xmm1Seen) = XmmArgsSetBefore(ins, i);
        if (xmm0Seen) s.Inc(ref s.Xmm0SetBefore);
        if (xmm1Seen) s.Inc(ref s.Xmm1SetBefore);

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

        if (a0 == Register.RCX && !isTailJmp)
            RecordUsePatterns(s, ins, i, sym, branchOrigins, resolveInternalCall);
    }

    /// <summary>
    /// Whether XMM0 / XMM1 were written in the few instructions immediately
    /// before the call at <paramref name="i"/>. The scan stops at any
    /// control-flow instruction: a write before an intervening call set up
    /// that call's argument, and the volatile register does not survive it,
    /// so it is no evidence this call takes a second float argument (the
    /// one-argument inverse-cosine shape after a two-argument minimum call
    /// was misread as the two-argument arctangent).
    /// </summary>
    internal static (bool Xmm0, bool Xmm1) XmmArgsSetBefore(IReadOnlyList<Instruction> ins, int i)
    {
        var xmm0Seen = false;
        var xmm1Seen = false;
        for (var k = i - 1; k >= Math.Max(0, i - 6); k--)
        {
            if (ins[k].FlowControl != FlowControl.Next) break;
            if (ins[k].Op0Kind != OpKind.Register) continue;
            var full = ins[k].Op0Register.GetFullRegister();
            if (full == Register.ZMM0) xmm0Seen = true;
            if (full == Register.ZMM1) xmm1Seen = true;
        }
        return (xmm0Seen, xmm1Seen);
    }

    /// <summary>
    /// Direct use-pattern evidence for one Win64 call site. Every counter conjoins the
    /// argument/result shape with an independent second fact (trap behind the call,
    /// same-class constructor consuming the result, member name resolving to an
    /// internal-call method), so no single trait can name a helper.
    /// </summary>
    private static void RecordUsePatterns(CallSiteStats s, IReadOnlyList<Instruction> ins, int i,
        NativeSymbolizer sym, Dictionary<ulong, List<int>>? branchOrigins, Func<string, int>? resolveInternalCall)
    {
        // Guard throwers: the trap byte behind the call is the noreturn proof; the guard
        // branch into (or over) the call is the check that failed.
        if (i + 1 < ins.Count && ins[i + 1].Mnemonic == Mnemonic.Int3)
        {
            if (IsGuardTrap(ins, i, branchOrigins, nullGuard: true)) s.Inc(ref s.GuardNullThrow);
            else if (IsGuardTrap(ins, i, branchOrigins, nullGuard: false)) s.Inc(ref s.GuardBoundsThrow);
            else if (ShapeCounters.Enabled)
            {
                // Unrecognized trap shape, for guard-recognition coverage work.
                var fallthrough = i >= 1 && ins[i - 1].FlowControl == FlowControl.ConditionalBranch
                    ? $"{ins[i - 1].Mnemonic}/{(i >= 2 ? ins[i - 2].Mnemonic : Mnemonic.INVALID)}" : "none";
                var origin = branchOrigins is not null && branchOrigins.TryGetValue(ins[i].IP, out var origins)
                    && origins.Count > 0
                    ? $"{ins[origins[0]].Mnemonic}/{(origins[0] >= 1 ? ins[origins[0] - 1].Mnemonic : Mnemonic.INVALID)}"
                    : "none";
                ShapeCounters.Hit($"guard-miss:fallthrough-{fallthrough}:origin-{origin}");
            }
        }

        var arg0Write = LastWriteBefore(ins, i, Register.RCX, window: 4);
        if (arg0Write < 0) return;
        var w = ins[arg0Write];

        // Metadata initializer: arg0 is the address of a metadata slot. Every other
        // helper family receives slot content, so the lea itself discriminates.
        if (w.Mnemonic == Mnemonic.Lea && w.IsIPRelativeMemoryOperand
            && sym.TryGetUsage(w.IPRelativeMemoryAddress, out _))
            s.Inc(ref s.SlotAddressArg);
        else if (w.Mnemonic == Mnemonic.Mov && w.Op1Kind == OpKind.Immediate64
            && sym.TryGetUsage(w.GetImmediate(1), out _))
            s.Inc(ref s.SlotAddressArg);

        // Allocator: arg0 is type-info slot content and the result is constructed by a
        // constructor of that same class shortly after.
        if (TypeInfoContentClass(ins, arg0Write, sym) is >= 0 and var classDef
            && ResultConstructedBySameClass(ins, i, sym, classDef))
            s.Inc(ref s.AllocatorPattern);

        // Internal-call resolver: arg0 is a member-name string that resolves to an
        // internal-call method, and the result is tested or cached in a static global
        // within the next few instructions (codegen vintages differ on which). A
        // reporter that receives the same string returns nothing, so consuming the
        // result as a function pointer separates them.
        if (resolveInternalCall is not null
            && w.Mnemonic == Mnemonic.Lea && w.IsIPRelativeMemoryOperand
            && !sym.TryGetUsage(w.IPRelativeMemoryAddress, out _))
        {
            var text = sym.Registration.Reader.ReadCString(w.IPRelativeMemoryAddress, 256);
            var memberName = text is not null && text.Contains("::", StringComparison.Ordinal)
                && text.All(c => c is >= ' ' and <= '~');
            var tested = ResultTestedOrCachedSoon(ins, i);
            if (ShapeCounters.Enabled && memberName)
            {
                ShapeCounters.Hit($"icall-pattern:member-name:tested-{tested}:resolved-{resolveInternalCall(text!) >= 0}");
                var next = i + 1 < ins.Count ? ins[i + 1].Mnemonic : Mnemonic.INVALID;
                var next2 = i + 2 < ins.Count ? ins[i + 2].Mnemonic : Mnemonic.INVALID;
                ShapeCounters.Hit($"icall-pattern:next-{next}-{next2}");
            }
            if (memberName && tested && resolveInternalCall(text!) >= 0)
                s.Inc(ref s.IcallResolverPattern);
        }
    }

    /// <summary>True when the call result (tracked through register copies) is
    /// zero-tested or stored to a static global within six instructions, before any
    /// control transfer. The store is the resolver cache write; a void reporter has
    /// no result to cache.</summary>
    private static bool ResultTestedOrCachedSoon(IReadOnlyList<Instruction> ins, int i)
    {
        var holders = new HashSet<Register> { Register.RAX };
        for (var k = i + 1; k < Math.Min(ins.Count, i + 7); k++)
        {
            var x = ins[k];
            if (x.Mnemonic == Mnemonic.Mov && x.Op0Kind == OpKind.Memory && x.IsIPRelativeMemoryOperand
                && x.MemorySize.GetSize() == 8 && x.Op1Kind == OpKind.Register
                && holders.Contains(x.Op1Register.GetFullRegister()))
                return true;
            if (x.Mnemonic == Mnemonic.Test && x.Op0Kind == OpKind.Register && x.Op1Kind == OpKind.Register
                && holders.Contains(x.Op0Register.GetFullRegister())
                && x.Op0Register.GetFullRegister() == x.Op1Register.GetFullRegister())
                return true;
            if (x.Mnemonic == Mnemonic.Cmp && x.Op0Kind == OpKind.Register
                && holders.Contains(x.Op0Register.GetFullRegister())
                && x.Op1Kind is OpKind.Immediate8 or OpKind.Immediate32 or OpKind.Immediate32to64 or OpKind.Immediate64
                && x.GetImmediate(1) == 0)
                return true;
            if (x.FlowControl != FlowControl.Next) return false;
            if (x.Mnemonic == Mnemonic.Mov && x.Op0Kind == OpKind.Register && x.Op1Kind == OpKind.Register
                && holders.Contains(x.Op1Register.GetFullRegister()))
                holders.Add(x.Op0Register.GetFullRegister());
            else if (x.Op0Kind == OpKind.Register && holders.Contains(x.Op0Register.GetFullRegister())
                && x.Mnemonic is not (Mnemonic.Test or Mnemonic.Cmp))
                holders.Remove(x.Op0Register.GetFullRegister());
            if (holders.Count == 0) return false;
        }
        return false;
    }

    /// <summary>Index of the last write to <paramref name="reg"/> within the window before
    /// <paramref name="i"/>, or -1 when a control transfer intervenes or none is visible.</summary>
    private static int LastWriteBefore(IReadOnlyList<Instruction> ins, int i, Register reg, int window)
    {
        for (var k = i - 1; k >= Math.Max(0, i - window); k--)
        {
            if (ins[k].FlowControl != FlowControl.Next) return -1;
            if (ins[k].Op0Kind == OpKind.Register && ins[k].Op0Register.GetFullRegister() == reg
                && ins[k].Mnemonic is not (Mnemonic.Test or Mnemonic.Cmp))
                return k;
        }
        return -1;
    }

    /// <summary>
    /// Type-definition index when the write at <paramref name="k"/> loads arg0 with the
    /// content of a type-info metadata slot (<c>mov rcx,[slot]</c>, optionally through one
    /// register copy), else -1. A lea of the slot is its address, not content, and declines.
    /// </summary>
    private static int TypeInfoContentClass(IReadOnlyList<Instruction> ins, int k, NativeSymbolizer sym)
    {
        var w = ins[k];
        if (w.Mnemonic == Mnemonic.Mov && w.Op1Kind == OpKind.Register)
        {
            var hop = LastWriteBefore(ins, k, w.Op1Register.GetFullRegister(), window: 6);
            if (hop < 0) return -1;
            w = ins[hop];
        }
        if (w.Mnemonic != Mnemonic.Mov || !w.IsIPRelativeMemoryOperand) return -1;
        if (!sym.TryGetUsage(w.IPRelativeMemoryAddress, out var usage)
            || usage.Kind != MetadataUsageKind.TypeInfo) return -1;
        return sym.Registration.TryGetType(usage.Index, out var type)
            ? sym.Names.ResolveTypeDefIndex(type) : -1;
    }

    /// <summary>
    /// True when, within 12 instructions after the call at <paramref name="i"/>, the result
    /// (tracked through register copies) is arg0 of a call to a constructor whose declaring
    /// type is <paramref name="classDef"/>. Any intervening call or control transfer ends
    /// the window: the construction must be the allocation's own next step.
    /// </summary>
    private static bool ResultConstructedBySameClass(IReadOnlyList<Instruction> ins, int i,
        NativeSymbolizer sym, int classDef)
    {
        var holders = new HashSet<Register> { Register.RAX };
        for (var k = i + 1; k < Math.Min(ins.Count, i + 13); k++)
        {
            var x = ins[k];
            if (x.Mnemonic == Mnemonic.Call && x.Op0Kind is OpKind.NearBranch64 or OpKind.NearBranch32)
            {
                if (!holders.Contains(Register.RCX)) return false;
                foreach (var candidate in sym.Map.CandidatesAt(x.NearBranchTarget))
                {
                    if ((uint)candidate.MethodIndex >= (uint)sym.Metadata.Methods.Length) continue;
                    var method = sym.Metadata.Methods[candidate.MethodIndex];
                    if (method.DeclaringType == classDef
                        && sym.Metadata.GetString(method.NameIndex) == ".ctor")
                        return true;
                }
                return false;
            }
            if (x.FlowControl != FlowControl.Next) return false;
            if (x.Mnemonic == Mnemonic.Mov && x.Op0Kind == OpKind.Register && x.Op1Kind == OpKind.Register
                && holders.Contains(x.Op1Register.GetFullRegister()))
                holders.Add(x.Op0Register.GetFullRegister());
            else if (x.Op0Kind == OpKind.Register && holders.Contains(x.Op0Register.GetFullRegister())
                && x.Mnemonic is not (Mnemonic.Cmp or Mnemonic.Test))
                holders.Remove(x.Op0Register.GetFullRegister());
            if (holders.Count == 0) return false;
        }
        return false;
    }

    /// <summary>
    /// True when the trap call at <paramref name="i"/> (already known to be followed by a
    /// trap byte) is reached only on guard failure: either a conditional branch targets the
    /// call directly, or the branch skips over the call+trap pair, and the instruction
    /// feeding the branch is the guard comparison — a pointer zero test for the null
    /// thrower, an unsigned compare against the array-length field for the bounds thrower.
    /// </summary>
    internal static bool IsGuardTrap(IReadOnlyList<Instruction> ins, int i,
        Dictionary<ulong, List<int>>? branchOrigins, bool nullGuard)
    {
        if (i + 1 >= ins.Count || ins[i + 1].Mnemonic != Mnemonic.Int3) return false;
        // Fallthrough form: <guard cmp>; j<pass> after-trap; call F; int3; after-trap:
        if (i >= 2 && ins[i - 1].FlowControl == FlowControl.ConditionalBranch
            && i + 2 < ins.Count && ins[i - 1].NearBranchTarget == ins[i + 2].IP
            && GuardCompareMatches(ins, i - 2, nullGuard, branchTakenOnFailure: false, ins[i - 1].Mnemonic))
            return true;
        // Out-of-line form: <guard cmp>; j<fail> trap; ...; trap: call F; int3
        if (branchOrigins is not null && branchOrigins.TryGetValue(ins[i].IP, out var origins))
            foreach (var b in origins)
                if (b >= 1 && GuardCompareMatches(ins, b - 1, nullGuard, branchTakenOnFailure: true, ins[b].Mnemonic))
                    return true;
        return false;
    }

    private static bool GuardCompareMatches(IReadOnlyList<Instruction> ins, int cmpIndex, bool nullGuard,
        bool branchTakenOnFailure, Mnemonic branch)
    {
        if (cmpIndex < 0) return false;
        var cmp = ins[cmpIndex];
        if (nullGuard)
        {
            var zeroTest = cmp.Mnemonic == Mnemonic.Test && cmp.Op0Kind == OpKind.Register
                    && cmp.Op1Kind == OpKind.Register
                    && cmp.Op0Register.GetFullRegister() == cmp.Op1Register.GetFullRegister()
                || cmp.Mnemonic == Mnemonic.Cmp && cmp.Op0Kind == OpKind.Register
                    && cmp.Op1Kind is OpKind.Immediate8 or OpKind.Immediate32 or OpKind.Immediate32to64 or OpKind.Immediate64
                    && cmp.GetImmediate(1) == 0;
            // Failure is the zero outcome: je taken to the trap, or jne skipping over it.
            return zeroTest && branch == (branchTakenOnFailure ? Mnemonic.Je : Mnemonic.Jne);
        }
        // Bounds: unsigned compare of an index against the array-length field at offset
        // 0x18, directly as a memory operand or through a register loaded from it.
        if (cmp.Mnemonic != Mnemonic.Cmp) return false;
        var lengthOnRight = IsArrayLengthOperand(ins, cmpIndex, operand: 1);
        var lengthOnLeft = IsArrayLengthOperand(ins, cmpIndex, operand: 0);
        if (lengthOnRight == lengthOnLeft) return false;
        // Failure is index >= length. With length on the right (cmp index, length) that is
        // the above-or-equal outcome; with length on the left (cmp length, index) it is
        // below-or-equal. The pass branch is the exact complement.
        var failure = lengthOnRight ? Mnemonic.Jae : Mnemonic.Jbe;
        var pass = lengthOnRight ? Mnemonic.Jb : Mnemonic.Ja;
        return branch == (branchTakenOnFailure ? failure : pass);
    }

    private static bool IsArrayLengthOperand(IReadOnlyList<Instruction> ins, int cmpIndex, int operand)
    {
        var cmp = ins[cmpIndex];
        var kind = operand == 0 ? cmp.Op0Kind : cmp.Op1Kind;
        if (kind == OpKind.Memory)
            return cmp.MemoryBase != Register.None && cmp.MemoryBase != Register.RIP
                && cmp.MemoryIndex == Register.None && cmp.MemoryDisplacement64 == 0x18;
        if (kind != OpKind.Register) return false;
        var reg = (operand == 0 ? cmp.Op0Register : cmp.Op1Register).GetFullRegister();
        var load = LastWriteBefore(ins, cmpIndex, reg, window: 4);
        if (load < 0) return false;
        var w = ins[load];
        return w.Mnemonic is Mnemonic.Mov or Mnemonic.Movzx
            && w.Op1Kind == OpKind.Memory && w.MemoryBase != Register.None && w.MemoryBase != Register.RIP
            && w.MemoryIndex == Register.None && w.MemoryDisplacement64 == 0x18;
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
