using System.Collections.Concurrent;
using Iced.Intel;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Disassembly;

namespace Il2CppStudio.Core.Lifting.Runtime;

/// <summary>A non-metadata function proven identical to a metadata method body.</summary>
public sealed record InlineCopyMatch(ulong Va, NativeSymbol Original, int Instructions);

/// <summary>
/// Identifies out-of-line copies of managed methods (IL2CPP emits <c>Method_mXXXX_inline</c> functions into each
/// translation unit; MSVC keeps some out of line) by matching their normalized instruction stream against every
/// metadata method body. Only exact fingerprint matches are accepted, and only when exactly one metadata method
/// matches: two distinct methods with the same fingerprint make the copy's identity ambiguous, so it is left as
/// visible native residue instead of being attributed to a guessed winner.
/// </summary>
public static class InlineCopyMatcher
{
    public static IReadOnlyList<InlineCopyMatch> Match(NativeSymbolizer sym, X64Disassembler disasm, IEnumerable<ulong> candidates, IDiagnosticSink sink, RuntimeHelperMap? map = null)
    {
        var sw = System.Diagnostics.Stopwatch.StartNew();
        var wanted = candidates.Distinct().Order().ToList();
        if (wanted.Count == 0) return [];

        // Fingerprint the candidates first; only metadata bodies with a matching instruction count are fingerprinted.
        // A body whose bounds exceed the disassembly cap is truncated and rejected below either way, so
        // bounds alone decide that case without decoding a single instruction.
        var candidatePrints = new ConcurrentDictionary<ulong, (string Print, int Count, int BodyBytes, ulong Hash)>();
        Parallel.ForEach(wanted, va =>
        {
            if (!BoundsMayMatch(BoundsLength(sym, va), minBodyBytes: 0)) return;
            var fn = disasm.Disassemble(va, MaxBodyBytes);
            var bodyCount = CountBodyInstructions(fn.Instructions);
            if (fn.Truncated || bodyCount < 3) return;
            var bodyBytes = fn.Instructions.Where(i => i.Mnemonic != Mnemonic.Int3).Sum(i => i.Length);
            candidatePrints[va] = (FunctionFingerprint.Compute(fn.Instructions, fn.StartVa, fn.EndVa), bodyCount, bodyBytes,
                FunctionFingerprint.ComputeHash(fn.Instructions, fn.StartVa, fn.EndVa));
        });
        var byPrint = candidatePrints.GroupBy(c => c.Value.Print).ToDictionary(g => g.Key, g => g.Select(x => x.Key).ToList());
        // Exact prefilters for the originals sweep: equal fingerprints imply
        // equal (instruction count, body bytes) and equal fingerprint hash, so
        // bodies failing either cannot match and skip the string build; hash
        // hits are still verified with the full fingerprint below.
        var shapes = candidatePrints.Values.Select(v => (v.Count, v.BodyBytes)).ToHashSet();
        var candidateHashes = new HashSet<ulong>();
        foreach (var (_, print) in candidatePrints)
            candidateHashes.Add(print.Hash);
        var candidateMs = sw.ElapsedMilliseconds;
        // Equal fingerprints mean equal instruction forms, hence equal body byte lengths; an
        // original shorter than every candidate body cannot match, whatever its padding.
        var minBodyBytes = candidatePrints.Count == 0 ? int.MaxValue : candidatePrints.Values.Min(v => v.BodyBytes);

        var matches = new ConcurrentBag<InlineCopyMatch>();
        var originals = sym.Map.Symbols.Values.Where(s => !candidatePrints.ContainsKey(s.Va)).OrderBy(s => s.Va).ToList();
        Parallel.ForEach(originals, s =>
        {
            if (!BoundsMayMatch(BoundsLength(sym, s.Va), minBodyBytes)) return;
            var fn = disasm.Disassemble(s.Va, MaxBodyBytes);
            var bodyCount = CountBodyInstructions(fn.Instructions);
            if (fn.Truncated) return;
            var bodyBytes = fn.Instructions.Where(i => i.Mnemonic != Mnemonic.Int3).Sum(i => i.Length);
            if (!shapes.Contains((bodyCount, bodyBytes))) return;
            if (!candidateHashes.Contains(FunctionFingerprint.ComputeHash(fn.Instructions, fn.StartVa, fn.EndVa))) return;
            var print = FunctionFingerprint.Compute(fn.Instructions, fn.StartVa, fn.EndVa);
            if (byPrint.TryGetValue(print, out var copies))
                foreach (var c in copies) matches.Add(new InlineCopyMatch(c, s, bodyCount));
        });

        // One original per copy, and only when the fingerprint identifies a single method. Identical-code
        // folding can give several distinct originals with the same fingerprint; picking any of them (by name
        // length or list order) would attribute the copy to a method it may not be.
        var originalsMs = sw.ElapsedMilliseconds - candidateMs;
        long calleeMs = 0, thunkMs = 0, wrapperMs = 0, genericMs = 0;
        var result = matches.GroupBy(m => m.Va)
            .Select(g => ChooseOriginal(g))
            .OfType<InlineCopyMatch>()
            .OrderBy(m => m.Va)
            .ToList();
        if (map is not null)
        {
            var matchedVas = result.Select(m => m.Va).ToHashSet();
            var unmatched = wanted.Where(va => !matchedVas.Contains(va)).ToList();
            var tPhase = sw.ElapsedMilliseconds;
            result.AddRange(InlinedCalleeMatcher.Match(sym, disasm, map, unmatched));
            calleeMs = sw.ElapsedMilliseconds - tPhase; tPhase = sw.ElapsedMilliseconds;
            var stillUnmatched = unmatched.Except(result.Select(m => m.Va)).ToList();
            result.AddRange(AdjustorThunkMatcher.Match(sym, disasm, stillUnmatched));
            thunkMs = sw.ElapsedMilliseconds - tPhase; tPhase = sw.ElapsedMilliseconds;
            stillUnmatched = stillUnmatched.Except(result.Select(m => m.Va)).ToList();
            result.AddRange(MatchForwardingWrappers(sym, disasm, stillUnmatched));
            wrapperMs = sw.ElapsedMilliseconds - tPhase; tPhase = sw.ElapsedMilliseconds;
            stillUnmatched = stillUnmatched.Except(result.Select(m => m.Va)).ToList();
            result.AddRange(GenericSpecCopyMatcher.Match(sym, disasm, map, stillUnmatched,
                extraCallers: result.Select(m => m.Va).ToList()));
            genericMs = sw.ElapsedMilliseconds - tPhase;
        }
        result.Sort((a, b) => a.Va.CompareTo(b.Va));
        var imageBase = sym.Registration.Reader.ImageBase;
        foreach (var m in result)
            sink.Debug(DiagnosticCategory.Registration, DiagnosticCodes.InlineCopyMatched,
                $"sub_{m.Va - imageBase:X} is an out-of-line copy of {m.Original.DisplayName} ({m.Instructions} instructions, exact fingerprint match)",
                new() { Rva = m.Va - imageBase });
        sink.Info(DiagnosticCategory.Registration, DiagnosticCodes.InlineCopyMatched,
            $"Matched {result.Count} of {wanted.Count} non-metadata call targets to managed method bodies in {sw.Elapsed.TotalSeconds:F1}s " +
            $"(candidates {candidateMs}ms, originals {originalsMs}ms, callee {calleeMs}ms, thunk {thunkMs}ms, wrapper {wrapperMs}ms, generic {genericMs}ms).");
        return result;
    }

    /// <summary>The single original a fingerprint identifies, or null when distinct methods match equally:
    /// the copy's identity is then ambiguous and must not be guessed.</summary>
    internal static InlineCopyMatch? ChooseOriginal(IEnumerable<InlineCopyMatch> matches)
    {
        // Matches arrive from a parallel sweep in completion order; when one
        // identity is proven at several addresses the lowest address wins so
        // the choice does not follow thread timing.
        InlineCopyMatch? chosen = null;
        foreach (var m in matches)
        {
            if (chosen is null) { chosen = m; continue; }
            if (m.Original.MethodIndex != chosen.Original.MethodIndex
                || m.Original.MethodSpecIndex != chosen.Original.MethodSpecIndex)
                return null;
            if (m.Original.Va < chosen.Original.Va) chosen = m;
        }
        return chosen;
    }

    /// <summary>Disassembly cap for copy matching; bodies beyond it are declined as truncated.</summary>
    internal const int MaxBodyBytes = 0x2000;

    private static ulong BoundsLength(NativeSymbolizer sym, ulong va)
    {
        var (start, end) = sym.Map.GetFunctionBounds(va, MaxBodyBytes);
        return end > start ? end - start : 0;
    }

    /// <summary>
    /// Whether a function of <paramref name="boundsLength"/> bytes can possibly fingerprint-match a
    /// candidate: bounds past the disassembly cap truncate (and decline) regardless, and bounds
    /// shorter than the smallest candidate body cannot contain an equal-length body. Both skips
    /// are exact — they only avoid decoding bodies the matcher would reject anyway.
    /// </summary>
    internal static bool BoundsMayMatch(ulong boundsLength, int minBodyBytes) =>
        boundsLength <= MaxBodyBytes && boundsLength >= (ulong)Math.Max(0, minBodyBytes);

    private static int CountBodyInstructions(IReadOnlyList<Instruction> ins) =>
        ins.Count(i => i.Mnemonic != Mnemonic.Int3);

    private static IReadOnlyList<InlineCopyMatch> MatchForwardingWrappers(
        NativeSymbolizer sym, X64Disassembler disasm, IReadOnlyList<ulong> unmatched)
    {
        var matches = new List<InlineCopyMatch>();
        foreach (var va in unmatched)
        {
            var fn = disasm.Disassemble(va, 0x200);
            if (fn.Truncated || fn.Instructions.Count is < 3 or > 25) continue;
            if (!IsSideEffectFreeForwardingWrapper(fn.Instructions, fn.StartVa, fn.EndVa, out var target)) continue;
            // The target itself must be a single identified method; a folded address with several
            // candidates does not identify which method the wrapper forwards to.
            var candidates = sym.Map.CandidatesAt(target);
            if (candidates.Count != 1) continue;
            matches.Add(new InlineCopyMatch(va, candidates[0], fn.Instructions.Count));
        }
        return matches;
    }

    // Argument registers across the supported ABIs (Win64 RCX/RDX/R8/R9, SysV RDI/RSI/RDX/RCX/R8/R9, XMM0-3).
    private static readonly Register[] ArgumentRegisters =
        [Register.RCX, Register.RDX, Register.R8, Register.R9, Register.RDI, Register.RSI,
         Register.XMM0, Register.XMM1, Register.XMM2, Register.XMM3];

    // Registers a callee must preserve for its caller on at least one supported ABI.
    private static readonly Register[] CalleeSavedRegisters =
        [Register.RBX, Register.RBP, Register.RSI, Register.RDI,
         Register.R12, Register.R13, Register.R14, Register.R15,
         Register.XMM6, Register.XMM7, Register.XMM8, Register.XMM9, Register.XMM10, Register.XMM11,
         Register.XMM12, Register.XMM13, Register.XMM14, Register.XMM15];

    /// <summary>
    /// Whether a function is provably nothing but a forward to one direct target: a single call/jump to
    /// <paramref name="target"/>, argument registers reaching the transfer with their incoming values,
    /// callee-saved registers restored, and no other observable effect. Only frame stores, register
    /// save/restore and identity-preserving shuffles are allowed; any other store, any value-changing
    /// argument write, any memory read outside the frame, and any unrecognized instruction declines.
    /// A wrapper that increments a counter or rewrites an argument before forwarding is not a copy of
    /// its target and must stay visible residue.
    /// </summary>
    internal static bool IsSideEffectFreeForwardingWrapper(
        IReadOnlyList<Instruction> ins, ulong start, ulong end, out ulong target)
    {
        target = 0;
        // Provenance token per register: the register its current value came from, or a marker for a
        // value that is not any incoming register (constant, frame address, loaded data, ...).
        var provenance = new Dictionary<Register, string>();
        foreach (var r in ArgumentRegisters.Concat(CalleeSavedRegisters).Append(Register.RAX))
            provenance[r] = r.ToString();
        var frameSlots = new Dictionary<long, string>();
        var pushStack = new List<string>();
        long rspDelta = 0;
        var transferred = false;   // the single call/jump to the target has been seen
        var terminated = false;    // ret, or the tail jump: only trap padding may follow

        string ProvenanceOf(Register r) =>
            provenance.TryGetValue(BlockGraph.Normalize(r), out var p) ? p : "other";

        bool IdentityPreserved(IEnumerable<Register> regs) =>
            regs.All(r => ProvenanceOf(r) == r.ToString());

        for (var idx = 0; idx < ins.Count; idx++)
        {
            var i = ins[idx];
            if (i.Mnemonic == Mnemonic.Int3)
            {
                // Trap padding is only inert after the function has terminated; a reachable trap is an effect.
                if (!terminated) return false;
                continue;
            }
            if (terminated) return false;
            if (i.FlowControl is FlowControl.ConditionalBranch or FlowControl.IndirectBranch or FlowControl.IndirectCall)
                return false;

            switch (i.Mnemonic)
            {
                case Mnemonic.Nop:
                    break;
                case Mnemonic.Push when i.Op0Kind == OpKind.Register:
                {
                    // Before the transfer a push is either a callee-saved save or a stack argument;
                    // only a save is provably inert, since stack-argument positions are not modeled.
                    var pushed = ProvenanceOf(i.Op0Register);
                    if (!transferred && !CalleeSavedRegisters.Any(r => r.ToString() == pushed)) return false;
                    pushStack.Add(pushed);
                    rspDelta -= 8;
                    break;
                }
                case Mnemonic.Pop when i.Op0Kind == OpKind.Register:
                {
                    if (pushStack.Count == 0) return false;
                    var saved = pushStack[^1];
                    pushStack.RemoveAt(pushStack.Count - 1);
                    rspDelta += 8;
                    provenance[BlockGraph.Normalize(i.Op0Register)] = saved;
                    break;
                }
                case Mnemonic.Sub or Mnemonic.Add
                    when i.Op0Kind == OpKind.Register && BlockGraph.Normalize(i.Op0Register) == Register.RSP
                         && i.Op1Kind is OpKind.Immediate8to32 or OpKind.Immediate8to64 or OpKind.Immediate32 or OpKind.Immediate8:
                    rspDelta += i.Mnemonic == Mnemonic.Sub ? -(long)i.GetImmediate(1) : (long)i.GetImmediate(1);
                    break;
                case Mnemonic.Mov or Mnemonic.Movaps or Mnemonic.Movups or Mnemonic.Movsd or Mnemonic.Movss
                    or Mnemonic.Movdqa or Mnemonic.Movdqu:
                {
                    if (i.Op0Kind == OpKind.Register && i.Op1Kind == OpKind.Register)
                    {
                        // A partial-width move into an argument register does not preserve its value
                        // unless it is a full-width identity shuffle.
                        var dst = BlockGraph.Normalize(i.Op0Register);
                        provenance[dst] = i.Op0Register.GetFullRegister() == i.Op0Register
                            || dst is >= Register.XMM0 and <= Register.XMM15
                            ? ProvenanceOf(i.Op1Register)
                            : "other";
                    }
                    else if (i.Op0Kind == OpKind.Memory && IsFrameMemory(i, out var storeKey)
                             && i.Op1Kind == OpKind.Register)
                    {
                        // A frame store before the transfer may be a stack argument; only an incoming
                        // register value stored unchanged is provably inert.
                        var stored = ProvenanceOf(i.Op1Register);
                        if (!transferred && stored == "other") return false;
                        frameSlots[storeKey - rspDelta] = stored;
                    }
                    else if (i.Op0Kind == OpKind.Register && i.Op1Kind == OpKind.Memory
                             && IsFrameMemory(i, out var loadKey))
                    {
                        provenance[BlockGraph.Normalize(i.Op0Register)] =
                            frameSlots.GetValueOrDefault(loadKey - rspDelta, "other");
                    }
                    else return false;
                    break;
                }
                case Mnemonic.Lea when i.Op0Kind == OpKind.Register && i.OpCount >= 2:
                {
                    var dst = BlockGraph.Normalize(i.Op0Register);
                    // lea reg, [reg] is an identity shuffle; any displacement/index/frame address changes the value.
                    provenance[dst] = i.MemoryIndex == Register.None && i.MemoryDisplacement64 == 0
                                      && i.MemoryBase != Register.None && i.MemoryBase != Register.RIP
                        ? ProvenanceOf(i.MemoryBase)
                        : "other";
                    break;
                }
                case Mnemonic.Xor or Mnemonic.Xorps or Mnemonic.Pxor
                    when i.Op0Kind == OpKind.Register && i.Op1Kind == OpKind.Register
                         && BlockGraph.Normalize(i.Op0Register) == BlockGraph.Normalize(i.Op1Register):
                {
                    // Zeroing is a value change: only inert in a register nobody observes.
                    var dst = BlockGraph.Normalize(i.Op0Register);
                    if (ArgumentRegisters.Contains(dst) || CalleeSavedRegisters.Contains(dst) || dst == Register.RAX)
                        return false;
                    provenance[dst] = "other";
                    break;
                }
                case Mnemonic.Test or Mnemonic.Cmp:
                    // Flags only; no conditional branch may consume them (checked above), and the
                    // target does not receive flags as an argument.
                    if (i.Op0Kind == OpKind.Memory || i.Op1Kind == OpKind.Memory) return false;
                    break;
                case Mnemonic.Call or Mnemonic.Jmp
                    when i.Op0Kind is OpKind.NearBranch64 or OpKind.NearBranch32:
                {
                    var t = i.NearBranchTarget;
                    if (t >= start && t < end) return false;   // internal jump: control flow we do not model
                    if (transferred) return false;
                    if (!IdentityPreserved(ArgumentRegisters)) return false;
                    if (i.Mnemonic == Mnemonic.Jmp && !IdentityPreserved(CalleeSavedRegisters)) return false;
                    transferred = true;
                    target = t;
                    if (i.Mnemonic == Mnemonic.Jmp) terminated = true;
                    else
                    {
                        // The call clobbers registers volatile on every supported ABI; RSI/RDI are
                        // callee-saved on one ABI and arguments on another, so their provenance is
                        // left for the restore check. The return value arrives in RAX/XMM0.
                        foreach (var r in ArgumentRegisters.Where(r => r is not (Register.RSI or Register.RDI)))
                            provenance[r] = "other";
                        provenance[Register.RAX] = "result";
                        provenance[Register.XMM0] = "result";
                    }
                    break;
                }
                case Mnemonic.Ret:
                    if (!transferred) return false;
                    if (!IdentityPreserved(CalleeSavedRegisters)) return false;
                    // The return registers must still hold the call's result, not a rewritten value.
                    if (ProvenanceOf(Register.RAX) != "result" || ProvenanceOf(Register.XMM0) != "result")
                        return false;
                    terminated = true;
                    break;
                default:
                    return false;
            }
        }
        return transferred && terminated;
    }

    /// <summary>Whether the memory operand is a plain frame slot ([rsp+disp] or [rbp+disp], no index),
    /// and its displacement. Any other memory access can observe or mutate state outside the frame.</summary>
    private static bool IsFrameMemory(in Instruction i, out long displacement)
    {
        displacement = unchecked((long)i.MemoryDisplacement64);
        return i.MemoryIndex == Register.None
               && BlockGraph.Normalize(i.MemoryBase) is Register.RSP or Register.RBP
               && i.MemorySegment == Register.None;
    }
}
