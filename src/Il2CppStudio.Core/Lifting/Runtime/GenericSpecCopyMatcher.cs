using System.Collections.Concurrent;
using System.Text;
using Iced.Intel;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Disassembly;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Core.Lifting.Runtime;

/// <summary>
/// Matches out-of-line copies of <i>generic instantiations</i> whose exact fingerprint differs from every
/// registered body only in instantiation-specific identities: the runtime-metadata usage globals it loads
/// (its own <c>RuntimeMethod</c>, <c>TypeInfo</c> of a type argument) and the generic callees it calls.
/// The abstracted fingerprint replaces a usage global by its kind plus the <i>definition</i> it names
/// (method definition for a method usage, type definition for a type usage, declaring type definition
/// plus field slot for a field usage; string literals stay exact, because their identity is part of
/// the computation) and an external call target by the method definition it resolves to (or its proven
/// helper role). Instruction forms, registers, immediates, field displacements and internal branch
/// offsets must still match exactly.
///
/// A copy is attributed only when its instantiation is proven independently of the shape match, by
/// one of these tiers: a self-rgctx usage (the body's own method-spec usage dereferenced at the
/// klass/rgctx offsets, not merely passed as a hidden argument), an rgctx-chain usage (that spec's
/// rgctx entry slot actually dereferenced), call-site rebinding when the definition is proven but
/// the body carries no self usage (every observed direct call site proves the same single spec
/// in the hidden MethodInfo position and the copy's address is never taken), or marker-only
/// rebinding with no shape proof at all (at least two call sites prove the same single spec at
/// the position that spec's signature predicts). Normalized fingerprint tiers (frame setup,
/// branch offsets, bucketed immediates and type-argument-selected instruction variants abstracted)
/// only ever supply the definition hypothesis for the proofs above. Two definitions sharing
/// the shape with no chain proof, several candidate specs, or any unproven call site all decline
/// visibly instead of guessing an instantiation.
/// </summary>
public static class GenericSpecCopyMatcher
{
    public static IReadOnlyList<InlineCopyMatch> Match(
        NativeSymbolizer sym, X64Disassembler disasm, RuntimeHelperMap? map, IReadOnlyList<ulong> unmatched,
        IReadOnlyList<ulong>? extraCallers = null)
    {
        if (unmatched.Count == 0) return [];
        if (Environment.GetEnvironmentVariable("IL2CPPSTUDIO_NO_GENERIC_SPEC_COPY") == "1") return [];

        var normEnabled = Environment.GetEnvironmentVariable("IL2CPPSTUDIO_NO_GENERIC_SPEC_NORM") != "1";
        var candidatePrints = new ConcurrentDictionary<ulong, (string Print, string Loose, string Bag, string[] Norm, int NormTokens, int Count, List<Instruction> Ins, ulong Start, ulong End)>();
        Parallel.ForEach(unmatched, va =>
        {
            // Bounds past the cap truncate and decline without decoding.
            var (cbStart, cbEnd) = sym.Map.GetFunctionBounds(va, 0x2000);
            if (cbEnd - cbStart > 0x2000) return;
            var fn = disasm.Disassemble(va, 0x2000);
            var count = fn.Instructions.Count(i => i.Mnemonic != Mnemonic.Int3);
            if (fn.Truncated || count < 3) return;
            var norm = normEnabled
                ? NormalizedPrints(sym, map, fn.Instructions, fn.StartVa, fn.EndVa)
                : [];
            candidatePrints[va] = (AbstractPrint(sym, map, fn.Instructions, fn.StartVa, fn.EndVa),
                AbstractPrint(sym, map, fn.Instructions, fn.StartVa, fn.EndVa, loose: true),
                AbstractPrint(sym, map, fn.Instructions, fn.StartVa, fn.EndVa, loose: true, bag: true),
                norm, norm.Length > 0 ? norm[0].Split(';').Length : 0,
                count, [.. fn.Instructions], fn.StartVa, fn.EndVa);
        });
        if (candidatePrints.Count == 0) return [];
        var byPrint = candidatePrints.GroupBy(c => c.Value.Print)
            .ToDictionary(g => g.Key, g => g.Select(x => x.Key).ToList());
        var byLoose = candidatePrints.GroupBy(c => c.Value.Loose)
            .ToDictionary(g => g.Key, g => g.Select(x => x.Key).ToList());
        var byBag = candidatePrints.GroupBy(c => c.Value.Bag)
            .ToDictionary(g => g.Key, g => g.Select(x => x.Key).ToList());
        var byNorm = new Dictionary<string, List<ulong>>[4];
        for (var v = 0; v < 4; v++)
        {
            var variant = v;
            byNorm[v] = normEnabled
                ? candidatePrints.GroupBy(c => c.Value.Norm[variant])
                    .ToDictionary(g => g.Key, g => g.Select(x => x.Key).ToList())
                : [];
        }
        var counts = candidatePrints.Values.Select(v => v.Count).ToHashSet();
        // Normalized tiers drop frame setup, so a copy and its original may differ in raw
        // instruction count; originals within a small count window are fingerprinted too.
        var nearCounts = new HashSet<int>();
        if (normEnabled)
            foreach (var c in counts)
            {
                var delta = Math.Max(6, c / 8);
                for (var k = Math.Max(3, c - delta); k <= c + delta; k++) nearCounts.Add(k);
            }

        var originalsByPrint = new ConcurrentDictionary<string, ConcurrentBag<NativeSymbol>>();
        var originalsByLoose = new ConcurrentDictionary<string, ConcurrentBag<NativeSymbol>>();
        var originalsByBag = new ConcurrentDictionary<string, ConcurrentBag<NativeSymbol>>();
        var originalsByNorm = new ConcurrentDictionary<string, ConcurrentBag<NativeSymbol>>[4];
        for (var v = 0; v < 4; v++) originalsByNorm[v] = new();
        Parallel.ForEach(sym.Map.Symbols.Values, s =>
        {
            if (candidatePrints.ContainsKey(s.Va)) return;
            var (obStart, obEnd) = sym.Map.GetFunctionBounds(s.Va, 0x2000);
            if (obEnd - obStart > 0x2000) return;
            var fn = disasm.Disassemble(s.Va, 0x2000);
            var count = fn.Instructions.Count(i => i.Mnemonic != Mnemonic.Int3);
            if (fn.Truncated || (!counts.Contains(count) && !nearCounts.Contains(count))) return;
            if (counts.Contains(count))
            {
                var print = AbstractPrint(sym, map, fn.Instructions, fn.StartVa, fn.EndVa);
                if (byPrint.ContainsKey(print))
                    originalsByPrint.GetOrAdd(print, _ => []).Add(s);
                var loose = AbstractPrint(sym, map, fn.Instructions, fn.StartVa, fn.EndVa, loose: true);
                if (byLoose.ContainsKey(loose))
                    originalsByLoose.GetOrAdd(loose, _ => []).Add(s);
                var bag = AbstractPrint(sym, map, fn.Instructions, fn.StartVa, fn.EndVa, loose: true, bag: true);
                if (byBag.ContainsKey(bag))
                    originalsByBag.GetOrAdd(bag, _ => []).Add(s);
            }
            // Normalized attribution requires a spec proof (self/chain/rebind), so only
            // generic definitions or instantiations can ever be attributed this way;
            // fingerprinting non-generic originals would be pure cost.
            if (normEnabled && nearCounts.Contains(count) && IsGenericOriginal(sym, s))
            {
                var prints = NormalizedPrints(sym, map, fn.Instructions, fn.StartVa, fn.EndVa);
                for (var v = 0; v < 4; v++)
                    if (byNorm[v].ContainsKey(prints[v]))
                        originalsByNorm[v].GetOrAdd(prints[v], _ => []).Add(s);
            }
        });

        var result = new List<InlineCopyMatch>();
        var rebindCandidates = new List<(ulong Va, int Definition, int Count)>();
        // Precision probe for marker-only attribution: copies already attributed by
        // self-spec proof, re-checked by call-site marker agreement alone.
        var markerProbeSpecs = new Dictionary<ulong, int>();
        // Precision probe: for copies a stronger tier attributes, does each normalized
        // variant independently name the same single definition? Disagreement would
        // indict the normalization; agreement is the evidence it is sound to use.
        void NormProbe(ulong va, int attributedDefinition)
        {
            if (!normEnabled || !candidatePrints.TryGetValue(va, out var c)) return;
            for (var v = 0; v < 4; v++)
            {
                var name = v switch { 0 => "norm1", 1 => "norm1bag", 2 => "norm2", _ => "norm2bag" };
                if (!originalsByNorm[v].TryGetValue(c.Norm[v], out var bag) || bag.IsEmpty)
                {
                    ShapeCounters.Hit($"generic-spec-copy:norm-probe:{name}:none");
                    continue;
                }
                var defs = bag.Select(o => o.MethodIndex).Distinct().ToList();
                ShapeCounters.Hit($"generic-spec-copy:norm-probe:{name}:" +
                    (defs.Count != 1 ? "ambiguous" : defs[0] == attributedDefinition ? "agree" : "disagree"));
            }
        }
        foreach (var (va, cand) in candidatePrints.OrderBy(c => c.Key))
        {
            var tier = "matched";
            var normalizedTier = false;
            if (!originalsByPrint.TryGetValue(cand.Print, out var originals) || originals.IsEmpty)
            {
                // Second tier: same token sequence with register allocation abstracted away.
                // Third tier: same token multiset (compiler scheduling differs between
                // translation units). The self-spec obligation below is unchanged, so a
                // loose shape alone never attributes a copy.
                if (originalsByLoose.TryGetValue(cand.Loose, out originals) && !originals.IsEmpty)
                    tier = "matched-loose";
                else if (originalsByBag.TryGetValue(cand.Bag, out originals) && !originals.IsEmpty)
                    tier = "matched-bag";
                else if (normEnabled && cand.NormTokens >= 5
                         && TryNormOriginals(originalsByNorm, cand.Norm, out originals, out tier))
                    normalizedTier = true;
                else
                {
                    // Fourth tier: no registered body shares the shape, but the body itself
                    // carries its instantiation identity (see SelfSpecOnly).
                    if (SelfSpecOnly(sym, cand.Ins) is { } selfOnly)
                    {
                        ShapeCounters.Hit("generic-spec-copy:matched-self-spec");
                        NormProbe(va, selfOnly.MethodIndex);
                        if (ShapeCounters.Enabled && selfOnly.MethodSpecIndex >= 0)
                        {
                            markerProbeSpecs[va] = selfOnly.MethodSpecIndex;
                            rebindCandidates.Add((va, -2, cand.Count));
                        }
                        result.Add(new InlineCopyMatch(va, selfOnly with { Va = va }, cand.Count));
                    }
                    else
                    {
                        ShapeCounters.Hit("generic-spec-copy:no-abstract-match");
                        // No shape proof at all: the call sites may still prove the
                        // instantiation by marker agreement alone (definition -1).
                        rebindCandidates.Add((va, -1, cand.Count));
                    }
                    continue;
                }
            }
            // Originals arrive from a parallel sweep in completion order;
            // sort before any choice so attribution cannot follow timing.
            var orderedOriginals = originals.OrderBy(o => o.Va).ThenBy(o => o.MethodIndex)
                .ThenBy(o => o.MethodSpecIndex).ToList();
            var definitions = orderedOriginals.Select(o => o.MethodIndex).Distinct().ToList();
            if (definitions.Count != 1)
            {
                // An rgctx-chain proof naming one of the candidate definitions
                // resolves the ambiguity from the body itself.
                if (RgctxChainSpec(sym, cand.Ins) is { } chainAmbiguous
                    && definitions.Contains(chainAmbiguous.MethodIndex))
                {
                    ShapeCounters.Hit("generic-spec-copy:matched-rgctx-chain");
                    result.Add(new InlineCopyMatch(va, chainAmbiguous with { Va = va }, cand.Count));
                }
                else
                    ShapeCounters.Hit(normalizedTier
                        ? $"generic-spec-copy:ambiguous-definition:{tier}"
                        : "generic-spec-copy:ambiguous-definition");
                continue;
            }
            var definition = definitions[0];
            var selfSpecs = SelfSpecUsages(sym, cand.Ins, definition);
            // A normalized shape is weaker evidence than the exact/loose/bag tiers, so it
            // never attributes on shape alone: the non-generic-original shortcut in
            // ChooseSpec is disabled here, leaving self-spec, rgctx-chain, or call-site
            // rebinding as the only attribution proofs.
            var chosen = normalizedTier
                ? selfSpecs.Count == 1 ? selfSpecs[0] : null
                : ChooseSpec(orderedOriginals, selfSpecs);
            if (chosen is null && RgctxChainSpec(sym, cand.Ins) is { } chain
                && chain.MethodIndex == definition)
            {
                ShapeCounters.Hit("generic-spec-copy:matched-rgctx-chain");
                result.Add(new InlineCopyMatch(va, chain with { Va = va }, cand.Count));
                continue;
            }
            if (chosen is null)
            {
                ShapeCounters.Hit(selfSpecs.Count == 0
                    ? normalizedTier ? $"generic-spec-copy:no-self-usage:{tier}" : "generic-spec-copy:no-self-usage"
                    : "generic-spec-copy:ambiguous-spec");
                // Definition proven, instantiation not in the body: the call
                // sites may still prove it (see RebindByCallSites).
                if (selfSpecs.Count == 0) rebindCandidates.Add((va, definition, cand.Count));
                continue;
            }
            ShapeCounters.Hit($"generic-spec-copy:{tier}");
            if (!normalizedTier) NormProbe(va, definition);
            result.Add(new InlineCopyMatch(va, chosen with { Va = va }, cand.Count));
        }
        if (rebindCandidates.Count > 0
            && Environment.GetEnvironmentVariable("IL2CPPSTUDIO_NO_GENERIC_SPEC_REBIND") != "1")
            result.AddRange(RebindByCallSites(sym, map, disasm, unmatched, extraCallers, rebindCandidates, markerProbeSpecs));
        result.Sort((a, b) => a.Va.CompareTo(b.Va));
        return result;
    }

    /// <summary>One direct call site's hidden-argument evidence: the spec proven to sit in the
    /// MethodInfo position, or -1 when the site does not prove one. Offset distinguishes the
    /// plain receiver+parameters position (0) from the return-buffer-shifted position (1);
    /// 2 means both positions carried the same spec.</summary>
    internal readonly record struct RebindSite(int Spec, int Offset);

    /// <summary>
    /// The call-site rebinding gate. A definition-proven copy with no self-spec usage is
    /// attributed to an instantiation only when every observed direct call site proves the
    /// same single spec in the hidden MethodInfo position (same return-buffer offset), at
    /// least one site exists, no site is unproven, and the copy's address is never taken
    /// (an indirect caller could pass a different instantiation). Anything else declines:
    /// attributing from one caller while another passes a different spec would fabricate
    /// type arguments at the second site.
    /// </summary>
    internal static int? ChooseReboundSpec(IReadOnlyList<RebindSite> sites, bool addressTaken)
    {
        if (addressTaken || sites.Count == 0) return null;
        int? spec = null;
        int? offset = null;
        foreach (var site in sites)
        {
            if (site.Spec < 0) return null;
            if (spec is null) spec = site.Spec;
            else if (spec != site.Spec) return null;
            if (site.Offset != 2)
            {
                if (offset is null) offset = site.Offset;
                else if (offset != site.Offset) return null;
            }
        }
        return spec;
    }

    /// <summary>
    /// Scans every metadata body (plus the unmatched non-metadata bodies, which can also be
    /// callers) for direct calls to definition-proven copies and extracts, per site, the
    /// method-spec usage proven to occupy the hidden MethodInfo argument position. The
    /// position is receiver+parameters, or one further when a return buffer shifts it;
    /// both are checked and the offset must agree across sites. A site whose marker load
    /// cannot be tracked within the preceding window (branch between load and call, load
    /// outside the window, tail jump with a stack marker) is unproven and declines the copy.
    /// </summary>
    private static List<InlineCopyMatch> RebindByCallSites(
        NativeSymbolizer sym, RuntimeHelperMap? map, X64Disassembler disasm, IReadOnlyList<ulong> unmatched,
        IReadOnlyList<ulong>? extraCallers, List<(ulong Va, int Definition, int Count)> candidates,
        IReadOnlyDictionary<ulong, int>? markerProbeSpecs = null)
    {
        var byVa = candidates.ToDictionary(c => c.Va);
        var sites = new ConcurrentDictionary<ulong, ConcurrentBag<RebindSite>>();
        var addressTaken = new ConcurrentDictionary<ulong, byte>();
        // Every body that could hold a direct call site: metadata bodies, the
        // still-unmatched non-metadata bodies, copies matched by earlier tiers,
        // and identified runtime helpers. A caller outside this set (an
        // unidentified non-metadata body that is not a call target of anything
        // scanned) remains a documented blind spot of the gate.
        var callerVas = sym.Map.Symbols.Values.Select(s => s.Va)
            .Concat(unmatched)
            .Concat(extraCallers ?? [])
            .Concat(map?.Helpers.Select(h => h.Va) ?? [])
            .Distinct().Order().ToList();
        // A pointer to the copy stored in initialized data (a dispatch table)
        // is an indirect caller the call-site scan cannot see.
        foreach (var (start, end, _) in sym.Registration.Reader.DataRanges())
        {
            var span = sym.Registration.Reader.SliceMemory(start, (int)Math.Min(end - start, int.MaxValue)).Span;
            for (var k = 0; k + 8 <= span.Length; k += 8)
            {
                var value = System.Buffers.Binary.BinaryPrimitives.ReadUInt64LittleEndian(span[k..]);
                if (byVa.ContainsKey(value)) addressTaken[value] = 1;
            }
        }
        Parallel.ForEach(callerVas, callerVa =>
        {
            var fn = disasm.Disassemble(callerVa, 0x40000);
            var ins = fn.Instructions;
            for (var i = 0; i < ins.Count; i++)
            {
                var instr = ins[i];
                // Address taken: lea of the copy, or its address as an immediate.
                if (instr.Mnemonic == Mnemonic.Lea && instr.IsIPRelativeMemoryOperand
                    && byVa.ContainsKey(instr.IPRelativeMemoryAddress))
                    addressTaken[instr.IPRelativeMemoryAddress] = 1;
                if (instr.Op1Kind == OpKind.Immediate64 && byVa.ContainsKey(instr.Immediate64))
                    addressTaken[instr.Immediate64] = 1;
                var isCall = instr.Mnemonic == Mnemonic.Call;
                var isTailJmp = !isCall && instr.Mnemonic == Mnemonic.Jmp
                    && instr.Op0Kind is OpKind.NearBranch64 or OpKind.NearBranch32
                    && (instr.NearBranchTarget < fn.StartVa || instr.NearBranchTarget >= fn.EndVa);
                if (!isCall && !isTailJmp) continue;
                if (instr.Op0Kind is not (OpKind.NearBranch64 or OpKind.NearBranch32)) continue;
                if (!byVa.TryGetValue(instr.NearBranchTarget, out var cand)) continue;
                var site = ExtractSite(sym, ins, i, cand.Definition, isTailJmp);
                sites.GetOrAdd(cand.Va, _ => []).Add(site);
            }
            if (fn.Truncated)
            {
                // A truncated caller could hide a direct call in its tail: byte-scan the
                // remainder for a rel32 call to a candidate; a hit is an unproven site.
                var (start, end) = sym.Map.GetFunctionBounds(callerVa, 0x40000);
                var tailStart = fn.EndVa > start ? fn.EndVa : start;
                if (end > tailStart && end - tailStart <= 0x100000)
                {
                    var tail = sym.Registration.Reader.SliceMemory(tailStart, (int)(end - tailStart)).Span;
                    for (var k = 0; k + 5 <= tail.Length; k++)
                    {
                        if (tail[k] != 0xE8) continue;
                        var rel = BitConverter.ToInt32(tail.Slice(k + 1, 4));
                        var target = (ulong)((long)tailStart + k + 5 + rel);
                        if (byVa.ContainsKey(target))
                            sites.GetOrAdd(target, _ => []).Add(new RebindSite(-1, 0));
                    }
                }
            }
        });

        var result = new List<InlineCopyMatch>();
        foreach (var cand in candidates.OrderBy(c => c.Va))
        {
            var list = sites.TryGetValue(cand.Va, out var bag) ? bag.ToList() : [];
            var taken = addressTaken.ContainsKey(cand.Va);
            var spec = ChooseReboundSpec(list, taken);
            if (cand.Definition == -2)
            {
                var known = markerProbeSpecs is not null && markerProbeSpecs.TryGetValue(cand.Va, out var k) ? k : -1;
                var verdict = spec is null ? "decline" : spec.Value == known ? "agree" : "disagree";
                ShapeCounters.Hit($"generic-spec-copy:marker-only-probe:{verdict}");
                if (list.Count >= 2)
                    ShapeCounters.Hit($"generic-spec-copy:marker-only-probe2:{verdict}");
                continue;
            }
            if (spec is null)
            {
                var stage = taken ? "address-taken"
                    : list.Count == 0 ? "no-sites"
                    : list.Any(s => s.Spec < 0) ? "unknown-site"
                    : "ambiguous-spec";
                ShapeCounters.Hit(cand.Definition < 0
                    ? $"generic-spec-copy:marker-only-decline:{stage}"
                    : $"generic-spec-copy:rebind-decline:{stage}");
                continue;
            }
            if (cand.Definition < 0)
            {
                // Marker-only attribution: no shape proof, so every call site must
                // agree on one spec at the position that spec's signature predicts,
                // the address must never be taken, and at least two sites must prove
                // it (a single caller could be forwarding through a thunk).
                var siteBucket = list.Count >= 5 ? "5+" : list.Count.ToString();
                if (Environment.GetEnvironmentVariable("IL2CPPSTUDIO_NO_GENERIC_MARKER_ONLY") == "1"
                    || list.Count < 2)
                {
                    ShapeCounters.Hit($"generic-spec-copy:marker-only-would-rebind:sites{siteBucket}");
                    continue;
                }
                ShapeCounters.Hit($"generic-spec-copy:marker-only-rebound:sites{siteBucket}");
                var markerDefinition = sym.Registration.MethodSpecs[spec.Value].MethodDefinitionIndex;
                result.Add(new InlineCopyMatch(cand.Va, new NativeSymbol(cand.Va, markerDefinition, spec.Value,
                    MethodAddressMap.SpecDisplayName(sym.Metadata, sym.Model, sym.Registration, sym.Names,
                        sym.Registration.MethodSpecs[spec.Value]), null), cand.Count));
                continue;
            }
            ShapeCounters.Hit("generic-spec-copy:rebound");
            result.Add(new InlineCopyMatch(cand.Va, new NativeSymbol(cand.Va, cand.Definition, spec.Value,
                MethodAddressMap.SpecDisplayName(sym.Metadata, sym.Model, sym.Registration, sym.Names,
                    sym.Registration.MethodSpecs[spec.Value]), null), cand.Count));
        }
        return result;
    }

    /// <summary>Tracks method-spec usage values of <paramref name="definition"/> through registers
    /// and rsp-relative slots in the window before a call, then reads the hidden-argument positions.</summary>
    private static RebindSite ExtractSite(
        NativeSymbolizer sym, IReadOnlyList<Instruction> ins, int callIndex, int definition, bool isTailJmp)
    {
        if (definition >= 0 && (uint)definition >= (uint)sym.Metadata.Methods.Length)
            return new RebindSite(-1, 0);
        var basePos = definition >= 0
            ? ((sym.Metadata.Methods[definition].Flags & 0x10) != 0 ? 0 : 1)
              + sym.Metadata.Methods[definition].ParameterCount
            : -1;
        var regs = new Dictionary<Register, (int Spec, int LoadIndex)>();
        // Registers holding the *address* of a usage global (lea / mov imm64), whose
        // dereference materializes the marker. LoadIndex is the address load, so the
        // dominance obligation covers the whole chain.
        var addrRegs = new Dictionary<Register, (int Spec, int LoadIndex)>();
        var slots = new Dictionary<long, (int Spec, int LoadIndex)>();
        long rspDelta = 0;
        var windowStart = Math.Max(0, callIndex - 128);
        // Rsp delta at window start is unknown; only relative slot identity within the
        // window matters, and the call-site slot displacement is read against the
        // delta accumulated by the call. Pushes before the window do not affect that.
        for (var i = windowStart; i < callIndex; i++)
        {
            var instr = ins[i];
            if (instr.Mnemonic == Mnemonic.Int3) continue;
            if (instr.Mnemonic == Mnemonic.Push) rspDelta -= 8;
            else if (instr.Mnemonic == Mnemonic.Pop) rspDelta += 8;
            else if (instr.Mnemonic is Mnemonic.Sub or Mnemonic.Add
                     && instr.Op0Kind == OpKind.Register && BlockGraph.Normalize(instr.Op0Register) == Register.RSP
                     && instr.Op1Kind is OpKind.Immediate8 or OpKind.Immediate8to32 or OpKind.Immediate32
                         or OpKind.Immediate8to64 or OpKind.Immediate32to64)
                rspDelta += instr.Mnemonic == Mnemonic.Sub ? -(long)instr.GetImmediate(1) : (long)instr.GetImmediate(1);

            // Load of a usage global into a register.
            if (instr.Mnemonic == Mnemonic.Mov && instr.Op0Kind == OpKind.Register
                && instr.Op1Kind == OpKind.Memory && instr.IsIPRelativeMemoryOperand
                && sym.TryGetUsage(instr.IPRelativeMemoryAddress, out var usage))
            {
                var dst = BlockGraph.Normalize(instr.Op0Register);
                addrRegs.Remove(dst);
                if (usage.Kind == MetadataUsageKind.MethodRef
                    && (uint)usage.Index < (uint)sym.Registration.MethodSpecs.Count)
                    regs[dst] = (usage.Index, i);
                else
                    regs.Remove(dst);
                continue;
            }
            // Address of a usage global: lea reg,[rip+usage] or mov reg,imm64.
            if (instr.Op0Kind == OpKind.Register
                && ((instr.Mnemonic == Mnemonic.Lea && instr.Op1Kind == OpKind.Memory
                     && instr.IsIPRelativeMemoryOperand
                     && sym.TryGetUsage(instr.IPRelativeMemoryAddress, out var leaUsage)
                     && leaUsage.Kind == MetadataUsageKind.MethodRef
                     && (uint)leaUsage.Index < (uint)sym.Registration.MethodSpecs.Count)
                    || (instr.Mnemonic == Mnemonic.Mov && instr.Op1Kind == OpKind.Immediate64
                        && sym.TryGetUsage(instr.Immediate64, out leaUsage)
                        && leaUsage.Kind == MetadataUsageKind.MethodRef
                        && (uint)leaUsage.Index < (uint)sym.Registration.MethodSpecs.Count)))
            {
                var dst = BlockGraph.Normalize(instr.Op0Register);
                regs.Remove(dst);
                addrRegs[dst] = (leaUsage.Index, i);
                continue;
            }
            // Dereference of a usage-address register materializes the marker.
            if (instr.Mnemonic == Mnemonic.Mov && instr.Op0Kind == OpKind.Register
                && instr.Op1Kind == OpKind.Memory && instr.MemoryIndex == Register.None
                && instr.MemoryDisplacement64 == 0
                && addrRegs.TryGetValue(BlockGraph.Normalize(instr.MemoryBase), out var addrMarker))
            {
                var dst = BlockGraph.Normalize(instr.Op0Register);
                addrRegs.Remove(dst);
                regs[dst] = addrMarker;
                continue;
            }
            // Store of a tracked register to an rsp-relative slot.
            if (instr.Mnemonic == Mnemonic.Mov && instr.Op0Kind == OpKind.Memory
                && BlockGraph.Normalize(instr.MemoryBase) == Register.RSP && instr.MemoryIndex == Register.None
                && instr.Op1Kind == OpKind.Register)
            {
                var key = rspDelta + (long)instr.MemoryDisplacement64;
                if (regs.TryGetValue(BlockGraph.Normalize(instr.Op1Register), out var stored))
                    slots[key] = stored;
                else
                    slots.Remove(key);
                continue;
            }
            // Load from an rsp-relative slot.
            if (instr.Mnemonic == Mnemonic.Mov && instr.Op0Kind == OpKind.Register
                && instr.Op1Kind == OpKind.Memory
                && BlockGraph.Normalize(instr.MemoryBase) == Register.RSP && instr.MemoryIndex == Register.None)
            {
                var dst = BlockGraph.Normalize(instr.Op0Register);
                var key = rspDelta + (long)instr.MemoryDisplacement64;
                addrRegs.Remove(dst);
                if (slots.TryGetValue(key, out var loaded)) regs[dst] = loaded;
                else regs.Remove(dst);
                continue;
            }
            if (instr.FlowControl == FlowControl.Call)
            {
                foreach (var r in regs.Keys.Where(r => r is Register.RAX or Register.RCX or Register.RDX
                             or Register.R8 or Register.R9 or Register.R10 or Register.R11).ToList())
                    regs.Remove(r);
                foreach (var r in addrRegs.Keys.Where(r => r is Register.RAX or Register.RCX or Register.RDX
                             or Register.R8 or Register.R9 or Register.R10 or Register.R11).ToList())
                    addrRegs.Remove(r);
                // The callee may write its home/argument area, which overlaps
                // the outgoing slots tracked here.
                slots.Clear();
                continue;
            }
            if (instr.Op0Kind == OpKind.Register)
            {
                var dst = BlockGraph.Normalize(instr.Op0Register);
                if (instr.Mnemonic == Mnemonic.Mov && instr.Op1Kind == OpKind.Register
                    && regs.TryGetValue(BlockGraph.Normalize(instr.Op1Register), out var copied))
                {
                    regs[dst] = copied;
                    addrRegs.Remove(dst);
                }
                else if (instr.Mnemonic == Mnemonic.Mov && instr.Op1Kind == OpKind.Register
                         && addrRegs.TryGetValue(BlockGraph.Normalize(instr.Op1Register), out var copiedAddr))
                {
                    addrRegs[dst] = copiedAddr;
                    regs.Remove(dst);
                }
                else if (instr.Mnemonic is not (Mnemonic.Cmp or Mnemonic.Test))
                {
                    regs.Remove(dst);
                    addrRegs.Remove(dst);
                }
            }
        }

        (int Spec, int LoadIndex)? AtPosition(int pos)
        {
            if (pos < 4)
            {
                var reg = pos switch
                {
                    0 => Register.RCX, 1 => Register.RDX, 2 => Register.R8, _ => Register.R9,
                };
                return regs.TryGetValue(reg, out var v) ? v : null;
            }
            // Stack argument: [rsp + 0x20 + 8*(pos-4)] at the call. A tail jump's
            // stack is the caller's incoming frame, so its slots prove nothing here.
            if (isTailJmp) return null;
            var key = rspDelta + 0x20 + 8L * (pos - 4);
            return slots.TryGetValue(key, out var s) ? s : null;
        }

        if (definition < 0)
        {
            // Marker-only: a spec marker at a position is evidence only when that
            // position is exactly where the spec's own signature puts the hidden
            // MethodInfo (receiver+parameters, or one further with a return buffer).
            (int Spec, int LoadIndex)? found = null;
            var foundOffset = 0;
            var conflict = false;
            for (var pos = 0; pos < 8 && !conflict; pos++)
            {
                if (AtPosition(pos) is not { } marker) continue;
                var markerDef = sym.Registration.MethodSpecs[marker.Spec].MethodDefinitionIndex;
                if ((uint)markerDef >= (uint)sym.Metadata.Methods.Length) continue;
                var markerBase = ((sym.Metadata.Methods[markerDef].Flags & 0x10) != 0 ? 0 : 1)
                                 + sym.Metadata.Methods[markerDef].ParameterCount;
                if (pos != markerBase && pos != markerBase + 1) continue;
                if (found is { } prior && prior.Spec != marker.Spec) conflict = true;
                else if (found is null) { found = marker; foundOffset = pos - markerBase; }
                else if (foundOffset != pos - markerBase) foundOffset = 2;
            }
            if (conflict || found is not { } proven)
            {
                ShapeCounters.Hit(conflict
                    ? "generic-spec-copy:marker-only-site:conflict"
                    : "generic-spec-copy:marker-only-site:no-marker");
                return new RebindSite(-1, 0);
            }
            // Same dominance obligation as the definition-proven path.
            for (var i = proven.LoadIndex + 1; i < callIndex; i++)
                if (ins[i].FlowControl is FlowControl.ConditionalBranch or FlowControl.UnconditionalBranch
                    or FlowControl.IndirectBranch)
                {
                    ShapeCounters.Hit("generic-spec-copy:marker-only-site:branch-blocked");
                    return new RebindSite(-1, 0);
                }
            var loadIp = ins[proven.LoadIndex].IP;
            var callIp = ins[callIndex].IP;
            foreach (var instr in ins)
                if (instr.Op0Kind is OpKind.NearBranch64 or OpKind.NearBranch32
                    && instr.NearBranchTarget > loadIp && instr.NearBranchTarget <= callIp)
                {
                    ShapeCounters.Hit("generic-spec-copy:marker-only-site:branch-blocked");
                    return new RebindSite(-1, 0);
                }
            ShapeCounters.Hit("generic-spec-copy:marker-only-site:proven");
            return new RebindSite(proven.Spec, foundOffset);
        }

        var rawBase = AtPosition(basePos);
        var rawShifted = AtPosition(basePos + 1);
        bool OfDefinition((int Spec, int LoadIndex)? v) =>
            v is { } x && sym.Registration.MethodSpecs[x.Spec].MethodDefinitionIndex == definition;
        var atBase = OfDefinition(rawBase) ? rawBase : null;
        var atShifted = OfDefinition(rawShifted) ? rawShifted : null;
        // A branch between the marker load and the call means the load may not
        // dominate this site; so does a direct branch anywhere in the caller
        // whose target lands after the load (a path that skips it). Either
        // makes the site unproven.
        bool Dominates((int Spec, int LoadIndex) v)
        {
            for (var i = v.LoadIndex + 1; i < callIndex; i++)
                if (ins[i].FlowControl is FlowControl.ConditionalBranch or FlowControl.UnconditionalBranch
                    or FlowControl.IndirectBranch)
                    return false;
            var loadIp = ins[v.LoadIndex].IP;
            var callIp = ins[callIndex].IP;
            foreach (var instr in ins)
                if (instr.Op0Kind is OpKind.NearBranch64 or OpKind.NearBranch32
                    && instr.NearBranchTarget > loadIp && instr.NearBranchTarget <= callIp)
                    return false;
            return true;
        }
        var branchBlocked = false;
        if (atBase is { } b && !Dominates(b)) { atBase = null; branchBlocked = true; }
        if (atShifted is { } s2 && !Dominates(s2)) { atShifted = null; branchBlocked = true; }
        var site = (atBase, atShifted) switch
        {
            ({ } x, { } y) when x.Spec == y.Spec => new RebindSite(x.Spec, 2),
            ({ } x, null) => new RebindSite(x.Spec, 0),
            (null, { } y) => new RebindSite(y.Spec, 1),
            _ => new RebindSite(-1, 0),
        };
        ShapeCounters.Hit(site.Spec >= 0
            ? $"generic-spec-copy:rebind-site:proven:pos{basePos + site.Offset}"
            : branchBlocked ? "generic-spec-copy:rebind-site:branch-blocked"
            : rawBase is not null || rawShifted is not null ? "generic-spec-copy:rebind-site:other-definition"
            : isTailJmp && basePos >= 4 ? "generic-spec-copy:rebind-site:tail-stack"
            : regs.Count > 0 || slots.Count > 0 ? "generic-spec-copy:rebind-site:marker-elsewhere"
            : "generic-spec-copy:rebind-site:no-marker-tracked");
        if (site.Spec < 0 && ShapeCounters.Enabled)
        {
            // Ceiling detail for unproven sites: does the caller load a spec usage of
            // this definition anywhere, and how far before the call? A load outside the
            // tracking window or in another form is a provable-location candidate; no
            // load at all means the marker arrives from the caller's own context.
            var nearest = -1;
            var anyForm = false;
            for (var i = 0; i < callIndex; i++)
            {
                var instr = ins[i];
                if (!instr.IsIPRelativeMemoryOperand
                    || !sym.TryGetUsage(instr.IPRelativeMemoryAddress, out var u)
                    || u.Kind != MetadataUsageKind.MethodRef
                    || (uint)u.Index >= (uint)sym.Registration.MethodSpecs.Count
                    || sym.Registration.MethodSpecs[u.Index].MethodDefinitionIndex != definition)
                    continue;
                anyForm = true;
                if (instr.Mnemonic == Mnemonic.Mov && instr.Op0Kind == OpKind.Register)
                    nearest = i;
            }
            var bucket = nearest < 0 ? anyForm ? "other-form" : "no-load"
                : callIndex - nearest <= 64 ? "in-window-lost"
                : callIndex - nearest <= 256 ? "far-65-256" : "far-257+";
            ShapeCounters.Hit($"generic-spec-copy:rebind-site-nomarker:{bucket}:tail{(isTailJmp ? 1 : 0)}");
        }
        return site;
    }

    /// <summary>
    /// The identity a generic-spec copy is attributed to: the single self-spec usage when one is proven,
    /// the registered original when every original is the same non-generic identity, otherwise null.
    /// A self-spec usage constructs the symbol for that exact instantiation even when no registered
    /// body carries it (the copy itself is that instantiation's body).
    /// </summary>
    internal static NativeSymbol? ChooseSpec(IEnumerable<NativeSymbol> originals, IReadOnlyList<NativeSymbol> selfSpecs)
    {
        if (selfSpecs.Count == 1) return selfSpecs[0];
        if (selfSpecs.Count > 1) return null;
        NativeSymbol? chosen = null;
        foreach (var o in originals)
        {
            if (o.MethodSpecIndex >= 0) return null;
            if (chosen is null) chosen = o;
            else if (o.MethodIndex != chosen.MethodIndex) return null;
            else if (o.Va < chosen.Va) chosen = o;
        }
        return chosen;
    }

    /// <summary>
    /// Method-spec usages of <paramref name="definition"/> that the body dereferences as its own
    /// generic context: the usage global is loaded into a register and that register (or a copy of it)
    /// is read at the MethodInfo klass offset (0x20), the initialised flag offset (0x38), or through
    /// the klass at the rgctx offset (0xC0). A usage merely loaded into an argument register for a
    /// call is not self evidence.
    /// </summary>
    internal static List<NativeSymbol> SelfSpecUsages(
        NativeSymbolizer sym, IReadOnlyList<Instruction> ins, int definition)
    {
        var found = new Dictionary<int, NativeSymbol>();
        // Register -> spec index whose MethodInfo pointer it currently holds.
        var holders = new Dictionary<Register, int>();
        foreach (var i in ins)
        {
            if (i.Mnemonic == Mnemonic.Int3) continue;
            // Load of a usage global: mov reg, [rip+usage] / lea reg, [rip+usage].
            if (i.Op0Kind == OpKind.Register && i.Op1Kind == OpKind.Memory && i.IsIPRelativeMemoryOperand
                && sym.TryGetUsage(i.IPRelativeMemoryAddress, out var usage)
                && usage.Kind == MetadataUsageKind.MethodRef
                && (uint)usage.Index < (uint)sym.Registration.MethodSpecs.Count
                && sym.Registration.MethodSpecs[usage.Index].MethodDefinitionIndex == definition)
            {
                if (i.Mnemonic == Mnemonic.Mov)
                    holders[BlockGraph.Normalize(i.Op0Register)] = usage.Index;
                continue;
            }
            // Dereference of a holder at a self-rgctx offset proves the usage is this body's own.
            if ((i.Op0Kind == OpKind.Memory || i.Op1Kind == OpKind.Memory) && i.MemoryIndex == Register.None
                && holders.TryGetValue(BlockGraph.Normalize(i.MemoryBase), out var spec)
                && (long)i.MemoryDisplacement64 is 0x20 or 0x38)
            {
                found[spec] = new NativeSymbol(0, definition, spec,
                    MethodAddressMap.SpecDisplayName(sym.Metadata, sym.Model, sym.Registration, sym.Names,
                        sym.Registration.MethodSpecs[spec]), null);
            }
            // Register copy propagates the holder; any other write to a holder clears it.
            if (i.Op0Kind == OpKind.Register)
            {
                var dst = BlockGraph.Normalize(i.Op0Register);
                if (i.Mnemonic == Mnemonic.Mov && i.Op1Kind == OpKind.Register
                    && holders.TryGetValue(BlockGraph.Normalize(i.Op1Register), out var copied))
                    holders[dst] = copied;
                else if (i.Mnemonic is not (Mnemonic.Cmp or Mnemonic.Test))
                    holders.Remove(dst);
            }
            if (i.FlowControl == FlowControl.Call)
            {
                // Volatile registers do not survive a call; callee-saved holders do.
                foreach (var r in holders.Keys.Where(r => r is Register.RAX or Register.RCX or Register.RDX
                             or Register.R8 or Register.R9 or Register.R10 or Register.R11).ToList())
                    holders.Remove(r);
            }
        }
        return [.. found.Values.OrderBy(s => s.MethodSpecIndex)];
    }

    /// <summary>
    /// The single spec whose generic context this body provably <i>uses</i>: a method-spec
    /// usage is loaded, its rgctx_data is read (<c>[method+0x38]</c>, or through the klass
    /// at <c>[method+0x20]</c> then <c>[klass+0xC0]</c>), and an rgctx entry slot is
    /// dereferenced. Loading a callee's MethodInfo to pass as a hidden argument, or testing
    /// its rgctx_data for metadata initialisation, never dereferences an entry slot; using
    /// an entry is what the instantiation's own (or enclosing generic) body does. Exactly
    /// one chain-proven spec attributes the copy regardless of body length, other spec
    /// usages (callees), or load position; two chain-proven specs decline.
    /// </summary>
    internal static NativeSymbol? RgctxChainSpec(NativeSymbolizer sym, IReadOnlyList<Instruction> ins)
    {
        if (Environment.GetEnvironmentVariable("IL2CPPSTUDIO_NO_GENERIC_SPEC_RGCTX_CHAIN") == "1")
            return null;
        // Register -> spec index, by derivation stage.
        var holders = new Dictionary<Register, int>();
        var klasses = new Dictionary<Register, int>();
        var rgctxs = new Dictionary<Register, int>();
        var slots = new Dictionary<long, (int Spec, int Stage)>();
        var proven = new HashSet<int>();
        long rspDelta = 0;

        void ClearReg(Register r)
        {
            holders.Remove(r);
            klasses.Remove(r);
            rgctxs.Remove(r);
        }

        foreach (var i in ins)
        {
            if (i.Mnemonic == Mnemonic.Int3) continue;
            if (i.Mnemonic == Mnemonic.Push) rspDelta -= 8;
            else if (i.Mnemonic == Mnemonic.Pop) rspDelta += 8;
            else if (i.Mnemonic is Mnemonic.Sub or Mnemonic.Add
                     && i.Op0Kind == OpKind.Register && BlockGraph.Normalize(i.Op0Register) == Register.RSP
                     && i.Op1Kind is OpKind.Immediate8 or OpKind.Immediate8to32 or OpKind.Immediate32
                         or OpKind.Immediate8to64 or OpKind.Immediate32to64)
                rspDelta += i.Mnemonic == Mnemonic.Sub ? -(long)i.GetImmediate(1) : (long)i.GetImmediate(1);

            // Entry-slot dereference through a proven rgctx register.
            if ((i.Op0Kind == OpKind.Memory || i.Op1Kind == OpKind.Memory)
                && i.MemoryIndex == Register.None
                && rgctxs.TryGetValue(BlockGraph.Normalize(i.MemoryBase), out var entrySpec)
                && (long)i.MemoryDisplacement64 >= 0 && (long)i.MemoryDisplacement64 % 8 == 0)
                proven.Add(entrySpec);

            // Load of a usage global.
            if (i.Mnemonic == Mnemonic.Mov && i.Op0Kind == OpKind.Register
                && i.Op1Kind == OpKind.Memory && i.IsIPRelativeMemoryOperand
                && sym.TryGetUsage(i.IPRelativeMemoryAddress, out var usage))
            {
                var dst = BlockGraph.Normalize(i.Op0Register);
                ClearReg(dst);
                if (usage.Kind == MetadataUsageKind.MethodRef
                    && (uint)usage.Index < (uint)sym.Registration.MethodSpecs.Count)
                    holders[dst] = usage.Index;
                continue;
            }
            // Derivation loads: [holder+0x20] klass, [holder+0x38] rgctx, [klass+0xC0] rgctx,
            // and rsp-slot reloads of spilled stage values.
            if (i.Mnemonic == Mnemonic.Mov && i.Op0Kind == OpKind.Register && i.Op1Kind == OpKind.Memory
                && i.MemoryIndex == Register.None)
            {
                var dst = BlockGraph.Normalize(i.Op0Register);
                var baseReg = BlockGraph.Normalize(i.MemoryBase);
                var disp = (long)i.MemoryDisplacement64;
                int? stage = null;
                var spec = -1;
                if (disp == 0x20 && holders.TryGetValue(baseReg, out spec)) stage = 1;
                else if (disp == 0x38 && holders.TryGetValue(baseReg, out spec)) stage = 2;
                else if (disp == 0xC0 && klasses.TryGetValue(baseReg, out spec)) stage = 2;
                else if (baseReg == Register.RSP
                         && slots.TryGetValue(rspDelta + disp, out var spilled))
                {
                    spec = spilled.Spec;
                    stage = spilled.Stage;
                }
                ClearReg(dst);
                if (stage == 0) holders[dst] = spec;
                else if (stage == 1) klasses[dst] = spec;
                else if (stage == 2) rgctxs[dst] = spec;
                continue;
            }
            // Spill of a stage value to an rsp-relative slot.
            if (i.Mnemonic == Mnemonic.Mov && i.Op0Kind == OpKind.Memory
                && BlockGraph.Normalize(i.MemoryBase) == Register.RSP && i.MemoryIndex == Register.None
                && i.Op1Kind == OpKind.Register)
            {
                var src = BlockGraph.Normalize(i.Op1Register);
                var key = rspDelta + (long)i.MemoryDisplacement64;
                if (holders.TryGetValue(src, out var hs)) slots[key] = (hs, 0);
                else if (klasses.TryGetValue(src, out var ks)) slots[key] = (ks, 1);
                else if (rgctxs.TryGetValue(src, out var rs)) slots[key] = (rs, 2);
                else slots.Remove(key);
                continue;
            }
            if (i.FlowControl == FlowControl.Call)
            {
                foreach (var r in holders.Keys.Concat(klasses.Keys).Concat(rgctxs.Keys).Distinct()
                             .Where(r => r is Register.RAX or Register.RCX or Register.RDX
                                 or Register.R8 or Register.R9 or Register.R10 or Register.R11).ToList())
                    ClearReg(r);
                continue;
            }
            if (i.Op0Kind == OpKind.Register)
            {
                var dst = BlockGraph.Normalize(i.Op0Register);
                if (i.Mnemonic == Mnemonic.Mov && i.Op1Kind == OpKind.Register)
                {
                    var src = BlockGraph.Normalize(i.Op1Register);
                    var h = holders.GetValueOrDefault(src, -1);
                    var k = klasses.GetValueOrDefault(src, -1);
                    var g = rgctxs.GetValueOrDefault(src, -1);
                    ClearReg(dst);
                    if (h >= 0) holders[dst] = h;
                    if (k >= 0) klasses[dst] = k;
                    if (g >= 0) rgctxs[dst] = g;
                }
                else if (i.Mnemonic is not (Mnemonic.Cmp or Mnemonic.Test))
                    ClearReg(dst);
            }
        }
        if (proven.Count != 1) return null;
        var chosen = proven.Single();
        var definition = sym.Registration.MethodSpecs[chosen].MethodDefinitionIndex;
        return new NativeSymbol(0, definition, chosen,
            MethodAddressMap.SpecDisplayName(sym.Metadata, sym.Model, sym.Registration, sym.Names,
                sym.Registration.MethodSpecs[chosen]), null);
    }

    /// <summary>
    /// Identity from the body alone, for copies no registered body shape-matches: the body
    /// references exactly one method-spec usage (and no method-definition usage), loads it within
    /// the first eight instructions, and dereferences it as its own generic context
    /// (<see cref="SelfSpecUsages"/>). A caller passing a callee's MethodInfo as a hidden argument
    /// loads the usage value without dereferencing its klass/rgctx offsets, so the dereference is
    /// the discriminating obligation; several specs or a late load decline.
    /// </summary>
    internal static NativeSymbol? SelfSpecOnly(NativeSymbolizer sym, IReadOnlyList<Instruction> ins)
    {
        if (Environment.GetEnvironmentVariable("IL2CPPSTUDIO_NO_GENERIC_SPEC_SELF") == "1") return null;
        // Rgctx-chain tier: entry-slot use proves identity without the
        // length/single-spec/early-load limits below. Counted separately from
        // the definition-proven chain tier; the caller also counts this under
        // matched-self-spec, so the two counters overlap by design.
        if (RgctxChainSpec(sym, ins) is { } chain)
        {
            ShapeCounters.Hit("generic-spec-copy:matched-self-spec-chain");
            return chain;
        }
        NativeSymbol? Decline(string stage)
        {
            ShapeCounters.Hit($"generic-spec-copy:self-decline:{stage}");
            return null;
        }
        var count = ins.Count(i => i.Mnemonic != Mnemonic.Int3);
        if (count is < 3 or > 80) return Decline(count < 3 ? "too-small" : "too-long");
        var specs = new HashSet<int>();
        var firstLoad = int.MaxValue;
        var seen = 0;
        foreach (var i in ins)
        {
            if (i.Mnemonic == Mnemonic.Int3) continue;
            seen++;
            if (!i.IsIPRelativeMemoryOperand || !sym.TryGetUsage(i.IPRelativeMemoryAddress, out var usage))
                continue;
            if (usage.Kind == MetadataUsageKind.MethodDef) return Decline("methoddef-usage");
            if (usage.Kind != MetadataUsageKind.MethodRef) continue;
            specs.Add(usage.Index);
            if (i.Mnemonic == Mnemonic.Mov && i.Op0Kind == OpKind.Register)
                firstLoad = Math.Min(firstLoad, seen);
        }
        if (specs.Count != 1) return Decline(specs.Count == 0 ? "no-spec" : "multi-spec");
        if (firstLoad > 8) return Decline("late-load");
        var spec = specs.Single();
        if ((uint)spec >= (uint)sym.Registration.MethodSpecs.Count) return Decline("bad-spec");
        var definition = sym.Registration.MethodSpecs[spec].MethodDefinitionIndex;
        var self = SelfSpecUsages(sym, ins, definition);
        return self.Count == 1 && self[0].MethodSpecIndex == spec ? self[0] : Decline("not-self-deref");
    }

    private static bool IsGenericOriginal(NativeSymbolizer sym, NativeSymbol s)
    {
        if (s.MethodSpecIndex >= 0) return true;
        if ((uint)s.MethodIndex >= (uint)sym.Metadata.Methods.Length) return false;
        var def = sym.Metadata.Methods[s.MethodIndex];
        if (def.GenericContainerIndex >= 0) return true;
        // A method of a type nested inside a generic type is instantiated with it.
        var type = def.DeclaringType;
        for (var depth = 0; depth < 8 && (uint)type < (uint)sym.Metadata.TypeDefinitions.Length; depth++)
        {
            var typeDef = sym.Metadata.TypeDefinitions[type];
            if (typeDef.GenericContainerIndex >= 0) return true;
            type = typeDef.DeclaringTypeIndex;
        }
        return false;
    }

    private static bool TryNormOriginals(
        ConcurrentDictionary<string, ConcurrentBag<NativeSymbol>>[] originalsByNorm, string[] norm,
        out ConcurrentBag<NativeSymbol> originals, out string tier)
    {
        // Strongest normalized variant first; a variant whose originals span several
        // definitions is not skipped in favour of a weaker variant (that would hide
        // the ambiguity), it is returned so the caller's ambiguity decline applies.
        for (var v = 0; v < 4; v++)
        {
            if (originalsByNorm[v].TryGetValue(norm[v], out var bag) && !bag.IsEmpty)
            {
                originals = bag;
                tier = v switch
                {
                    0 => "matched-norm1", 1 => "matched-norm1bag",
                    2 => "matched-norm2", _ => "matched-norm2bag",
                };
                return true;
            }
        }
        originals = [];
        tier = "";
        return false;
    }

    /// <summary>
    /// Normalized abstract fingerprint for copies whose exact/loose/bag shape differs from
    /// every registered body only in instantiation- or translation-unit-specific detail:
    /// frame setup (push/pop, rsp adjustment, rbp frame) is dropped, internal branch
    /// targets lose their offset, registers are abstracted, immediates are bucketed
    /// (exact when small, where they carry field/enum identity), frame displacements are
    /// dropped (stack layout follows the instantiation's struct sizes), and instruction
    /// families merge the variants a type argument selects between (movzx/movsx/movsxd,
    /// signed vs unsigned conditional branches and setcc/cmov, test vs cmp-with-zero,
    /// xor-zeroing vs mov-zero, inc/dec vs add/sub-one, string-op widths). Level 2
    /// additionally drops object displacements and memory sizes (field offsets follow
    /// the instantiation's layout), unknown call targets and non-usage globals lose
    /// their address, immediates keep only zero/non-zero, and float instruction widths
    /// merge. Usage identities stay abstracted exactly as in <see cref="AbstractPrint"/>
    /// (definition-level; string literals exact at level 1, kind-only at level 2 is
    /// deliberately not used — a different literal is a different computation).
    /// This shape is only ever a definition hypothesis: attribution still requires a
    /// self-spec, rgctx-chain, or call-site rebinding proof, and several definitions
    /// sharing the normalized shape decline as ambiguous.
    /// </summary>
    internal static string NormalizedPrint(
        NativeSymbolizer? sym, RuntimeHelperMap? map, IReadOnlyList<Instruction> ins, ulong start, ulong end,
        int level, bool bag) =>
        NormalizedPrints(sym, map, ins, start, end)[(level - 1) * 2 + (bag ? 1 : 0)];

    /// <summary>All four normalized variants (level 1/2 x sequence/bag) in one pass.</summary>
    internal static string[] NormalizedPrints(
        NativeSymbolizer? sym, RuntimeHelperMap? map, IReadOnlyList<Instruction> ins, ulong start, ulong end)
    {
        var parts = new[] { new List<string>(ins.Count), new List<string>(ins.Count) };
        foreach (var i in ins)
        {
            if (IsFrameSetup(i)) continue;
            // Zeroing idioms and test/cmp-with-zero are one token each, whichever
            // spelling the compiler chose for this instantiation.
            if (i.Mnemonic is Mnemonic.Xor or Mnemonic.Sub && i.OpCount == 2
                && i.Op0Kind == OpKind.Register && i.Op1Kind == OpKind.Register
                && BlockGraph.Normalize(i.Op0Register) == BlockGraph.Normalize(i.Op1Register))
            {
                parts[0].Add("mov:r,i0,");
                parts[1].Add("mov:r,i0,");
                continue;
            }
            if (i.Mnemonic == Mnemonic.Test && i.OpCount == 2
                && i.Op0Kind == OpKind.Register && i.Op1Kind == OpKind.Register
                && BlockGraph.Normalize(i.Op0Register) == BlockGraph.Normalize(i.Op1Register))
            {
                parts[0].Add("cmp:r,i0,");
                parts[1].Add("cmp:r,i0,");
                continue;
            }
            for (var level = 1; level <= 2; level++)
            {
                var sb = new StringBuilder(32);
                sb.Append(NormalizedFamily(i, level)).Append(':');
                if (i.Mnemonic is Mnemonic.Inc or Mnemonic.Dec)
                {
                    AppendNormalizedOperand(sym, map, i, 0, start, end, level, sb);
                    sb.Append(level >= 2 ? "i," : i.Mnemonic == Mnemonic.Inc ? "i1," : "i-1,");
                }
                else
                    for (var op = 0; op < i.OpCount; op++)
                        AppendNormalizedOperand(sym, map, i, op, start, end, level, sb);
                parts[level - 1].Add(sb.ToString());
            }
        }
        var result = new string[4];
        for (var level = 0; level < 2; level++)
        {
            result[level * 2] = string.Join(";", parts[level]);
            parts[level].Sort(StringComparer.Ordinal);
            result[level * 2 + 1] = string.Join(";", parts[level]);
        }
        return result;
    }

    /// <summary>Memory operand width in bytes; signed vs unsigned load of the same
    /// width is a variant the type argument selects between.</summary>
    private static int MemoryWidth(MemorySize size) => size switch
    {
        MemorySize.UInt8 or MemorySize.Int8 => 1,
        MemorySize.UInt16 or MemorySize.Int16 => 2,
        MemorySize.UInt32 or MemorySize.Int32 or MemorySize.Float32 => 4,
        MemorySize.UInt64 or MemorySize.Int64 or MemorySize.Float64 => 8,
        MemorySize.UInt128 or MemorySize.Int128 or MemorySize.Float128 => 16,
        MemorySize.UInt256 or MemorySize.Int256 => 32,
        MemorySize.UInt512 or MemorySize.Int512 => 64,
        _ => (int)size,
    };

    private static bool IsFrameSetup(in Instruction i)
    {
        switch (i.Mnemonic)
        {
            case Mnemonic.Int3 or Mnemonic.Nop or Mnemonic.Push or Mnemonic.Pop
                or Mnemonic.Leave or Mnemonic.Endbr64:
                return true;
            case Mnemonic.Sub or Mnemonic.Add or Mnemonic.And:
                return i.Op0Kind == OpKind.Register
                       && BlockGraph.Normalize(i.Op0Register) == Register.RSP
                       && i.Op1Kind is OpKind.Immediate8 or OpKind.Immediate8to32 or OpKind.Immediate32
                           or OpKind.Immediate8to64 or OpKind.Immediate32to64;
            case Mnemonic.Lea:
                return i.Op0Kind == OpKind.Register
                       && BlockGraph.Normalize(i.Op0Register) == Register.RBP
                       && i.Op1Kind == OpKind.Memory
                       && BlockGraph.Normalize(i.MemoryBase) == Register.RSP;
            case Mnemonic.Mov:
                return i.Op0Kind == OpKind.Register && i.Op1Kind == OpKind.Register
                       && ((BlockGraph.Normalize(i.Op0Register) == Register.RBP
                            && BlockGraph.Normalize(i.Op1Register) == Register.RSP)
                           || (BlockGraph.Normalize(i.Op0Register) == Register.RSP
                               && BlockGraph.Normalize(i.Op1Register) == Register.RBP));
            default:
                return false;
        }
    }

    internal static string NormalizedFamily(in Instruction i, int level)
    {
        if (i.FlowControl == FlowControl.ConditionalBranch) return "jcc";
        var name = i.Mnemonic.ToString();
        if (name.StartsWith("Set", StringComparison.Ordinal)) return "setcc";
        if (name.StartsWith("Cmov", StringComparison.Ordinal)) return "cmov";
        return i.Mnemonic switch
        {
            Mnemonic.Mov or Mnemonic.Movzx or Mnemonic.Movsx or Mnemonic.Movsxd
                or Mnemonic.Movaps or Mnemonic.Movups or Mnemonic.Movdqa or Mnemonic.Movdqu
                or Mnemonic.Movss or Mnemonic.Movq or Mnemonic.Movd or Mnemonic.Movmskps
                or Mnemonic.Movmskpd => "mov",
            Mnemonic.Movsb or Mnemonic.Movsw or Mnemonic.Movsq => "movs",
            Mnemonic.Stosb or Mnemonic.Stosw or Mnemonic.Stosd or Mnemonic.Stosq => "stos",
            Mnemonic.Lodsb or Mnemonic.Lodsw or Mnemonic.Lodsd or Mnemonic.Lodsq => "lods",
            Mnemonic.Scasb or Mnemonic.Scasw or Mnemonic.Scasd or Mnemonic.Scasq => "scas",
            Mnemonic.Cmpsb or Mnemonic.Cmpsw or Mnemonic.Cmpsd or Mnemonic.Cmpsq => "cmps",
            Mnemonic.Cmp or Mnemonic.Test => "cmp",
            Mnemonic.Inc => "add",
            Mnemonic.Dec => "sub",
            _ when level >= 2 && (name.StartsWith("Cvt", StringComparison.Ordinal)
                                  || name.StartsWith("Cvtt", StringComparison.Ordinal)) => "cvt",
            _ when level >= 2 && name.Length > 3 && name[..^2] is "Add" or "Sub" or "Mul" or "Div"
                                  or "Min" or "Max" or "Sqrt" or "And" or "Or" or "Xor"
                                  && name[^2..] is "ps" or "pd" or "ss" or "sd" => name[..^2].ToLowerInvariant() + "f",
            _ => name.ToLowerInvariant(),
        };
    }

    private static void AppendNormalizedOperand(
        NativeSymbolizer? sym, RuntimeHelperMap? map, in Instruction i, int op,
        ulong start, ulong end, int level, StringBuilder sb)
    {
        switch (i.GetOpKind(op))
        {
            case OpKind.Register:
                sb.Append(BlockGraph.Normalize(i.GetOpRegister(op)) is Register.RSP or Register.RBP ? "f" : "r");
                break;
            case OpKind.NearBranch16 or OpKind.NearBranch32 or OpKind.NearBranch64:
            {
                var t = i.NearBranchTarget;
                if (t >= start && t < end) sb.Append('L');
                else
                {
                    var token = TargetToken(sym, map, t);
                    sb.Append(level >= 2 && token.StartsWith('A') ? "A" : token);
                }
                break;
            }
            case OpKind.Memory when i.IsIPRelativeMemoryOperand
                                    || (i.MemoryBase == Register.None && i.MemoryIndex == Register.None
                                        && i.MemoryDisplacement32 != 0):
            {
                var token = UsageToken(sym, i);
                sb.Append(level >= 2 && token.StartsWith('M') && token != "Mflag" ? "Mglobal" : token);
                if (level < 2) sb.Append(',').Append(MemoryWidth(i.MemorySize));
                break;
            }
            case OpKind.Memory:
            {
                var frame = BlockGraph.Normalize(i.MemoryBase) is Register.RSP or Register.RBP;
                if (frame && i.MemoryIndex == Register.None)
                    sb.Append(level >= 2 ? "mf" : $"mf,{MemoryWidth(i.MemorySize)}");
                else if (level >= 2)
                    sb.Append($"mo,{(i.MemoryIndex == Register.None ? 0 : 1)}");
                else
                    sb.Append($"mo,{(i.MemoryIndex == Register.None ? 0 : 1)},{i.MemoryIndexScale},{i.MemoryDisplacement64:X},{MemoryWidth(i.MemorySize)}");
                break;
            }
            case OpKind.Immediate8 or OpKind.Immediate16 or OpKind.Immediate32 or OpKind.Immediate64
                or OpKind.Immediate8_2nd or OpKind.Immediate8to16 or OpKind.Immediate8to32
                or OpKind.Immediate8to64 or OpKind.Immediate32to64:
            {
                var value = (long)i.GetImmediate(op);
                if (level >= 2) sb.Append(value == 0 ? "i0" : "i");
                else if (value is >= -0x100 and <= 0x100) sb.Append('i').Append(value);
                else sb.Append("iL");
                break;
            }
            default:
                sb.Append('k').Append((int)i.GetOpKind(op));
                break;
        }
        sb.Append(',');
    }

    internal static string AbstractPrint(
        NativeSymbolizer sym, RuntimeHelperMap? map, IReadOnlyList<Instruction> ins, ulong start, ulong end,
        bool loose = false, bool bag = false)
    {
        var parts = new List<string>(ins.Count);
        foreach (var i in ins)
        {
            if (i.Mnemonic == Mnemonic.Int3) continue;
            var sb = new StringBuilder(32);
            sb.Append((int)i.Code).Append(':');
            for (var op = 0; op < i.OpCount; op++)
            {
                switch (i.GetOpKind(op))
                {
                    case OpKind.Register: sb.Append(loose ? "r" : $"r{(int)i.GetOpRegister(op)}"); break;
                    case OpKind.NearBranch16 or OpKind.NearBranch32 or OpKind.NearBranch64:
                        var t = i.NearBranchTarget;
                        sb.Append(t >= start && t < end ? $"L{t - start:X}" : TargetToken(sym, map, t));
                        break;
                    case OpKind.Memory when i.IsIPRelativeMemoryOperand:
                        sb.Append(UsageToken(sym, i));
                        break;
                    case OpKind.Memory when i.MemoryBase == Register.None && i.MemoryIndex == Register.None
                                            && i.MemoryDisplacement32 != 0:
                        sb.Append(UsageToken(sym, i));
                        break;
                    case OpKind.Memory:
                        // Loose tier keeps the frame-vs-object distinction and the displacement
                        // (field identity) but not which register holds the base.
                        sb.Append(loose
                            ? $"m{(BlockGraph.Normalize(i.MemoryBase) is Register.RSP or Register.RBP ? "f" : "o")},{(i.MemoryIndex == Register.None ? 0 : 1)},{i.MemoryIndexScale},{i.MemoryDisplacement64:X},{(int)i.MemorySize}"
                            : $"m{(int)i.MemoryBase},{(int)i.MemoryIndex},{i.MemoryIndexScale},{i.MemoryDisplacement64:X},{(int)i.MemorySize},{(int)i.MemorySegment}");
                        break;
                    case OpKind.Immediate8 or OpKind.Immediate16 or OpKind.Immediate32 or OpKind.Immediate64
                        or OpKind.Immediate8_2nd or OpKind.Immediate8to16 or OpKind.Immediate8to32
                        or OpKind.Immediate8to64 or OpKind.Immediate32to64:
                        sb.Append('i').Append(i.GetImmediate(op).ToString("X"));
                        break;
                    default:
                        sb.Append('k').Append((int)i.GetOpKind(op)).Append(',').Append((int)i.MemorySegment);
                        break;
                }
                sb.Append(',');
            }
            parts.Add(sb.ToString());
        }
        if (bag) parts.Sort(StringComparer.Ordinal);
        return string.Join(";", parts);
    }

    private static string TargetToken(NativeSymbolizer? sym, RuntimeHelperMap? map, ulong target)
    {
        var candidates = sym?.Map.CandidatesAt(target) ?? [];
        if (candidates.Count > 0)
        {
            var definitions = candidates.Select(c => c.MethodIndex).Distinct().Order().ToList();
            return definitions.Count == 1 ? $"D{definitions[0]}" : $"D{string.Join("/", definitions)}";
        }
        var kind = map?.KindOf(target) ?? RuntimeHelperKind.Unknown;
        return kind != RuntimeHelperKind.Unknown ? $"H{kind}" : $"A{target:X}";
    }

    private static string UsageToken(NativeSymbolizer? sym, in Instruction i)
    {
        var addr = i.IsIPRelativeMemoryOperand ? i.IPRelativeMemoryAddress : i.MemoryDisplacement32;
        if (sym is null || !sym.TryGetUsage(addr, out var usage))
            return FunctionFingerprint.IsGuardFlagShape(i) ? "Mflag" : $"M{addr:X}";
        return usage.Kind switch
        {
            // Instantiation-specific: abstract to the definition the usage names.
            MetadataUsageKind.MethodRef when (uint)usage.Index < (uint)sym.Registration.MethodSpecs.Count =>
                $"Umethod{sym.Registration.MethodSpecs[usage.Index].MethodDefinitionIndex}",
            MetadataUsageKind.MethodDef => $"Umethod{usage.Index}",
            MetadataUsageKind.TypeInfo or MetadataUsageKind.Il2CppType => TypeToken(sym, usage),
            MetadataUsageKind.FieldInfo or MetadataUsageKind.FieldRva => FieldToken(sym, usage),
            // String literal identity is part of the computation: exact.
            _ => $"U{(int)usage.Kind}:{usage.Index}",
        };
    }

    /// <summary>A field usage abstracted to its declaring type definition and field slot:
    /// copies of one generic instantiation reference the same field through different
    /// field-ref entries, so the exact usage index differs while the field does not.</summary>
    private static string FieldToken(NativeSymbolizer sym, MetadataUsage usage)
    {
        if ((uint)usage.Index < (uint)sym.Metadata.FieldRefs.Length)
        {
            var fieldRef = sym.Metadata.FieldRefs[usage.Index];
            if (sym.Registration.TryGetType(fieldRef.TypeIndex, out var type))
            {
                var td = sym.Registration.TypeDefIndexOf(type);
                if (td >= 0) return $"Ufield{td}:{fieldRef.FieldIndex}";
            }
        }
        return $"U{(int)usage.Kind}:{usage.Index}";
    }

    private static string TypeToken(NativeSymbolizer sym, MetadataUsage usage)
    {
        if (sym.Registration.TryGetType(usage.Index, out var type))
        {
            var td = sym.Registration.TypeDefIndexOf(type);
            if (td >= 0) return $"Utype{td}";
        }
        return $"U{(int)usage.Kind}:{usage.Index}";
    }
}
