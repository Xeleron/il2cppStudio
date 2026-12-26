using AsmResolver.DotNet.Signatures;
using Iced.Intel;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Diagnostics;

namespace Il2CppStudio.Core.Lifting;

/// <summary>
/// Forward receiver-type proof for a folded struct constructor call on an
/// untyped stack slot. The slot's type is often only named by a later use in
/// the same block: the constructed value's address (or a whole-struct copy of
/// it) is passed to a call whose receiver or parameter type is one struct
/// type. When nothing between the constructor call and that use stores into
/// the slot, lets its address escape, or passes it to an unidentified call,
/// the later type is the type the constructor constructed. Every ambiguous
/// shape declines: an intervening store, an escaping address, a later call
/// whose folded candidates disagree on the slot's type, or a type no
/// constructor candidate declares.
/// </summary>
public sealed partial class CallDispatcher
{
    /// <summary>Native instructions of the method being lifted, for the forward scan.</summary>
    internal IReadOnlyList<Instruction>? ForwardInstructions { get; set; }

    /// <summary>Index of the call being dispatched within <see cref="ForwardInstructions"/>.</summary>
    internal int ForwardIndex { get; set; } = -1;

    /// <summary>End index (exclusive) of the block containing the dispatched call.</summary>
    internal int ForwardBlockEnd { get; set; } = -1;

    /// <summary>Block graph of the method being lifted, for successor paths.</summary>
    internal BlockGraph? ForwardGraph { get; set; }

    private static readonly Register[] ForwardGprs =
    [
        Register.RAX, Register.RBX, Register.RCX, Register.RDX, Register.RSI, Register.RDI,
        Register.RBP, Register.R8, Register.R9, Register.R10, Register.R11, Register.R12,
        Register.R13, Register.R14, Register.R15,
    ];

    private static readonly Register[] ForwardArgRegs =
        [Register.RCX, Register.RDX, Register.R8, Register.R9];

    private static readonly Register[] ForwardVolatile =
    [
        Register.RAX, Register.RCX, Register.RDX, Register.R8, Register.R9, Register.R10,
        Register.R11, Register.XMM0, Register.XMM1, Register.XMM2, Register.XMM3,
        Register.XMM4, Register.XMM5,
    ];

    /// <summary>
    /// The struct type a later same-block use proves for the slot at
    /// <paramref name="slotKey"/>, or -1 when no bounded proof exists. Only
    /// folded constructor candidates on value types are considered: the
    /// constructed type must be declared by exactly one of them.
    /// </summary>
    private int ForwardReceiverTypeDef(long slotKey, IReadOnlyList<NativeSymbol> candidates)
    {
        if (ArgumentLocations.Abi != NativeAbi.Win64
            || ForwardInstructions is not { } instructions
            || ForwardIndex < 0 || ForwardBlockEnd <= ForwardIndex + 1)
            return -1;

        var md = sym.Metadata;
        var candidateDecls = new List<int>();
        foreach (var candidate in candidates)
        {
            var effective = EffectiveIndex(candidate);
            if (effective < 0) return -1;
            var def = md.Methods[effective];
            if ((def.Flags & 0x0010) != 0 || md.GetString(def.NameIndex) != ".ctor") return -1;
            if ((uint)def.DeclaringType >= (uint)md.TypeDefinitions.Length
                || !md.TypeDefinitions[def.DeclaringType].IsValueType)
                return -1;
            candidateDecls.Add(def.DeclaringType);
        }
        if (candidateDecls.Distinct().Count() != candidateDecls.Count) return -1;

        // Registers holding the address of a stack slot (any slot: an address
        // stored to memory or passed to an unidentified call is an escape).
        var regAddr = new Dictionary<Register, long>();
        var regType = new Dictionary<Register, int>();
        foreach (var reg in ForwardGprs)
        {
            if (regs.Get(reg) is StackAddrPlaceholder placeholder)
                regAddr[reg] = placeholder.Key;
            else if (regs.Get(reg)?.Type is { IsValueType: false } regSig
                     && emitter.Mem.TypeDefOf(regSig) is var regTd and >= 0)
                regType[reg] = regTd;
        }
        var proven = ScanForwardReceiverType(instructions, ForwardIndex, ForwardBlockEnd,
            slotKey, candidateDecls, regAddr, regs.RspDelta,
            (target, positions) =>
            {
                var laterCandidates = sym.Map.CandidatesAt(ResolveThunkChain(target));
                if (laterCandidates.Count == 0) return -1;
                int? type = null;
                var anyArgument = false;
                foreach (var pos in positions)
                foreach (var later in laterCandidates)
                {
                    var typeDef = TypeDefAtNativePosition(later, pos);
                    if (typeDef == -2) continue;   // not an argument of this candidate
                    anyArgument = true;
                    if (typeDef < 0 || (type is { } t && t != typeDef)) return -1;
                    type = typeDef;
                }
                // -2: the slot sits in the outgoing area but this call passes
                // no argument there, so the constructed value survives it.
                return anyArgument ? type ?? -1 : -2;
            },
            ForwardGraph is { } graph
                ? blockEnd => graph.Blocks
                    .Where(b => b.End == blockEnd)
                    .SelectMany(b => b.Successors)
                    .Select(b => (b.Start, b.End))
                    .ToList()
                : null,
            (baseTypeDef, disp, size, valueOffset) =>
            {
                // A whole/half copy stored into a struct field: the field's
                // type is the constructed type when the store covers the
                // field from its start at the matching value offset.
                foreach (var field in emitter.Mem.FieldsOf(baseTypeDef))
                {
                    if (field.IsStatic || field.Offset != disp - valueOffset) continue;
                    var fieldType = emitter.Mem.FieldType(field, null);
                    if (!fieldType.IsValueType) continue;
                    var fieldTd = emitter.Mem.TypeDefOf(fieldType);
                    if (fieldTd >= 0 && candidateDecls.Contains(fieldTd)
                        && disp + size <= field.Offset + emitter.Mem.ValueSize(fieldType))
                        return fieldTd;
                }
                return -1;
            },
            initialRegType: regType);
        if (proven >= 0) ShapeCounters.Hit("icf-forward-receiver-proof");
        return proven;
    }

    /// <summary>
    /// The scan itself, over synthetic or real instructions:
    /// <paramref name="proveCallType"/> returns the one struct type a later
    /// call's folded candidates agree the slot address carries at the given
    /// native argument positions, or -1 when they do not agree.
    /// </summary>
    internal static int ScanForwardReceiverType(
        IReadOnlyList<Instruction> instructions, int index, int blockEnd, long slotKey,
        IReadOnlyCollection<int> candidateDecls,
        IReadOnlyDictionary<Register, long> initialRegAddr, long rspDelta,
        Func<ulong, IReadOnlyList<int>, int> proveCallType,
        Func<int, IReadOnlyList<(int Start, int End)>>? successorsOf = null,
        Func<int, long, int, long, int>? proveFieldStore = null,
        IReadOnlyDictionary<Register, int>? initialRegType = null)
    {
        var declineCounted = false;
        int Decline(string reason)
        {
            if (!declineCounted)
            {
                declineCounted = true;
                ShapeCounters.Hit($"icf-forward-decline:{reason}");
            }
            return -1;
        }

        // A typed use on any one path from the constructor call proves the
        // constructed type, provided that path never stores into the slot or
        // lets its address escape: the value arriving at the use along that
        // path is the constructed value, whatever other paths do. Paths are
        // simple (no block revisited) and share one instruction budget.
        var budget = 2048;
        return ScanPath(index + 1, blockEnd,
            new HashSet<long> { slotKey },
            new Dictionary<Register, long>(initialRegAddr),
            [], [], [], [],
            initialRegType is null ? [] : new Dictionary<Register, int>(initialRegType),
            rspDelta, new HashSet<int> { blockEnd });

        int ExploreSuccessors(int end, HashSet<long> aliasKeys,
            Dictionary<Register, long> regAddr, Dictionary<Register, long> xmmWhole,
            Dictionary<Register, (long Key, long Offset)> regHalf,
            Dictionary<long, int> copyHalves, Dictionary<int, long> pendingStackArgs,
            Dictionary<Register, int> regType, long delta, HashSet<int> visited)
        {
            if (successorsOf is null || visited.Count >= 24) return Decline("branch");
            foreach (var (start, succEnd) in successorsOf(end))
            {
                if (visited.Contains(succEnd) || start >= succEnd) continue;
                var proven = ScanPath(start, succEnd,
                    new HashSet<long>(aliasKeys),
                    new Dictionary<Register, long>(regAddr),
                    new Dictionary<Register, long>(xmmWhole),
                    new Dictionary<Register, (long Key, long Offset)>(regHalf),
                    new Dictionary<long, int>(copyHalves),
                    new Dictionary<int, long>(pendingStackArgs),
                    new Dictionary<Register, int>(regType),
                    delta, new HashSet<int>(visited) { succEnd });
                if (proven >= 0) return proven;
            }
            return Decline("branch-no-proof");
        }

        int ScanPath(int start, int end, HashSet<long> aliasKeys,
            Dictionary<Register, long> regAddr, Dictionary<Register, long> xmmWhole,
            Dictionary<Register, (long Key, long Offset)> regHalf,
            Dictionary<long, int> copyHalves, Dictionary<int, long> pendingStackArgs,
            Dictionary<Register, int> regType, long rspDelta, HashSet<int> visited)
        {

        long? MemoryKey(in Instruction ins)
        {
            if (ins.MemoryIndex != Register.None || ins.IsIPRelativeMemoryOperand) return null;
            var disp = unchecked((long)ins.MemoryDisplacement64);
            if (ins.MemoryBase is Register.RSP or Register.ESP) return disp - rspDelta;
            if (ins.MemoryBase != Register.None
                && regAddr.TryGetValue(ins.MemoryBase.GetFullRegister(), out var baseKey))
                return baseKey + disp;
            return null;
        }

        bool OverlapsAlias(long key, int size) =>
            aliasKeys.Any(k => key < k + 16 && k < key + Math.Max(1, size));

        void NoteHalfCopy(long copyKey, long offset)
        {
            var mask = copyHalves.GetValueOrDefault(copyKey) | (offset == 0 ? 1 : 2);
            copyHalves[copyKey] = mask;
            if (mask == 3) aliasKeys.Add(copyKey);
        }

        var limit = Math.Min(end, instructions.Count);
        for (var i = start; i < limit; i++)
        {
            if (--budget < 0) return Decline("budget");
            var ins = instructions[i];
            if (ins.FlowControl is FlowControl.Call or FlowControl.IndirectCall)
            {
                var positions = new List<int>();
                for (var pos = 0; pos < ForwardArgRegs.Length; pos++)
                    if (regAddr.TryGetValue(ForwardArgRegs[pos], out var argKey) && aliasKeys.Contains(argKey))
                        positions.Add(pos);
                // Stack arguments: the address stored into the outgoing area,
                // or the constructed value built directly in an outgoing slot.
                foreach (var (pos, argKey) in pendingStackArgs)
                    if (aliasKeys.Contains(argKey) && !positions.Contains(pos))
                        positions.Add(pos);
                for (var pos = 4; pos < 12; pos++)
                    if (aliasKeys.Contains(0x20 + 8L * (pos - 4) - rspDelta) && !positions.Contains(pos))
                        positions.Add(pos);
                if (positions.Count == 0)
                {
                    // A slot inside the shadow space is clobbered by the call
                    // even when it is not one of its arguments.
                    if (aliasKeys.Any(k => k >= -rspDelta && k < 0x20 - rspDelta))
                        return Decline("shadow-clobber");
                    pendingStackArgs.Clear();
                    // The callee never receives the slot address, so it cannot
                    // touch the constructed value; volatile registers die.
                    foreach (var reg in ForwardVolatile)
                    {
                        regAddr.Remove(reg.GetFullRegister());
                        regHalf.Remove(reg.GetFullRegister());
                        regType.Remove(reg.GetFullRegister());
                        xmmWhole.Remove(reg);
                    }
                    continue;
                }
                if (ins.FlowControl != FlowControl.Call
                    || ins.Op0Kind is not (OpKind.NearBranch64 or OpKind.NearBranch32))
                    return Decline("indirect-call");
                var provenType = proveCallType(ins.NearBranchTarget, positions);
                if (provenType == -2)
                {
                    // The slot is in the outgoing area but not an argument
                    // of this call; it survives, volatile registers die.
                    pendingStackArgs.Clear();
                    foreach (var reg in ForwardVolatile)
                    {
                        regAddr.Remove(reg.GetFullRegister());
                        regHalf.Remove(reg.GetFullRegister());
                        regType.Remove(reg.GetFullRegister());
                        xmmWhole.Remove(reg);
                    }
                    continue;
                }
                if (provenType < 0) return Decline("later-call-untyped");
                if (!candidateDecls.Contains(provenType)) return Decline("type-not-candidate");
                return provenType;
            }
            if (ins.FlowControl is FlowControl.ConditionalBranch or FlowControl.UnconditionalBranch)
                return ExploreSuccessors(end, aliasKeys, regAddr, xmmWhole, regHalf, copyHalves, pendingStackArgs, regType, rspDelta, visited);
            if (ins.FlowControl != FlowControl.Next) return Decline("branch");

            switch (ins.Mnemonic)
            {
                case Mnemonic.Push:
                {
                    if (ins.Op0Kind == OpKind.Register
                        && regAddr.TryGetValue(ins.Op0Register.GetFullRegister(), out var pushedKey)
                        && aliasKeys.Contains(pushedKey))
                        return Decline("escape-push");   // address escapes onto the stack
                    rspDelta += 8;
                    if (OverlapsAlias(-rspDelta, 8)) return Decline("store-push");
                    continue;
                }
                case Mnemonic.Pop:
                {
                    if (ins.Op0Kind == OpKind.Register)
                    {
                        if (ins.Op0Register is Register.RSP or Register.ESP) return Decline("frame-pop-rsp");
                        var dest = ins.Op0Register.GetFullRegister();
                        regAddr.Remove(dest);
                        regHalf.Remove(dest);
                        regType.Remove(dest);
                    }
                    rspDelta -= 8;
                    continue;
                }
                case Mnemonic.Sub or Mnemonic.Add
                    when ins.Op0Kind == OpKind.Register && ins.Op0Register is Register.RSP or Register.ESP:
                {
                    if (ins.Op1Kind == OpKind.Register) return Decline("frame-dynamic");
                    var imm = unchecked((long)ins.GetImmediate(1));
                    rspDelta += ins.Mnemonic == Mnemonic.Sub ? imm : -imm;
                    continue;
                }
                case Mnemonic.And or Mnemonic.Mov or Mnemonic.Lea
                    when ins.Op0Kind == OpKind.Register && ins.Op0Register is Register.RSP or Register.ESP:
                    return Decline("frame-change");   // frame shape changes under the scan
                case Mnemonic.Lea when ins.Op0Kind == OpKind.Register:
                {
                    var dest = ins.Op0Register.GetFullRegister();
                    if (MemoryKey(ins) is { } key) regAddr[dest] = key;
                    else regAddr.Remove(dest);
                    regHalf.Remove(dest);
                    regType.Remove(dest);
                    continue;
                }
                case Mnemonic.Movups or Mnemonic.Movaps or Mnemonic.Movdqa or Mnemonic.Movdqu
                    or Mnemonic.Movsd or Mnemonic.Movq or Mnemonic.Movss:
                {
                    var size = ins.MemorySize.GetSize();
                    if (ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Memory)
                    {
                        // Load of (part of) the constructed value.
                        var dest = ins.Op0Register;
                        var key = MemoryKey(ins);
                        if (size >= 16 && key is { } wholeKey && aliasKeys.Contains(wholeKey))
                            xmmWhole[dest] = slotKey;
                        else if (size == 8 && key is { } halfKey
                                 && aliasKeys.Any(k => halfKey == k || halfKey == k + 8))
                            regHalf[dest] = (slotKey, halfKey - aliasKeys.First(k => halfKey == k || halfKey == k + 8));
                        else
                        {
                            xmmWhole.Remove(dest);
                            regHalf.Remove(dest);
                        }
                        continue;
                    }
                    if (ins.Op0Kind == OpKind.Memory && ins.Op1Kind == OpKind.Register)
                    {
                        var key = MemoryKey(ins);
                        if (key is { } storeKey && OverlapsAlias(storeKey, size)) return Decline("store-slot");
                        if (key is { } copyKey && size >= 16 && xmmWhole.ContainsKey(ins.Op1Register))
                            aliasKeys.Add(copyKey);
                        else if (key is { } halfStoreKey && size == 8
                                 && regHalf.TryGetValue(ins.Op1Register, out var half))
                            NoteHalfCopy(halfStoreKey - half.Offset, half.Offset);
                        else if (proveFieldStore is not null && key is null
                                 && ins.MemoryIndex == Register.None
                                 && ins.MemoryBase != Register.None
                                 && regType.TryGetValue(ins.MemoryBase.GetFullRegister(), out var baseTd))
                        {
                            var valueOffset = size >= 16 && xmmWhole.ContainsKey(ins.Op1Register) ? 0
                                : size == 8 && regHalf.TryGetValue(ins.Op1Register, out var fieldHalf)
                                    ? fieldHalf.Offset : -1;
                            if (valueOffset >= 0
                                && proveFieldStore(baseTd, unchecked((long)ins.MemoryDisplacement64), size, valueOffset)
                                    is var fieldTd and >= 0)
                                return fieldTd;
                        }
                        continue;
                    }
                    if (ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register)
                    {
                        if (xmmWhole.TryGetValue(ins.Op1Register, out var whole))
                            xmmWhole[ins.Op0Register] = whole;
                        else xmmWhole.Remove(ins.Op0Register);
                        if (regHalf.TryGetValue(ins.Op1Register, out var half))
                            regHalf[ins.Op0Register] = half;
                        else regHalf.Remove(ins.Op0Register);
                        continue;
                    }
                    return Decline("sse-shape");
                }
                case Mnemonic.Mov:
                {
                    if (ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register)
                    {
                        var dest = ins.Op0Register.GetFullRegister();
                        var src = ins.Op1Register.GetFullRegister();
                        if (regAddr.TryGetValue(src, out var addr)) regAddr[dest] = addr;
                        else regAddr.Remove(dest);
                        if (regHalf.TryGetValue(src, out var half)) regHalf[dest] = half;
                        else regHalf.Remove(dest);
                        if (regType.TryGetValue(src, out var srcType)) regType[dest] = srcType;
                        else regType.Remove(dest);
                        continue;
                    }
                    if (ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Memory)
                    {
                        var dest = ins.Op0Register.GetFullRegister();
                        var key = MemoryKey(ins);
                        var size = ins.MemorySize.GetSize();
                        if (size == 8 && key is { } halfKey
                            && aliasKeys.Any(k => halfKey == k || halfKey == k + 8))
                            regHalf[dest] = (slotKey, halfKey - aliasKeys.First(k => halfKey == k || halfKey == k + 8));
                        else regHalf.Remove(dest);
                        regAddr.Remove(dest);
                        regType.Remove(dest);
                        continue;
                    }
                    if (ins.Op0Kind == OpKind.Memory)
                    {
                        var key = MemoryKey(ins);
                        var size = ins.MemorySize.GetSize();
                        if (key is { } storeKey && OverlapsAlias(storeKey, size)) return Decline("store-slot");
                        if (key is { } argSlot && argSlot >= 0x20 - rspDelta && argSlot < 0x60 - rspDelta
                            && (argSlot + rspDelta - 0x20) % 8 == 0
                            && !(ins.Op1Kind == OpKind.Register
                                 && regAddr.TryGetValue(ins.Op1Register.GetFullRegister(), out var storedAddr)
                                 && aliasKeys.Contains(storedAddr)))
                            pendingStackArgs.Remove(4 + (int)((argSlot + rspDelta - 0x20) / 8));
                        if (ins.Op1Kind == OpKind.Register)
                        {
                            var src = ins.Op1Register.GetFullRegister();
                            if (regAddr.TryGetValue(src, out var addrKey) && aliasKeys.Contains(addrKey))
                            {
                                // Stored into the outgoing argument area: a
                                // stack argument of the next call, not an escape.
                                if (key is { } outgoingSlot && size == 8
                                    && outgoingSlot >= 0x20 - rspDelta && outgoingSlot < 0x60 - rspDelta
                                    && (outgoingSlot + rspDelta - 0x20) % 8 == 0)
                                    pendingStackArgs[4 + (int)((outgoingSlot + rspDelta - 0x20) / 8)] = addrKey;
                                else
                                    return Decline("escape-store");
                            }
                            if (key is { } copyKey && size == 8
                                && regHalf.TryGetValue(src, out var half))
                                NoteHalfCopy(copyKey - half.Offset, half.Offset);
                            else if (proveFieldStore is not null && key is null && size == 8
                                     && regHalf.TryGetValue(src, out var fieldHalf)
                                     && ins.MemoryIndex == Register.None
                                     && ins.MemoryBase != Register.None
                                     && regType.TryGetValue(ins.MemoryBase.GetFullRegister(), out var baseTd)
                                     && proveFieldStore(baseTd, unchecked((long)ins.MemoryDisplacement64), size, fieldHalf.Offset)
                                         is var fieldTd and >= 0)
                                return fieldTd;
                        }
                        continue;
                    }
                    if (ins.Op0Kind == OpKind.Register)
                    {
                        var dest = ins.Op0Register.GetFullRegister();
                        regAddr.Remove(dest);
                        regHalf.Remove(dest);
                        regType.Remove(dest);
                        continue;
                    }
                    return Decline("mov-shape");
                }
                case Mnemonic.Movsb or Mnemonic.Movsw
                    or Mnemonic.Movsq or Mnemonic.Stosb or Mnemonic.Stosw
                    or Mnemonic.Stosd or Mnemonic.Stosq:
                    return Decline("bulk-write");   // bulk memory write of unknown extent
                default:
                {
                    // Any other memory write into the slot overwrites the
                    // constructed value; storing its address escapes it.
                    if (ins.Op0Kind == OpKind.Memory)
                    {
                        if (MemoryKey(ins) is { } storeKey
                            && OverlapsAlias(storeKey, ins.MemorySize.GetSize()))
                            return Decline("store-slot");
                        if (ins.Op1Kind == OpKind.Register
                            && regAddr.TryGetValue(ins.Op1Register.GetFullRegister(), out var addrKey)
                            && aliasKeys.Contains(addrKey))
                            return Decline("escape-store");
                    }
                    // A register write kills address/content tracking for it,
                    // except compare/test forms that only read.
                    if (ins.Op0Kind == OpKind.Register
                        && ins.Mnemonic is not (Mnemonic.Cmp or Mnemonic.Test or Mnemonic.Bt
                            or Mnemonic.Bts or Mnemonic.Btr or Mnemonic.Btc))
                    {
                        var dest = ins.Op0Register.GetFullRegister();
                        regAddr.Remove(dest);
                        regHalf.Remove(dest);
                        regType.Remove(dest);
                        xmmWhole.Remove(ins.Op0Register);
                    }
                    continue;
                }
            }
        }
        return ExploreSuccessors(end, aliasKeys, regAddr, xmmWhole, regHalf, copyHalves, pendingStackArgs, regType, rspDelta, visited);
        }
    }

    private int EffectiveIndex(NativeSymbol candidate)
    {
        var md = sym.Metadata;
        if ((uint)candidate.MethodIndex < (uint)md.Methods.Length) return candidate.MethodIndex;
        if ((uint)candidate.MethodSpecIndex < (uint)sym.Registration.MethodSpecs.Count)
        {
            var definition = sym.Registration.MethodSpecs[candidate.MethodSpecIndex].MethodDefinitionIndex;
            if ((uint)definition < (uint)md.Methods.Length) return definition;
        }
        return -1;
    }

    /// <summary>
    /// The value type whose address native argument position
    /// <paramref name="position"/> carries for this candidate: the declaring
    /// struct for an instance receiver, or a by-reference / pointer-passed
    /// struct parameter. -1 when the position carries anything else (a
    /// return buffer, a hidden method-info, a scalar, or a struct passed by
    /// value in the register), so an address there proves nothing. -2 when
    /// the position is not an argument of the candidate at all.
    /// </summary>
    private int TypeDefAtNativePosition(NativeSymbol candidate, int position)
    {
        var effective = EffectiveIndex(candidate);
        if (effective < 0) return -1;
        var shape = MethodShape.Create(sym.Metadata, sym.Registration, emitter.Stubs,
            emitter.Mem, emitter.Module, effective, candidate.MethodSpecIndex);
        if (!shape.IsStatic && position == shape.ThisPosition)
            return shape.DeclaringIsValueType
                ? sym.Metadata.Methods[effective].DeclaringType
                : -1;
        var parameterIndex = position - shape.FirstParameterPosition;
        if (parameterIndex < 0) return -1;   // return buffer: overwritten by the callee
        if (parameterIndex >= shape.Parameters.Count) return -2;
        var parameter = shape.Parameters[parameterIndex];
        var byRef = parameter is ByReferenceTypeSignature;
        var baseType = parameter is ByReferenceTypeSignature reference
            ? reference.BaseType
            : parameter;
        if (!baseType.IsValueType) return -1;
        if (!byRef && emitter.Mem.ValueSize(baseType) <= 8) return -1;
        return emitter.Mem.TypeDefOf(baseType);
    }
}
