using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Iced.Intel;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Disassembly;
using Il2CppStudio.Core.Metadata;
using ElementType = AsmResolver.PE.DotNet.Metadata.Tables.ElementType;

namespace Il2CppStudio.Core.Lifting;

/// <summary>
/// Classifies each native <c>call</c>: metadata method (direct or generic instance), runtime plumbing to elide
/// (class/metadata initialization helpers taking an Il2CppClass*/MethodInfo* marker), vtable dispatch, or an
/// unresolved native function (emitted as <c>NativeIntrinsics.CallNative</c> and reported with its RVA).
/// </summary>
public sealed partial class CallDispatcher(NativeSymbolizer sym, CallEmitter emitter, RegisterTracker regs, IDiagnosticSink sink, Func<ulong, DiagnosticLocation> loc,
    Runtime.RuntimeHelperEmitter? helpers = null, Runtime.RuntimeHelperMap? helperMap = null)
{
    public int Unresolved { get; private set; }
    public int Elided { get; private set; }

    /// <summary>One unresolved call site: where it is, its diagnostic code, and the traceable target identity.</summary>
    public sealed record UnresolvedSite(ulong Ip, string Code, string Message,
        string? ReasonCode = null, string? MissingProof = null, ulong TargetVa = 0);

    /// <summary>Every unresolved call site in emission order, for the provenance ledger's evidence packages.</summary>
    public List<UnresolvedSite> UnresolvedSites { get; } = [];

    /// <summary>
    /// Call sites deleted as runtime boilerplate (proven resolver/helper calls whose meaning the
    /// reconstructed code already implies), for the provenance ledger. Recovered managed calls
    /// that merely increment <see cref="Elided"/> are not listed: they are reconstruction.
    /// </summary>
    public List<ulong> BoilerplateCallSites { get; } = [];

    /// <summary>True while lifting an instance constructor (calls on `this` then prefer base constructors under ICF).</summary>
    public bool InConstructor { get; init; }

    internal bool IsIteratorMoveNext { get; init; }

    /// <summary>
    /// Maps the address of an indirect native call to the metadata method holding the <c>[DllImport]</c> declaration
    /// whose marshalling stub was inlined there, or -1.
    /// </summary>
    public Func<ulong, int>? InlinedImport { get; init; }

    /// <summary>
    /// True for a callee whose only product is a pointer the caller no longer reads: the marshalling resolver of a
    /// P/Invoke stub that was inlined into this body, whose native call is now the recovered declaration's call.
    /// </summary>
    public Func<ulong, ulong, bool>? ElidedCall { get; init; }

    /// <summary>Metadata index of the calling method currently being lifted, or -1.</summary>
    public int CurrentMethodIndex { get; init; } = -1;

    /// <summary>Signature resolver for il2cpp_resolve_icall strings, when the helper map is available.</summary>
    internal InternalCallSignatures? InternalCalls { get; init; }

    /// <summary>Emits the call. Returns true when the call never returns (throw), terminating the block.</summary>
    public bool Handle(EmitContext ctx, in Instruction ins, Func<Register, long, Expr?> memoryBase, bool resultNullTested = false,
        bool? returnValueUsed = null, ValueKind? expectedReturnKind = null, ValueKind? tailFloatKind = null,
        bool stelemProven = false)
    {
        if (ins.Op0Kind is OpKind.NearBranch64 or OpKind.NearBranch32 or OpKind.NearBranch16)
        {
            var target = ResolveThunkChain(ins.NearBranchTarget);
            if (ElidedCall?.Invoke(target, ins.IP) == true) { Elided++; BoilerplateCallSites.Add(ins.IP); return false; }
            if (sym.Map.SymbolAt(target) is { } primary)
            {
                var candidates = sym.Map.CandidatesAt(target);
                // Generic bodies can fold across declaring types. The address map retains only one display symbol
                // for those bodies, but the hidden MethodInfo argument identifies the exact managed instantiation.
                for (var pos = 0; pos <= 3; pos++)
                {
                    if (!ArgumentLocations.TryReadHelperArg(regs, pos, out var arg)
                        || arg is not MarkerExpr { Marker: MarkerKind.MethodInfo, Usage: { Kind: Registration.MetadataUsageKind.MethodRef } usage }
                        || (uint)usage.Index >= (uint)sym.Registration.MethodSpecs.Count)
                        continue;
                    var methodIndex = sym.Registration.MethodSpecs[usage.Index].MethodDefinitionIndex;
                    if ((uint)methodIndex >= (uint)sym.Metadata.Methods.Length)
                        continue;
                    var exactBody = sym.Map.GetMethodSpecVa(usage.Index) == target;
                    var existingCandidate = candidates.Count > 1 && candidates.Any(c => c.MethodIndex == methodIndex);
                    // A fingerprint-proven spec body is exact proof even when the address map's primary symbol
                    // at the target is a non-generic [inline copy] (MethodSpecIndex < 0): the hidden MethodInfo
                    // identifies the instantiation and the spec body is token-identical to the call target.
                    var genericBody = !exactBody && !existingCandidate
                        && MatchesGenericBody(methodIndex, usage.Index, target);
                    if (!exactBody && !existingCandidate && !genericBody) continue;
                    var shape = MethodShape.Create(sym.Metadata, sym.Registration, emitter.Stubs, emitter.Mem, emitter.Module, methodIndex, usage.Index);
                    if (pos == shape.FirstParameterPosition + shape.Parameters.Count
                        && (existingCandidate || HasCompatibleReceiver(shape)
                            || (exactBody || genericBody) && ArgumentLocations.ReadHelperArg(regs, shape.ThisPosition) is StackAddrPlaceholder)
                        && emitter.Emit(ctx, methodIndex, usage.Index, null)) return false;
                }
                var recv = ArgumentLocations.Abi == NativeAbi.Win32 ? emitter.Win32ThisCandidate() : regs.Get(ArgumentLocations.IntArg(0));
                var icfCtx = new IcfCallContext(
                    CallerTypeDef: emitter.CurrentTypeDef,
                    CallerMethodIndex: CurrentMethodIndex,
                    ReturnValueUsed: returnValueUsed,
                    ExpectedReturnKind: expectedReturnKind,
                    CrossCallerProfile: helperMap?.IcfProfile,
                    NativeArguments: NativeArgumentEvidence(),
                    ReceiverIsFreshAllocation: recv is NewObjExpr
                        || recv is LocalExpr freshLocal
                            && regs.FreshAllocationType(freshLocal.Local) is { } freshType
                            && freshLocal.Type is not null
                            && SignatureComparer.Default.Equals(freshType, freshLocal.Type));
                var receiverTypeDef = emitter.ReceiverTypeDef();
                if (receiverTypeDef < 0 && candidates.Count > 1 && recv is StackAddrPlaceholder slot)
                    receiverTypeDef = ForwardReceiverTypeDef(slot.Key, candidates);
                var s = IcfResolver.Choose(candidates, receiverTypeDef, sym.Metadata, sym.Registration, sym.Names, ctx.InfoLog,
                    receiverIsNewObject: recv is NewObjExpr { IsMaterialized: false }
                                         || InConstructor && recv is ArgExpr { Parameter.Index: -1 },
                    receiverType: emitter.ReceiverType(), stubs: emitter.Stubs, module: emitter.Module,
                    context: icfCtx);
                ctx.RecordAliasNote(s);
                if (s is null)
                    return HandleUnknown(ctx, target, ins.IP, resultNullTested, tailFloatKind, ins.FlowControl == FlowControl.Call, stelemProven);
                if (ArgumentLocations.Abi == NativeAbi.Win64 && candidates.Count > 1
                    && regs.Get(Register.RCX) is StackAddrPlaceholder buffer && regs.Get(Register.RDX) is ConstExpr { Value: 0 }
                    && MethodShape.Create(sym.Metadata, sym.Registration, emitter.Stubs, emitter.Mem, emitter.Module,
                        s.MethodIndex, s.MethodSpecIndex) is { IsStatic: false, DeclaringIsValueType: false, HasReturnBuffer: true } folded)
                {
                    if (helperMap is not null && FoldedStructGetter.Resolve(sym, helperMap, emitter, target) is { Type: { } fieldType } field
                        && SignatureComparer.Default.Equals(fieldType, folded.ReturnType))
                    {
                        field.Emit(ctx);
                        regs.ClobberVolatiles(CallEmitter.Volatile);
                        emitter.StoreBufferedResult(ctx, fieldType, buffer);
                        return false;
                    }
                    // This address aliases several members and the proposed instance argument is zero.
                    // Keep the call opaque when the static field proof fails.
                    return HandleUnknown(ctx, target, ins.IP, resultNullTested, tailFloatKind, ins.FlowControl == FlowControl.Call, stelemProven);
                }
                if (emitter.Emit(ctx, s.MethodIndex, s.MethodSpecIndex, null)) return false;
                Diagnostics.ShapeCounters.Hit(
                    $"icf-emit-decline:cands{(candidates.Count <= 1 ? "1" : candidates.Count <= 5 ? "2-5" : "6+")}");
            }
            return HandleUnknown(ctx, target, ins.IP, resultNullTested, tailFloatKind, ins.FlowControl == FlowControl.Call, stelemProven);
        }

        if (ins.FlowControl == FlowControl.IndirectCall
            && TryEmitDelegateInvocation(ctx, ins, memoryBase, resultUsed: returnValueUsed == true)) return false;

        if (ins.Op0Kind == OpKind.Register && TryEmitCachedInternalCall(ctx, regs.Get(ins.Op0Register)))
            return false;

        // The address may be the marshalling stub of a P/Invoke declaration that the compiler
        // inlined here. The reader proves the sequence (frame-built PInvokeArguments, the
        // resolver call, the cached store and the native call) and the recovered declaration
        // is then the call the source had. Checked before the unresolved reports below: a
        // recovered call is not residue and must not be counted or diagnosed as one.
        if (InlinedImport?.Invoke(ins.IP) is >= 0 and var importMethod && emitter.Emit(ctx, importMethod, -1, null))
            return false;

        if (ins.Op0Kind == OpKind.Memory && !ins.IsIPRelativeMemoryOperand && ins.MemoryIndex == Register.None)
        {
            var baseExpr = memoryBase(ins.MemoryBase, ArgumentLocations.PointerSize == 4 && ins.MemoryDisplacement64 > int.MaxValue
                ? unchecked((int)ins.MemoryDisplacement32)
                : (long)ins.MemoryDisplacement64);
            if (baseExpr is MarkerExpr { Marker: MarkerKind.Klass } klass && klass.Base is { } obj)
            {
                var disp = ArgumentLocations.PointerSize == 4 && ins.MemoryDisplacement64 > int.MaxValue
                    ? unchecked((int)ins.MemoryDisplacement32)
                    : (long)ins.MemoryDisplacement64;
                var vtOff = emitter.Mem.VTableOffset;
                var vtSize = emitter.Mem.VTableEntrySize;
                if (disp >= vtOff && (disp - vtOff) % vtSize == 0)
                {
                    var slot = (int)((disp - vtOff) / vtSize);
                    var td = klass.Index;
                    var resolved = VTableResolver.Resolve(sym.Metadata, td, slot, sym.Registration, sym.Names);
                    if (resolved is { } t && emitter.Emit(ctx, t.MethodIndex, t.SpecIndex, obj)) return false;
                    Diagnostics.ShapeCounters.Hit(
                        $"dispatch-decline:memory-klass-slot:resolved{(resolved is null ? "no" : "yes")}"
                        + $":slot{(slot <= 64 ? slot.ToString() : "large")}:receiver={obj.GetType().Name}/{obj.Kind}");
                    Report(DiagnosticCodes.UnresolvedVTableCall, $"vtable slot {slot} of {sym.Names.TypeDefName(td, true)} could not be resolved.", ins.IP);
                }
                else
                {
                    Diagnostics.ShapeCounters.Hit(
                        $"dispatch-decline:memory-klass-disp:disp{(disp is >= 0 and <= 0x400 ? disp.ToString("X") : "other")}"
                        + $":receiver={obj.GetType().Name}/{obj.Kind}");
                    Report(DiagnosticCodes.UnresolvedVTableCall, $"Indirect call through [{ins.MemoryBase}+0x{ins.MemoryDisplacement64:X}] (interface/delegate dispatch).", ins.IP);
                }
            }
            else if (baseExpr is MarkerExpr { Marker: MarkerKind.VTableEntry, Base: { } ifaceObj, Usage: { Kind: Registration.MetadataUsageKind.MethodDef } u } ifaceEntry && (long)ins.MemoryDisplacement64 == 0)
            {
                var td = ifaceEntry.Index;
                var slot = u.Index;
                var resolved = VTableResolver.Resolve(sym.Metadata, td, (int)slot, sym.Registration, sym.Names);
                if (resolved is { } it
                    && emitter.Emit(ctx, it.MethodIndex, it.SpecIndex, ifaceObj)) return false;
                Diagnostics.ShapeCounters.Hit(
                    $"dispatch-decline:memory-iface-entry:resolved{(resolved is null ? "no" : "yes")}"
                    + $":slot{(slot <= 64 ? slot.ToString() : "large")}:receiver={ifaceObj.GetType().Name}/{ifaceObj.Kind}");
                Report(DiagnosticCodes.UnresolvedVTableCall, $"interface slot {slot} of {sym.Names.TypeDefName(td, true)} could not be resolved.", ins.IP);
            }
            else
            {
                Diagnostics.ShapeCounters.Hit(
                    $"dispatch-decline:memory-base:base={baseExpr?.GetType().Name ?? "null"}/{baseExpr?.Kind}"
                    + $":marker={(baseExpr is MarkerExpr bm ? bm.Marker.ToString() : "-")}"
                    + $":disp{((long)ins.MemoryDisplacement64 is >= 0 and <= 0x400 ? ((long)ins.MemoryDisplacement64).ToString("X") : "other")}");
                Report(DiagnosticCodes.UnresolvedVTableCall, $"Indirect call through [{ins.MemoryBase}+0x{ins.MemoryDisplacement64:X}] (interface/delegate dispatch).", ins.IP);
            }
        }
        else if (ins.Op0Kind == OpKind.Register && regs.ProvenanceMarker(regs.Get(ins.Op0Register)) is MarkerExpr { Marker: MarkerKind.VTableEntry, Base: { } regObj } vt)
        {
            if (vt.Usage is { Kind: Registration.MetadataUsageKind.MethodDef } iu)
            {
                var td = vt.Index;
                var slot = iu.Index;
                var resolved = VTableResolver.Resolve(sym.Metadata, td, (int)slot, sym.Registration, sym.Names);
                if (resolved is { } rt
                    && emitter.Emit(ctx, rt.MethodIndex, rt.SpecIndex, regObj)) return false;
                Diagnostics.ShapeCounters.Hit(
                    $"dispatch-decline:register-iface-entry:resolved{(resolved is null ? "no" : "yes")}"
                    + $":slot{(slot <= 64 ? slot.ToString() : "large")}:receiver={regObj.GetType().Name}/{regObj.Kind}");
                Report(DiagnosticCodes.UnresolvedVTableCall, $"interface slot {slot} of {sym.Names.TypeDefName(td, true)} could not be resolved.", ins.IP);
            }
            else
            {
                var td = vt.Usage is { Kind: Registration.MetadataUsageKind.TypeInfo } tu ? tu.Index : emitter.Mem.TypeDefOf(regObj.Type);
                var resolved = td >= 0 ? VTableResolver.Resolve(sym.Metadata, td, vt.Index, sym.Registration, sym.Names) : null;
                if (resolved is { } t && emitter.Emit(ctx, t.MethodIndex, t.SpecIndex, regObj))
                    return false;
                Diagnostics.ShapeCounters.Hit(
                    $"dispatch-decline:register-vtable-entry:resolved{(resolved is null ? "no" : "yes")}"
                    + $":slot{(vt.Index <= 64 ? vt.Index.ToString() : "large")}:receiver={regObj.GetType().Name}/{regObj.Kind}");
                Report(DiagnosticCodes.UnresolvedVTableCall, $"vtable slot {vt.Index} of {(td >= 0 ? sym.Names.TypeDefName(td, true) : regObj.Type?.FullName ?? "?")} could not be resolved.", ins.IP);
            }
        }
        else if (ins.Op0Kind == OpKind.Memory && ins.IsIPRelativeMemoryOperand)
        {
            Report(DiagnosticCodes.UnresolvedCall, $"Call through import/function pointer at RVA 0x{ins.IPRelativeMemoryAddress - sym.Registration.Reader.ImageBase:X}.", ins.IP);
        }
        else
        {
            var targetExpr = regs.Get(ins.Op0Register);
            var prov = targetExpr is LocalExpr tl ? regs.GetLocalProvenance(tl.Local).Kind.ToString() : "-";
            var origin = targetExpr is LocalExpr lo ? regs.GetSpillOrigin(lo.Local)?.GetType().Name ?? "none" : "-";
            var fieldCategory = targetExpr is FieldExpr tf
                ? tf.Field.Name == "method_code" || tf.Field.Name == "invoke_impl" || tf.Field.Name == "method"
                    ? tf.Field.Name.ToString() : "other-field"
                : "none";
            var rcx = regs.Get(Register.RCX);
            var markerKind = targetExpr is MarkerExpr tm
                ? $"{tm.Marker}:base={tm.Base?.GetType().Name ?? "null"}/{tm.Base?.Kind}" : "-";
            Diagnostics.ShapeCounters.Hit($"dispatch-decline:register:expr={targetExpr.GetType().Name}/{targetExpr.Kind}:marker={markerKind}:field={fieldCategory}:rcx={rcx?.GetType().Name ?? "null"}/{rcx?.Kind}:provenance={prov}:origin={origin}");
            Diagnostics.ShapeCounters.Hit(targetExpr switch
            {
                NativeExpr native => $"dispatch-decline-native:producer={native.Producer ?? "none"}:rcx={rcx?.GetType().Name ?? "null"}",
                IndirectExpr indirect => $"dispatch-decline-indirect:base={indirect.Pointer.GetType().Name}/{indirect.Pointer.Kind}:rcx={rcx?.GetType().Name ?? "null"}",
                LocalExpr local => $"dispatch-decline-local:provenance={regs.GetLocalProvenance(local.Local).Kind}:rcx={rcx?.GetType().Name ?? "null"}",
                _ => $"dispatch-decline-other:expr={targetExpr.GetType().Name}",
            });
            if (targetExpr is MarkerExpr { Marker: MarkerKind.Klass } klassTarget)
            {
                var td = klassTarget.Index;
                var typeKind = (uint)td < (uint)sym.Metadata.TypeDefinitions.Length
                    ? sym.Metadata.TypeDefinitions[td].IsValueType ? "struct"
                        : sym.Metadata.TypeDefinitions[td].IsInterface ? "interface" : "class"
                    : "unknown";
                var baseKind = klassTarget.Base?.Type is { } baseType
                    ? emitter.Mem.TypeDefOf(baseType) == td ? "exact" : "other" : "untyped";
                Diagnostics.ShapeCounters.Hit(
                    $"dispatch-decline-klass:type={typeKind}:base={baseKind}:rcx={rcx?.GetType().Name ?? "null"}");
                // Slot-proof ceiling: the call target is a klass marker, so the
                // vtable/interface slot displacement was lost before the call.
                // Record what receiver evidence survives (stack address =
                // constrained value-type receiver candidate) and whether the
                // klass base is the receiver itself.
                Diagnostics.ShapeCounters.Hit(
                    $"dispatch-slot-evidence:type={typeKind}:base={baseKind}"
                    + $":receiver={(rcx is StackAddrPlaceholder ? "stack-address" : rcx?.GetType().Name ?? "null")}"
                    + $":klass-base={(klassTarget.Base is null ? "none" : klassTarget.Base.GetType().Name)}"
                    + $":slot=missing");
                // What else survives in the argument registers: a marker or a
                // small constant there is the slot/interface evidence a proof
                // could consume; anything else means the displacement is gone.
                string ArgShape(Register r) => regs.Get(r) switch
                {
                    null => "null",
                    MarkerExpr m => $"marker:{m.Marker}",
                    ConstExpr c => c.Value is >= 0 and <= 64 ? $"const{c.Value}" : "const-large",
                    StackAddrPlaceholder => "stack-address",
                    var e => e.GetType().Name,
                };
                Diagnostics.ShapeCounters.Hit(
                    $"dispatch-slot-args:type={typeKind}:rcx={ArgShape(Register.RCX)}"
                    + $":rdx={ArgShape(Register.RDX)}:r8={ArgShape(Register.R8)}:r9={ArgShape(Register.R9)}");
            }
            Report(DiagnosticCodes.UnresolvedVTableCall, $"Indirect call through register {ins.Op0Register}.", ins.IP);
        }

        EmitNative(ctx, $"indirect@{ins.IP - sym.Registration.Reader.ImageBase:X}", tailFloatKind);
        return false;
    }

}
