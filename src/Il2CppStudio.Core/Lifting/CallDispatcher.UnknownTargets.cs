using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Iced.Intel;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Disassembly;
using Il2CppStudio.Core.Metadata;
using ElementType = AsmResolver.PE.DotNet.Metadata.Tables.ElementType;

using Il2CppStudio.Core.Config;

namespace Il2CppStudio.Core.Lifting;

public sealed partial class CallDispatcher
{
    /// <summary>
    /// Reads the argument at a native position for the hidden-MethodInfo
    /// scan. Register positions read the register; a Win64 position at or
    /// past 4 lives in the outgoing stack area and is accepted only from a
    /// pointer-width slot written after the most recent call boundary — a
    /// stale slot could still hold a previous call's marker for a different
    /// target. Positions past 7 decline: the scan bound matches the
    /// labelled-marker path, and the caller still requires the position to
    /// equal receiver+parameters exactly with a proven body.
    /// </summary>
    internal static bool TryReadHiddenMethodInfoArg(RegisterTracker regs, int position, out Expr? arg)
    {
        arg = null;
        if (position < 0) return false;
        if (ArgumentLocations.Abi == NativeAbi.Win64 && position >= 4)
        {
            if (position >= 8 || EnvSwitches.IsOn(EnvSwitches.NoRgctxStackMarker)) return false;
            var key = regs.SlotKey(8L * position);
            if (regs.GetSlotWidth(key) != sizeof(long) || !regs.IsSlotFresh(key)) return false;
            arg = regs.GetSlot(key);
            return arg is not null;
        }
        if (ArgumentLocations.Abi != NativeAbi.Win32 && position >= 4) return false;
        return ArgumentLocations.TryReadHelperArg(regs, position, out arg);
    }

    /// <summary>
    /// Exact argument evidence for a hidden-marker call whose body proof is
    /// unavailable: every parameter argument must be recovered with the
    /// parameter's exact type, or as a constant of the parameter's exact
    /// native kind (an enum argument arrives as its underlying constant).
    /// A null constant, a marker, native residue, a by-reference or struct
    /// parameter, or a merely kind-compatible reference all decline — the
    /// marker alone does not prove which lanes the folded body stores.
    /// </summary>
    internal static bool HiddenMarkerArgumentsMatch(
        IReadOnlyList<TypeSignature> parameters, IReadOnlyList<Expr?> arguments)
    {
        if (parameters.Count != arguments.Count) return false;
        for (var i = 0; i < parameters.Count; i++)
        {
            var parameter = parameters[i];
            var argument = arguments[i];
            if (parameter is ByReferenceTypeSignature || argument is null
                or MarkerExpr or NativeExpr or StackAddrPlaceholder or AddressExpr)
                return false;
            var kind = Expr.KindOf(parameter);
            if (kind is ValueKind.Struct or ValueKind.Void) return false;
            if (argument.Type is { } argumentType
                && SignatureComparer.Default.Equals(argumentType, parameter))
                continue;
            if (argument is ConstExpr constant && constant.Value != 0 && constant.Kind == kind
                && kind is ValueKind.I4 or ValueKind.I8)
                continue;
            // An enum lane can arrive as an unfolded constant sum; only a
            // proven nonzero constant value counts, never a computed lane.
            if (argument.Kind == kind && kind is ValueKind.I4 or ValueKind.I8
                && TryConstSlot(argument, out var constantValue) && constantValue != 0)
                continue;
            if (argument is FloatExpr && argument.Kind == kind
                && kind is ValueKind.R4 or ValueKind.R8)
                continue;
            return false;
        }
        return true;
    }

    private bool HiddenMarkerArgumentsMatch(MethodShape shape, RegisterTracker tracker)
    {
        var arguments = new Expr?[shape.Parameters.Count];
        for (var i = 0; i < arguments.Length; i++)
            if (!TryReadHiddenMethodInfoArg(tracker, shape.FirstParameterPosition + i, out arguments[i]))
                return false;
        return HiddenMarkerArgumentsMatch(shape.Parameters, arguments);
    }

    /// <summary>
    /// The retained symbol at a folded target is a value-type constructor
    /// whose parameters occupy the same native kinds as the spec's, so the
    /// shared body stores the same lanes for either identity.
    /// </summary>
    private bool IsSameLayoutValueCtor(Analysis.NativeSymbol candidate, MethodShape shape)
    {
        if ((uint)candidate.MethodIndex >= (uint)sym.Metadata.Methods.Length) return false;
        if (sym.Metadata.GetString(sym.Metadata.Methods[candidate.MethodIndex].NameIndex) != ".ctor")
            return false;
        var candidateShape = MethodShape.Create(sym.Metadata, sym.Registration, emitter.Stubs,
            emitter.Mem, emitter.Module, candidate.MethodIndex, candidate.MethodSpecIndex);
        return candidateShape is { IsStatic: false, DeclaringIsValueType: true, HasReturnBuffer: false }
            && Expr.KindOf(candidateShape.ReturnType) == ValueKind.Void
            && candidateShape.Parameters.Count == shape.Parameters.Count
            && candidateShape.Parameters.Zip(shape.Parameters)
                .All(pair => Expr.KindOf(pair.First) == Expr.KindOf(pair.Second)
                    && pair.First is not ByReferenceTypeSignature
                    && pair.Second is not ByReferenceTypeSignature);
    }

    private bool MatchesGenericBody(int methodIndex, int specIndex, ulong target)
    {
        var va = sym.Map.GetMethodSpecVa(specIndex);
        if (va != 0 && va == target) return true;
        // Some closed instantiations have no function-table entry of their own. Verify that the method's
        // registered shared body is at this address before treating the hidden argument as the call target.
        if (sym.Map.TryGetGenericDonor(methodIndex, out var sharedVa, out _) && sharedVa == target) return true;
        // An [inline copy] alias can sit at the call target while the spec's own body (and donor) live
        // elsewhere: all three are ICF copies of the same 4-byte struct ctor. The hidden MethodInfo is
        // exact proof of the managed target, so accept when the spec body is fingerprint-identical to
        // the call target (same exact-match standard as InlineCopyMatcher).
        return FingerprintMatchesSpecBody(specIndex, target);
    }

    private string? _fingerprintTarget;

    private string? _fingerprintTargetPrint;

    private string? FingerprintOf(ulong va)
    {
        if (va == 0) return null;
        var reader = sym.Registration.Reader;
        if (reader.PointerSize != 8) return null;
        var (start, end) = sym.Map.GetFunctionBounds(va, 0x2000);
        if (end <= start || end - start > 0x2000) return null;
        var mem = reader.SliceMemory(start, (int)(end - start));
        if (mem.IsEmpty) return null;
        var fn = X64Disassembler.DisassembleBytes(mem, start, reader.ImageBase, 64);
        if (fn.Truncated || fn.Instructions.Count < 1) return null;
        return Runtime.FunctionFingerprint.Compute(fn.Instructions, fn.StartVa, fn.EndVa);
    }

    private bool FingerprintMatchesSpecBody(int specIndex, ulong target)
    {
        if (ArgumentLocations.Abi != NativeAbi.Win64) return false;
        if (_fingerprintTargetPrint is null || _fingerprintTarget != target.ToString("X"))
        {
            _fingerprintTarget = target.ToString("X");
            _fingerprintTargetPrint = FingerprintOf(target);
        }
        if (_fingerprintTargetPrint is null) return false;
        var bodyVa = sym.Map.GetMethodSpecVa(specIndex);
        if (bodyVa == 0) return false;
        return string.Equals(FingerprintOf(bodyVa), _fingerprintTargetPrint, StringComparison.Ordinal);
    }

    /// <summary>
    /// Proven register values by native position for folded-body disambiguation.
    /// Only values whose type or kind the lifter actually recovered count; markers,
    /// native residue and untyped placeholders are absence of evidence. Win64
    /// register positions only — stack arguments stay unclaimed.
    /// </summary>
    private IReadOnlyList<IcfNativeArgument?>? NativeArgumentEvidence()
    {
        if (ArgumentLocations.Abi is not (NativeAbi.Win64 or NativeAbi.Win32)
            || EnvSwitches.IsOn(EnvSwitches.NoIcfArgEvidence)) return null;
        var args = new IcfNativeArgument?[6];
        var isWin32 = ArgumentLocations.Abi == NativeAbi.Win32;
        var win32BaseOff = 0L;
        if (isWin32)
        {
            var s0 = regs.GetSlot(regs.SlotKey(0));
            var s1 = regs.GetSlot(regs.SlotKey(4));
            var s1IsRealArg = s1 is not null
                && s1 is not ConstExpr { Value: 0 }
                && s1 is not MarkerExpr { Marker: MarkerKind.MethodInfo };
            win32BaseOff = s1IsRealArg
                && ((s0 is StackAddrPlaceholder sp && !emitter.Slots.TryFind(sp.Key, out _, out _))
                    || (s0 is StackAddrPlaceholder or AddressExpr
                        && (s1 is StackAddrPlaceholder or AddressExpr || s1!.Kind == ValueKind.Ref)))
                ? 4L : 0L;
        }
        for (var pos = 0; pos < 6; pos++)
        {
            Expr? expr = null;
            if (isWin32)
            {
                var key = regs.SlotKey(win32BaseOff + 4L * pos);
                if (regs.RspDelta > 0 && key >= 0) break;
                expr = regs.GetSlot(key);
            }
            else if (pos < 4)
            {
                if (ArgumentLocations.TryReadHelperArg(regs, pos, out var intExpr)
                    && intExpr is not (MarkerExpr or NativeExpr or StackAddrPlaceholder))
                    expr = intExpr;
                else if (regs.TryGet(ArgumentLocations.FloatRegister(pos), out var floatExpr)
                    && floatExpr.Kind is ValueKind.R4 or ValueKind.R8
                    && floatExpr is not (MarkerExpr or NativeExpr))
                    expr = floatExpr;
                else
                    expr = intExpr;
            }
            else
            {
                expr = regs.GetSlot(regs.SlotKey(0x20 + 8L * (pos - 4)));
            }
            if (expr is null) continue;
            args[pos] = expr switch
            {
                ConstExpr c => new IcfNativeArgument(Kind: c.Kind, IsConstant: true, ConstantValue: c.Value),
                MarkerExpr or NativeExpr => null,
                StackAddrPlaceholder sp when emitter.Slots.TryFind(sp.Key, out var slotLocal, out var fieldOff) =>
                    fieldOff == 0
                        ? new IcfNativeArgument(slotLocal.VariableType, ValueKind.Struct, emitter.Mem.TypeDefOf(slotLocal.VariableType))
                        : emitter.Mem.TypeDefOf(slotLocal.VariableType) is var std and >= 0
                            && emitter.Mem.StructField(new LocalExpr(slotLocal), std, fieldOff) is { Type: { } ft }
                            ? new IcfNativeArgument(ft, Expr.KindOf(ft), emitter.Mem.TypeDefOf(ft))
                            : null,
                StackAddrPlaceholder sp when regs.GetSlot(sp.Key) is { Type: { } slotType } slotExpr =>
                    new IcfNativeArgument(slotType, slotExpr.Kind, emitter.Mem.TypeDefOf(slotType)),
                StackAddrPlaceholder => null,
                AddressExpr a => new IcfNativeArgument(a.Target.Type, a.Target.Kind,
                    emitter.Mem.TypeDefOf(a.Target.Type)),
                NewObjExpr n => new IcfNativeArgument(n.Type, ValueKind.Ref, emitter.Mem.TypeDefOf(n.Type)),
                _ when expr.Type is not null => new IcfNativeArgument(expr.Type, expr.Kind,
                    emitter.Mem.TypeDefOf(expr.Type)),
                _ => null,
            };
        }
        return args;
    }

    private bool HasCompatibleReceiver(MethodShape shape)
    {
        if (shape.IsStatic) return true;
        var receiver = ArgumentLocations.ReadHelperArg(regs, shape.ThisPosition);
        var receiverType = receiver is AddressExpr addr ? addr.Target.Type : receiver.Type;
        var receiverDef = emitter.Mem.TypeDefOf(receiverType);
        var declaringDef = sym.Metadata.Methods[shape.MethodIndex].DeclaringType;
        if (receiverDef == declaringDef || emitter.Mem.IsStrictDerivedFrom(receiverDef, declaringDef)) return true;
        if (!shape.DeclaringIsValueType || receiver is null) return false;
        var fieldType = emitter.Mem.ResolveThisFieldType(receiver);
        if (fieldType is null) return false;
        var fieldDef = emitter.Mem.TypeDefOf(fieldType);
        return fieldDef == declaringDef || emitter.Mem.IsStrictDerivedFrom(fieldDef, declaringDef);
    }

    private Dictionary<ulong, ulong>? _win32ForwardCache;

    /// <summary>
    /// A <c>jmp</c>-only thunk (adjustor thunk, ICF stub, generic-share wrapper) hides the real callee: the call target
    /// itself has no metadata method, its implementation does. Resolve the chain before deciding the call is native.
    /// </summary>
    private ulong ResolveThunkChain(ulong target)
    {
        if (sym.Map.SymbolAt(target) is not null) return target;
        var impl = Runtime.RuntimeHelperAnchors.ResolveImplementation(sym.Registration.Reader, target);
        if (impl != target && sym.Map.SymbolAt(impl) is not null) return impl;
        if (ArgumentLocations.Abi == NativeAbi.Win32)
        {
            _win32ForwardCache ??= new Dictionary<ulong, ulong>();
            if (_win32ForwardCache.TryGetValue(target, out var cached)) return cached;
            var resolved = target;
            var mem = sym.Registration.Reader.SliceMemory(target, 0x80);
            if (!mem.IsEmpty)
            {
                var decoder = Iced.Intel.Decoder.Create(32, new Disassembly.MemoryCodeReader(mem), target);
                var list = new List<Instruction>(24);
                for (var k = 0; k < 32; k++)
                {
                    decoder.Decode(out var ins);
                    if (ins.IsInvalid) break;
                    list.Add(ins);
                    if (ins.Mnemonic == Mnemonic.Ret) break;
                }
                if (Runtime.InlineCopyMatcher.IsWin32ForwardingWrapper(list, target, target + (ulong)mem.Length, out var forwarded)
                    && sym.Map.SymbolAt(forwarded) is not null)
                    resolved = forwarded;
            }
            _win32ForwardCache[target] = resolved;
            return resolved;
        }
        return target;
    }

    /// <summary>
    /// Shape proof for fusing a delegate constructor call whose body is ICF-folded across
    /// many delegate types: the pending allocation supplies the exact delegate type, so
    /// candidate ambiguity at the address does not matter when every candidate is a
    /// delegate constructor. Obligations: unmaterialized delegate allocation in arg0,
    /// a proven reference receiver (or null for a static target method) in arg1, a
    /// MethodDef marker identifying the target method in arg2, and the zero fourth
    /// argument the generated delegate-ctor call always passes. Signature agreement
    /// between the delegate Invoke and the target method is checked by the caller.
    /// </summary>
    internal static bool DelegateCtorShapeProven(Expr? pending, Expr? receiver, Expr? method,
        Expr? fourth, bool candidatesAllDelegateCtors, bool methodIsStatic) =>
        candidatesAllDelegateCtors
        && pending is NewObjExpr { IsMaterialized: false, Definition.BaseType.FullName: "System.MulticastDelegate" }
        && method is MarkerExpr { Marker: MarkerKind.MethodInfo, Usage.Kind: Registration.MetadataUsageKind.MethodDef }
        && fourth is ConstExpr { Value: 0 }
        && (methodIsStatic
            ? receiver is ConstExpr { Value: 0 }
            : receiver is (ArgExpr or LocalExpr or FieldExpr or StaticFieldExpr)
                && receiver.Kind == ValueKind.Ref);

    private bool TryEmitDelegateCtorFusion(EmitContext ctx, ulong target)
    {
        if (ArgumentLocations.Abi is not (NativeAbi.Win64 or NativeAbi.Win32)) return false;
        var candidates = sym.Map.CandidatesAt(target);
        if (candidates.Count == 0
            || !candidates.All(c => CallEmitter.IsDelegateConstructor(emitter.Stubs.GetMethodDef(c.MethodIndex))))
            return false;
        var pending = ArgumentLocations.ReadHelperArg(regs, 0);
        var receiver = ArgumentLocations.ReadHelperArg(regs, 1);
        var methodArg = ArgumentLocations.ReadHelperArg(regs, 2);
        var fourth = ArgumentLocations.ReadHelperArg(regs, 3);
        if (methodArg is not MarkerExpr { Usage: { Kind: Registration.MetadataUsageKind.MethodDef } usage }
            || (uint)usage.Index >= (uint)sym.Metadata.Methods.Length)
            return false;
        var methodIndex = usage.Index;
        var methodDef = sym.Metadata.Methods[methodIndex];
        var isStatic = (methodDef.Flags & 0x10) != 0;
        if (!DelegateCtorShapeProven(pending, receiver, methodArg, fourth, true, isStatic)
            || pending is not NewObjExpr allocation
            || methodDef.GenericContainerIndex >= 0
            || emitter.Stubs.GetMethodDef(methodIndex) is not { GenericParameters.Count: 0 } targetDef
            || emitter.Stubs.MethodRefFor(emitter.Module, methodIndex) is not { } methodRef
            || allocation.Definition?.Methods.FirstOrDefault(CallEmitter.IsDelegateConstructor)
                is not { Signature: { } ctorSignature })
            return false;
        if (!isStatic)
        {
            var actual = emitter.Mem.TypeDefOf(receiver.Type);
            if (actual != methodDef.DeclaringType
                && !emitter.Mem.IsStrictDerivedFrom(actual, methodDef.DeclaringType))
                return false;
        }
        var invokeMethod = DelegateInvokeMethod(allocation.Type);
        if (invokeMethod < 0) return false;
        var invoke = MethodShape.Create(sym.Metadata, sym.Registration, emitter.Stubs, emitter.Mem, emitter.Module,
            invokeMethod, -1, classArgsOverride: (allocation.Type as GenericInstanceTypeSignature)?.TypeArguments.ToArray());
        var targetShape = MethodShape.Create(sym.Metadata, sym.Registration, emitter.Stubs, emitter.Mem, emitter.Module,
            methodIndex, -1);
        var comparer = SignatureComparer.Default;
        if (!comparer.Equals(invoke.ReturnType, targetShape.ReturnType)
            || !invoke.Parameters.SequenceEqual(targetShape.Parameters, comparer)
            || ContainsGenericParameter(targetShape.ReturnType)
            || targetShape.Parameters.Any(ContainsGenericParameter))
            return false;

        if (isStatic)
        {
            ctx.IL.Add(CilOpCodes.Ldnull);
            ctx.IL.Add(CilOpCodes.Ldftn, methodRef);
        }
        else if (targetDef.IsVirtual)
        {
            receiver.Emit(ctx);
            ctx.IL.Add(CilOpCodes.Dup);
            ctx.IL.Add(CilOpCodes.Ldvirtftn, methodRef);
        }
        else
        {
            receiver.Emit(ctx);
            ctx.IL.Add(CilOpCodes.Ldftn, methodRef);
        }
        ctx.IL.Add(CilOpCodes.Newobj, new MemberReference(allocation.Type.ToTypeDefOrRef(), ".ctor", ctorSignature));
        regs.ClobberVolatiles(CallEmitter.Volatile, clearOutBuffers: false);
        var local = regs.NewLocal(allocation.Type);
        ctx.IL.Add(CilOpCodes.Stloc, local);
        regs.ReplaceAll(allocation, new LocalExpr(local));
        Elided++;
        return true;
    }

    /// <summary>
    /// Exact-type argument proof for a call-site-proven interface tail dispatch:
    /// the value's recovered type is the parameter type, or it is a literal whose
    /// value is unambiguous for that parameter (null reference, boolean). A
    /// marker or native value never proves an argument.
    /// </summary>
    internal static bool InterfaceTailArgumentMatches(Expr? value, TypeSignature parameter) =>
        value is not (null or MarkerExpr or NativeExpr)
        && (SignatureComparer.Default.Equals(value.Type, parameter)
            || value is ConstExpr { Value: 0 } && Expr.KindOf(parameter) == ValueKind.Ref
            || value is ConstExpr { Value: 0 or 1, FromFloatBits: false }
                && parameter.ElementType == ElementType.Boolean);

    private bool TryEmitInterfaceTailFromCallSite(EmitContext ctx, ulong target, int slot,
        MarkerExpr iface, Expr receiver, bool bufferFirst = false)
    {
        if ((uint)iface.Index >= (uint)sym.Metadata.TypeDefinitions.Length) return false;
        var definition = sym.Metadata.TypeDefinitions[iface.Index];
        if ((definition.Flags & (uint)System.Reflection.TypeAttributes.Interface) == 0
            || (uint)slot >= (uint)definition.MethodCount)
            return false;
        var methodIndex = definition.MethodStart + slot;
        var method = sym.Metadata.Methods[methodIndex];
        var parameterCount = method.ParameterCount;
        if (parameterCount is not (1 or 2) || method.GenericContainerIndex >= 0
            || EnvSwitches.IsOn(parameterCount == 1
                ? EnvSwitches.NoIfaceTailParam1
                : EnvSwitches.NoIfaceTailParam2)
            || helperMap!.InterfaceTailArity(target) is not (-1) and var provenArity
                && provenArity != parameterCount
            || receiver is ConstExpr or FloatExpr or MarkerExpr or NativeExpr
            || receiver.Kind != ValueKind.Ref || receiver.Type is not { } receiverType)
            return false;

        // Shifted incoming locations: slot, interface and receiver occupy the
        // first three registers, so member arguments start in the fourth
        // register and continue in the first outgoing stack slot. A
        // struct-return invoker prepends the hidden buffer, shifting member
        // arguments one stack slot further out.
        Expr? first;
        if (bufferFirst)
            first = regs.GetSlot(regs.SlotKey(4 * sizeof(long)));
        else if (!ArgumentLocations.TryReadHelperArg(regs, 3, out first)) return false;
        if (first is null) return false;
        var secondKey = regs.SlotKey((bufferFirst ? 5 : 4) * sizeof(long));
        var second = parameterCount == 2 ? regs.GetSlot(secondKey) : null;
        var secondWidth = parameterCount == 2 ? regs.GetSlotWidth(secondKey) : 0;
        if (parameterCount == 2 && (second is null || secondWidth is not (1 or 2 or 4 or 8))) return false;

        var interfaceType = iface.Usage is { Kind: Registration.MetadataUsageKind.TypeInfo } usage
            ? emitter.Stubs.ToSig(emitter.Module, usage.Index) as GenericInstanceTypeSignature
            : null;
        if (definition.GenericContainerIndex >= 0
            && (interfaceType is null || emitter.Mem.TypeDefOf(interfaceType) != iface.Index))
            return false;
        var shape = MethodShape.Create(sym.Metadata, sym.Registration, emitter.Stubs, emitter.Mem,
            emitter.Module, methodIndex, -1, classArgsOverride: interfaceType?.TypeArguments.ToArray());
        var dispatchType = (TypeSignature?)interfaceType
            ?? emitter.Stubs.TypeRefFor(emitter.Module, iface.Index)?.ToTypeSignature(false);
        if (shape.IsStatic || shape.HasReturnBuffer != bufferFirst || shape.Parameters.Count != parameterCount
            || shape.Parameters.Any(p => p is ByReferenceTypeSignature || ContainsGenericParameter(p))
            || ContainsGenericParameter(shape.ReturnType)
            || !InterfaceTailArgumentMatches(first, shape.Parameters[0])
            || bufferFirst && regs.GetSlotWidth(regs.SlotKey(4 * sizeof(long))) is not (1 or 2 or 4 or 8)
            || bufferFirst && regs.GetSlotWidth(regs.SlotKey(4 * sizeof(long)))
                < Math.Min(8, Math.Max(1, emitter.Mem.ValueSize(shape.Parameters[0])))
            || parameterCount == 2 && (!InterfaceTailArgumentMatches(second, shape.Parameters[1])
                || secondWidth < Math.Min(8, Math.Max(1, emitter.Mem.ValueSize(shape.Parameters[1]))))
            || dispatchType is null
            || !SignatureComparer.Default.Equals(receiverType, dispatchType)
                && receiverType.ElementType != ElementType.Object
                && !InterfaceInvokePair.ReceiverImplementsInterface(sym, emitter, receiverType, dispatchType, slot))
        {
            Diagnostics.ShapeCounters.Hit(
                $"iface-tail-callsite-decline:params{parameterCount}"
                + $":first={first.GetType().Name}/{first.Kind}"
                + $":second={(second is null ? "none" : second.GetType().Name + "/" + second.Kind)}"
                + $":receiver={receiver.GetType().Name}");
            return false;
        }

        var emitReceiver = SignatureComparer.Default.Equals(receiverType, dispatchType)
            ? receiver
            : new InterfaceCastExpr(receiver, dispatchType);
        Expr[] args = parameterCount == 1 ? [first] : [first, second!];
        if (!emitter.Emit(ctx, methodIndex, -1, emitReceiver, interfaceType, args)) return false;
        Diagnostics.ShapeCounters.Hit($"iface-tail-param{parameterCount}:emitted");
        return true;
    }

    /// <summary>
    /// Handles ICF-folded identity thunks (<c>mov rax, rcx; ret</c> on Win64, or
    /// <c>push ebp; mov ebp, esp; mov eax, [ebp+8]; pop ebp; ret</c> / <c>mov eax, [esp+4]; ret</c> on Win32)
    /// when called with a <see cref="MarkerKind.MethodInfo"/> argument (such as Unity 6000.7
    /// <c>TypeManagerV2.RegisterFactory</c> factory pointer registration). Passing a MethodInfo*
    /// through an identity function preserves the marker so the consumer emits <c>ldftn</c>
    /// instead of mistakenly invoking an ICF-aliased <c>Locale.GetText(string)</c>.
    /// </summary>
    internal static bool IsIdentityReturnArg0Bytes(ReadOnlySpan<byte> code, NativeAbi abi) => abi switch
    {
        NativeAbi.Win64 =>
            code.StartsWith((ReadOnlySpan<byte>)[0x48, 0x8B, 0xC1, 0xC3])
            || code.StartsWith((ReadOnlySpan<byte>)[0x48, 0x89, 0xC8, 0xC3]),
        NativeAbi.Win32 =>
            code.StartsWith((ReadOnlySpan<byte>)[0x55, 0x8B, 0xEC, 0x8B, 0x45, 0x08, 0x5D, 0xC3])
            || code.StartsWith((ReadOnlySpan<byte>)[0x8B, 0x44, 0x24, 0x04, 0xC3]),
        _ => false,
    };

    private bool TryEmitIdentityMethodInfoCall(ulong target)
    {
        if (ArgumentLocations.ReadHelperArg(regs, 0) is not MarkerExpr { Marker: MarkerKind.MethodInfo } methodInfoArg)
            return false;
        var span = sym.Registration.Reader.SliceMemory(target, 8).Span;
        if (!IsIdentityReturnArg0Bytes(span, ArgumentLocations.Abi))
            return false;
        regs.ClobberVolatiles(CallEmitter.Volatile, clearOutBuffers: false);
        regs.Set(Register.RAX, methodInfoArg);
        Elided++;
        return true;
    }

    /// <summary>
    /// Checks whether a native body (following at most one direct tail jump) is strictly pure
    /// metadata/class initialization followed by return — no managed calls, no non-frame/non-init-flag
    /// stores, and no side effects. Used to elide empty base-constructor copies (e.g.
    /// <c>Behaviour..ctor</c> / <c>UnityEngine.Object..ctor</c>) called on a fresh allocation.
    /// </summary>
    internal static bool IsPureInitAndRet(X64Disassembler disasm, ulong target, Func<ulong, Runtime.RuntimeHelperKind> helperKind) =>
        IsPureInitAndRet(va => disasm.Disassemble(va, 0x80).Instructions, target, helperKind);

    internal static bool IsPureInitAndRet(Func<ulong, IReadOnlyList<Instruction>> disassemble, ulong target, Func<ulong, Runtime.RuntimeHelperKind> helperKind)
    {
        var cur = target;
        var total = 0;
        for (var hop = 0; hop < 3; hop++)
        {
            var insns = disassemble(cur);
            if (insns.Count == 0) return false;
            var tailTarget = 0UL;
            for (var i = 0; i < insns.Count; i++)
            {
                if (++total > 32) return false;
                var ins = insns[i];
                if (ins.Mnemonic is Mnemonic.Nop or Mnemonic.Int3 or Mnemonic.Push or Mnemonic.Pop) continue;
                if (ins.Mnemonic is Mnemonic.Ret or Mnemonic.Retf) return true;
                if (ins.Mnemonic == Mnemonic.Jmp && ins.Op0Kind is OpKind.NearBranch64 or OpKind.NearBranch32)
                {
                    if (ins.NearBranchTarget >= insns[0].IP && ins.NearBranchTarget <= insns[^1].IP) continue;
                    tailTarget = ins.NearBranchTarget;
                    break;
                }
                if (ins.FlowControl == FlowControl.ConditionalBranch) continue;
                if (ins.FlowControl == FlowControl.Call)
                {
                    if (ins.Op0Kind is not (OpKind.NearBranch64 or OpKind.NearBranch32)) return false;
                    var kind = helperKind(ins.NearBranchTarget);
                    if (kind is not (Runtime.RuntimeHelperKind.MetadataInit or Runtime.RuntimeHelperKind.ClassInit)) return false;
                    continue;
                }
                if (ins.Mnemonic is Mnemonic.Cmp or Mnemonic.Test) continue;
                if (ins.Mnemonic is Mnemonic.Lea or Mnemonic.Mov or Mnemonic.Movzx or Mnemonic.Xor or Mnemonic.Sub or Mnemonic.Add)
                {
                    if (ins.Op0Kind == OpKind.Memory)
                    {
                        var isFrame = ins.MemoryBase is Register.RSP or Register.RBP or Register.ESP or Register.EBP;
                        var isInitByte = ins.MemorySize == MemorySize.UInt8
                            && ins.Op1Kind == OpKind.Immediate8 && ins.Immediate8 == 1
                            && (ins.IsIPRelativeMemoryOperand || ins.MemoryBase == Register.None);
                        if (!isFrame && !isInitByte) return false;
                    }
                    continue;
                }
                return false;
            }
            if (tailTarget == 0) return false;
            if (helperKind(tailTarget) is Runtime.RuntimeHelperKind.MetadataInit or Runtime.RuntimeHelperKind.ClassInit)
                return true;
            cur = tailTarget;
        }
        return false;
    }

    private bool TryElideEmptyInitCtorCall(ulong target, bool? returnValueUsed, bool isCall)
    {
        // Elision is a deletion: identity proof first, body shape second.
        // Unknown return use is not unused.
        if (!isCall || returnValueUsed != false || helperMap is null) return false;
        if (EnvSwitches.IsOn(EnvSwitches.NoEmptyCtorElide)) return false;
        if (ArgumentLocations.Abi is not (NativeAbi.Win64 or NativeAbi.Win32)) return false;
        var recv = ArgumentLocations.Abi == NativeAbi.Win32 ? emitter.Win32ThisCandidate() : regs.Get(ArgumentLocations.IntArg(0));
        var isFresh = recv is NewObjExpr
            || recv is LocalExpr freshLocal && regs.FreshAllocationType(freshLocal.Local) is not null
            || InConstructor && recv is ArgExpr { Parameter.Index: -1 };
        if (!isFresh) return false;
        // Every folded candidate must be a parameterless instance
        // constructor on a strict ancestor of the receiver type: kind
        // identity is proven despite ambiguity of which candidate.
        var receiverTd = InConstructor && recv is ArgExpr { Parameter.Index: -1 }
            ? emitter.CurrentTypeDef
            : emitter.ReceiverTypeDef();
        var candidates = sym.Map.CandidatesAt(target);
        if (receiverTd < 0 || candidates.Count == 0)
        {
            Diagnostics.ShapeCounters.Hit("empty-ctor-elide-decline:no-candidates");
            return false;
        }
        foreach (var candidate in candidates)
        {
            var methodIndex = candidate.MethodIndex;
            if (candidate.MethodSpecIndex >= 0
                && (uint)candidate.MethodSpecIndex < (uint)sym.Registration.MethodSpecs.Count)
                methodIndex = sym.Registration.MethodSpecs[candidate.MethodSpecIndex].MethodDefinitionIndex;
            if ((uint)methodIndex >= (uint)sym.Metadata.Methods.Length)
            {
                Diagnostics.ShapeCounters.Hit("empty-ctor-elide-decline:non-ctor-candidate");
                return false;
            }
            var mdef = sym.Metadata.Methods[methodIndex];
            var decl = mdef.DeclaringType;
            if (sym.Metadata.GetString(mdef.NameIndex) != ".ctor"
                || mdef.ParameterCount != 0
                || (mdef.Flags & 0x0010) != 0
                || (uint)decl >= (uint)sym.Metadata.TypeDefinitions.Length
                || sym.Metadata.TypeDefinitions[decl].GenericContainerIndex >= 0)
            {
                Diagnostics.ShapeCounters.Hit("empty-ctor-elide-decline:non-ctor-candidate");
                return false;
            }
            if (decl == receiverTd || !emitter.Mem.IsStrictDerivedFrom(receiverTd, decl))
            {
                Diagnostics.ShapeCounters.Hit("empty-ctor-elide-decline:unrelated-declaring-type");
                return false;
            }
        }
        var disasm = new X64Disassembler(sym);
        if (!IsPureInitAndRet(disasm, target, helperMap.KindOf))
        {
            Diagnostics.ShapeCounters.Hit("empty-ctor-elide-decline:body");
            return false;
        }
        Diagnostics.ShapeCounters.Hit("empty-ctor-elide:applied");
        regs.ClobberVolatiles(CallEmitter.Volatile, clearOutBuffers: false);
        Elided++;
        return true;
    }

    internal static bool IsEmptyVoidRetBytes(ReadOnlySpan<byte> code) =>
        (code.Length >= 1 && code[0] == 0xC3)
        || (code.Length >= 3 && code[0] == 0xC2 && code[1] == 0x00 && code[2] == 0x00);

    private bool TryElideEmptyVoidRetCall(ulong target, bool isCall, ValueKind? tailFloatKind, bool? returnValueUsed)
    {
        if (!isCall || tailFloatKind is not null || returnValueUsed == true) return false;
        var span = sym.Registration.Reader.SliceMemory(target, 4).Span;
        if (!IsEmptyVoidRetBytes(span)) return false;
        regs.ClobberVolatiles(CallEmitter.Volatile, clearOutBuffers: false);
        Elided++;
        return true;
    }

    private bool HandleUnknown(EmitContext ctx, ulong target, ulong ip, bool resultNullTested, ValueKind? tailFloatKind, bool isCall, bool stelemProven = false, bool? returnValueUsed = null)
    {
        if (TryElideEmptyVoidRetCall(target, isCall, tailFloatKind, returnValueUsed)) return false;
        if (TryElideEmptyInitCtorCall(target, returnValueUsed, isCall)) return false;
        if (isCall && TryEmitDelegateCtorFusion(ctx, target)) return false;
        if (helperMap?.InterfaceTailArity(target) is >= 0 and var arity
            && (arity < 2 || isCall && (!IsIteratorMoveNext || arity == 2)) && TryEmitInterfaceTailCall(ctx, arity, target))
            return false;
        if (helperMap is not null
            && helperMap.KindOf(target) is Runtime.RuntimeHelperKind.IfaceSlotTailCall or Runtime.RuntimeHelperKind.VirtSlotCall
                or Runtime.RuntimeHelperKind.IfaceSlotCall or Runtime.RuntimeHelperKind.VirtSlotTailCall)
        {
            var hk = helperMap.KindOf(target);
            if (hk == Runtime.RuntimeHelperKind.IfaceSlotTailCall)
            {
                // The helper tail-jumps to the implementation, so the caller's registers still hold the member's own
                // arguments: only a 0-parameter member can be re-emitted without reading arguments that are not there.
                var fixedIfaceSlot = helperMap?.FixedIfaceSlot(target) ?? -1;
                // A fixed-interface helper bakes the interface into its body and
                // arg1 is stale; a caller marker is trusted only when it agrees.
                var callerTailIface = ArgumentLocations.ReadHelperArg(regs, 1) as MarkerExpr;
                if (callerTailIface is not { Marker: MarkerKind.TypeInfo }) callerTailIface = null;
                var fixedTailIface = FixedInterfaceMarker(target);
                var tailIface = fixedTailIface ?? callerTailIface;
                if ((fixedIfaceSlot >= 0
                        || ArgumentLocations.ReadHelperArg(regs, 0) is ConstExpr { Value: >= 0 })
                    && tailIface is not null
                    && (callerTailIface is null || fixedTailIface is null
                        || callerTailIface.Index == fixedTailIface.Index)
                    && (uint)tailIface.Index < (uint)sym.Metadata.TypeDefinitions.Length)
                {
                    var tailDef = sym.Metadata.TypeDefinitions[tailIface.Index];
                    var tailSlot = fixedIfaceSlot >= 0 ? fixedIfaceSlot
                        : (int)((ConstExpr)ArgumentLocations.ReadHelperArg(regs, 0)).Value;
                    // A literal receiver is a value the lifter lost (a null constant, typically): dispatching on it would
                    // print a call on `default(T)` instead of the honest native call.
                    var tailReceiver = ArgumentLocations.ReadHelperArg(regs, 2);
                    if ((uint)tailSlot < (uint)tailDef.MethodCount
                        && sym.Metadata.Methods[tailDef.MethodStart + tailSlot] is { ParameterCount: 0 }
                        && tailReceiver is not (ConstExpr or FloatExpr)
                        && emitter.Emit(ctx, tailDef.MethodStart + tailSlot, -1, tailReceiver)) return false;
                    // One- or two-parameter member whose helper body did not prove
                    // its arity: the call site itself must prove the layout — slot,
                    // interface and receiver as above, every argument in its shifted
                    // incoming location (fourth register, then first stack slot) with
                    // the parameter's exact type, and a receiver proven to implement
                    // the interface. Anything weaker stays identity-only residue.
                    if (TryEmitInterfaceTailFromCallSite(ctx, target, tailSlot, tailIface, tailReceiver))
                        return false;
                    Diagnostics.ShapeCounters.Hit(
                        $"iface-tail-decline:slot{((uint)tailSlot < (uint)tailDef.MethodCount ? "in" : "out")}" +
                        $":params{((uint)tailSlot < (uint)tailDef.MethodCount ? sym.Metadata.Methods[tailDef.MethodStart + tailSlot].ParameterCount : -1)}" +
                        $":receiver={tailReceiver?.GetType().Name ?? "null"}/{tailReceiver?.Kind}:arity{helperMap?.InterfaceTailArity(target)}");
                }
            }
            if (hk == Runtime.RuntimeHelperKind.VirtSlotTailCall && ArgumentLocations.Abi is NativeAbi.Win64 or NativeAbi.SysV)
            {
                // Fixed-slot thunk (`mov rcx, rdx; ...; jmp rax`): receiver is in rdx (arg 1), rcx is clobbered.
                // Slot-arg thunk: (slot in rcx, receiver in rdx).
                if (TryResolveVirtSlotTailCallArgs(
                        helperMap?.FixedVirtSlot(target) ?? -1,
                        ArgumentLocations.ReadHelperArg(regs, 0),
                        ArgumentLocations.ReadHelperArg(regs, 1),
                        out var slot,
                        out var receiverExpr))
                {
                    var td = emitter.Mem.TypeDefOf(receiverExpr.Type);
                    if (td >= 0 && VTableResolver.Resolve(sym.Metadata, td, slot, sym.Registration, sym.Names) is { } vt)
                    {
                        if (emitter.Emit(ctx, vt.MethodIndex, vt.SpecIndex, receiverExpr)) return false;
                    }
                }
            }
            if (ArgumentLocations.Abi == NativeAbi.Win64 && helperMap!.IsBufferFirstInvoker(target)
                && ArgumentLocations.ReadHelperArg(regs, 1) is ConstExpr { Value: >= 0 and var bufferSlotLong })
            {
                // Struct-return invoker: (buffer, slot, …) — the slot constant is
                // in arg1, not arg0, and the member must itself return through a
                // hidden buffer for the layout to be the proven one.
                var bufferSlot = (int)bufferSlotLong;
                if (hk == Runtime.RuntimeHelperKind.IfaceSlotCall
                    && ArgumentLocations.ReadHelperArg(regs, 2) is MarkerExpr { Marker: MarkerKind.TypeInfo } bufferIface
                    && (uint)bufferIface.Index < (uint)sym.Metadata.TypeDefinitions.Length)
                {
                    var bufferDef = sym.Metadata.TypeDefinitions[bufferIface.Index];
                    var bufferReceiver = ArgumentLocations.ReadHelperArg(regs, 3);
                    if ((uint)bufferSlot < (uint)bufferDef.MethodCount
                        && sym.Metadata.Methods[bufferDef.MethodStart + bufferSlot] is { ParameterCount: 0 }
                        && bufferReceiver is not (ConstExpr or FloatExpr or MarkerExpr or NativeExpr)
                        && bufferReceiver.Kind == ValueKind.Ref)
                    {
                        var methodIndex = bufferDef.MethodStart + bufferSlot;
                        var interfaceType = bufferIface.Usage is { Kind: Registration.MetadataUsageKind.TypeInfo } usage
                            ? emitter.Stubs.ToSig(emitter.Module, usage.Index) as AsmResolver.DotNet.Signatures.GenericInstanceTypeSignature
                            : null;
                        var shape = MethodShape.Create(sym.Metadata, sym.Registration, emitter.Stubs, emitter.Mem,
                            emitter.Module, methodIndex, -1, classArgsOverride: interfaceType?.TypeArguments.ToArray());
                        if (!shape.IsStatic && shape.HasReturnBuffer
                            && emitter.Emit(ctx, methodIndex, -1, bufferReceiver, interfaceType, null)) return false;
                    }
                    if (TryEmitInterfaceTailFromCallSite(ctx, target, bufferSlot, bufferIface, bufferReceiver, bufferFirst: true))
                        return false;
                }
                if (hk == Runtime.RuntimeHelperKind.VirtSlotCall)
                {
                    var bufferReceiver = ArgumentLocations.ReadHelperArg(regs, 2);
                    var td = bufferReceiver is not (ConstExpr or FloatExpr or MarkerExpr or NativeExpr)
                        ? emitter.Mem.TypeDefOf(bufferReceiver.Type) : -1;
                    if (td >= 0 && VTableResolver.Resolve(sym.Metadata, td, bufferSlot, sym.Registration, sym.Names) is { } vt)
                    {
                        var shape = MethodShape.Create(sym.Metadata, sym.Registration, emitter.Stubs, emitter.Mem,
                            emitter.Module, vt.MethodIndex, vt.SpecIndex);
                        // Member arguments start in arg3 and continue in the first
                        // outgoing stack slot; each must prove its exact type.
                        Expr?[] forwarded = shape.Parameters.Count switch
                        {
                            0 => [],
                            1 => [ArgumentLocations.TryReadHelperArg(regs, 3, out var a0) ? a0 : null],
                            2 => [ArgumentLocations.TryReadHelperArg(regs, 3, out var b0) ? b0 : null,
                                  regs.GetSlot(regs.SlotKey(4 * sizeof(long)))],
                            _ => [null],
                        };
                        if (!shape.IsStatic && shape.HasReturnBuffer && shape.Parameters.Count <= 2
                            && forwarded.Zip(shape.Parameters).All(pair =>
                                InterfaceTailArgumentMatches(pair.First, pair.Second))
                            && (shape.Parameters.Count < 2
                                || regs.GetSlotWidth(regs.SlotKey(4 * sizeof(long))) is 1 or 2 or 4 or 8
                                && regs.GetSlotWidth(regs.SlotKey(4 * sizeof(long)))
                                    >= Math.Min(8, Math.Max(1, emitter.Mem.ValueSize(shape.Parameters[1]))))
                            && emitter.Emit(ctx, vt.MethodIndex, vt.SpecIndex, bufferReceiver, null,
                                forwarded.Cast<Expr>().ToArray())) return false;
                    }
                }
            }
            if (ArgumentLocations.Abi == NativeAbi.Win32
                && ArgumentLocations.ReadHelperArg(regs, 0) is ConstExpr { Value: >= 0 and var slotLong })
            {
                var slot = (int)slotLong;
                if (hk == Runtime.RuntimeHelperKind.VirtSlotCall)
                {
                    var obj = ArgumentLocations.ReadHelperArg(regs, 1);
                    var td = emitter.Mem.TypeDefOf(obj.Type);
                    if (td >= 0 && VTableResolver.Resolve(sym.Metadata, td, slot, sym.Registration, sym.Names) is { } vt)
                    {
                        regs.RspDelta -= 4;
                        try { if (emitter.Emit(ctx, vt.MethodIndex, vt.SpecIndex, obj)) return false; }
                        finally { regs.RspDelta += 4; }
                    }
                }
                else
                {
                    var iface = ArgumentLocations.ReadHelperArg(regs, 1);
                    var obj = ArgumentLocations.ReadHelperArg(regs, 2);
                    if (iface is MarkerExpr { Marker: MarkerKind.TypeInfo } im
                        && VTableResolver.Resolve(sym.Metadata, im.Index, (int)slot, sym.Registration, sym.Names) is { } inv)
                    {
                        regs.RspDelta -= 8;
                        try { if (emitter.Emit(ctx, inv.MethodIndex, inv.SpecIndex, obj)) return false; }
                        finally { regs.RspDelta += 8; }
                    }
                }
            }
        }
        switch (helpers?.Emit(ctx, target, resultNullTested, stelemProven))
        {
            case Runtime.HelperOutcome.Handled: Elided++; BoilerplateCallSites.Add(ip); return false;
            case Runtime.HelperOutcome.Terminated: return true;
        }
        if (helperMap?.KindOf(target) == Runtime.RuntimeHelperKind.ResolveInternalCall)
        {
            const string resolver = "il2cpp_resolve_icall";
            if (ArgumentLocations.ReadHelperArg(regs, 0) is ConstExpr { DataAddress: { } address }
                && sym.Registration.Reader.ReadCString(address) is { } signature
                && signature.Contains("::", StringComparison.Ordinal)
                && signature.All(c => c is >= ' ' and <= '~'))
            {
                if (InternalCalls?.Resolve(signature) is >= 0 and var resolved
                    && (uint)resolved < (uint)sym.Metadata.Methods.Length)
                {
                    // Keep the resolver call as a fallback when the following indirect/tail call
                    // cannot consume the marker (generic container, current method, shape mismatch).
                    EmitNative(ctx, $"{resolver}(\"{signature}\")", tailFloatKind, address);
                    regs.Set(Register.RAX, new MarkerExpr(MarkerKind.MethodPointer, resolved, $"icall_{resolved}",
                        usage: new Registration.MetadataUsage(0, Registration.MetadataUsageKind.MethodDef, resolved)));
                    return false;
                }
                EmitNative(ctx, $"{resolver}(\"{signature}\")", tailFloatKind, address);
            }
            else
                EmitNative(ctx, resolver, tailFloatKind);
            return false;
        }
        // Known CRT math imports/thunks must run before runtime-metadata marker heuristics: eliding an inline
        // class-init guard before a math call can leave TypeInfo in RCX when entering modf/floor/ceil.
        var name = helperMap?.ExportNames.GetValueOrDefault(target);
        if (name is not null)
        {
            if (Runtime.CrtMath.TryEmitModF(name, ctx, regs, emitter.Mem, emitter.Slots, ctx.Module.CorLibTypeFactory))
                return false;
            if (Runtime.CrtMath.TryEmitWin32Shift64(name, ctx, regs, ctx.Module.CorLibTypeFactory))
                return false;
            var win32Abi = helperMap?.Win32MathAbis.GetValueOrDefault(target, Runtime.Win32MathAbi.StackToSt0) ?? Runtime.Win32MathAbi.StackToSt0;
            if (Runtime.CrtMath.Build(name, regs, ctx.Module.CorLibTypeFactory, win32Abi) is { } math)
            {
                var resultType = math.Type ?? (math.Kind == ValueKind.R4 ? ctx.Module.CorLibTypeFactory.Single : ctx.Module.CorLibTypeFactory.Double);
                var result = regs.NewLocal(resultType);
                math.Emit(ctx);
                ctx.IL.Add(CilOpCodes.Stloc, result);
                regs.ClobberVolatiles(CallEmitter.Volatile, clearOutBuffers: false);
                var resExpr = new LocalExpr(result);
                if (name == "__dtol3")
                {
                    regs.Set(Register.RAX, resExpr);
                    regs.Set(Register.RDX, new ConvExpr(
                        new BinaryExpr(CilOpCodes.Shr, resExpr, new ConstExpr(32, ValueKind.I4), ValueKind.I8),
                        ctx.Module.CorLibTypeFactory.Int32));
                }
                else if (name == "_ftol2")
                {
                    regs.Set(Register.RAX, resExpr);
                }
                else if (name == "_ftol2_64")
                {
                    regs.Set(Register.RAX, new ConvExpr(resExpr, ctx.Module.CorLibTypeFactory.Int32));
                    regs.Set(Register.RDX, new ConvExpr(
                        new BinaryExpr(CilOpCodes.Shr_Un, resExpr, new ConstExpr(32, ValueKind.I4), ValueKind.I8),
                        ctx.Module.CorLibTypeFactory.Int32));
                }
                else if (ArgumentLocations.Abi == NativeAbi.Win32 && win32Abi != Runtime.Win32MathAbi.XmmToXmm)
                {
                    regs.Clobber(Register.ST1);
                    regs.Set(Register.ST0, resExpr);
                }
                else
                {
                    regs.Set(Register.XMM0, resExpr);
                }
                return false;
            }
        }
        // An unknown call is never elided on argument shape alone. A TypeInfo marker in the first
        // argument is also the shape of an allocation call whose classification was missed; eliding
        // it would delete the allocation and flow the marker onward as the constructed object.
        // Classified helpers were handled above; anything else stays visible native residue below.
        if (TryEmitLabeledRgctxCall(ctx, target)) return false;
        var helperKind = helperMap?.KindOf(target) ?? Runtime.RuntimeHelperKind.Unknown;
        // String allocation from a proven constant buffer is a string literal in source form.
        if (helperKind == Runtime.RuntimeHelperKind.StringNew
            && ArgumentLocations.ReadHelperArg(regs, 0) is ConstExpr { DataAddress: { } buffer }
            && sym.Registration.Reader.ReadCString(buffer) is { } literal
            && literal.All(c => c is >= ' ' and <= '~'))
        {
            var stringLocal = regs.NewLocal(ctx.Module.CorLibTypeFactory.String);
            ctx.IL.Add(CilOpCodes.Ldstr, literal);
            ctx.IL.Add(CilOpCodes.Stloc, stringLocal);
            regs.ClobberVolatiles(CallEmitter.Volatile, clearOutBuffers: false);
            regs.Set(Register.RAX, new LocalExpr(stringLocal));
            Elided++;
            BoilerplateCallSites.Add(ip);
            return false;
        }
        if (name is null && helperKind != Runtime.RuntimeHelperKind.Unknown)
        {
            // Identity proven, arguments not recovered at this site: residue shrinks to the
            // named role with a reason code, and the result carries the role's proven type.
            // Nothing is elided and no semantics are fabricated.
            var roleName = helperKind == Runtime.RuntimeHelperKind.MemZeroThunk ? "memzero" : helperKind.ToString();
            {
                var rcxArg = ArgumentLocations.ReadHelperArg(regs, 0);
                var rdxArg = ArgumentLocations.ReadHelperArg(regs, 1);
                string Shape(Expr? e) => e is MarkerExpr m ? $"Marker:{m.Marker}"
                    : e is BinaryExpr b ? $"Binary:{b.Op.Code}:{b.Left.GetType().Name}/{b.Left.Kind}+{b.Right.GetType().Name}/{b.Right.Kind}:off{(b.Right is ConstExpr bc ? bc.Value : -1)}:ltype{(b.Left.Type is null ? "null" : b.Left.Type.ElementType.ToString())}"
                    : $"{e?.GetType().Name ?? "null"}/{e?.Kind}";
                Diagnostics.ShapeCounters.Hit($"helper-identity-only:role={helperKind}:rcx={Shape(rcxArg)}:rdx={Shape(rdxArg)}");
            }
            var argumentMissing = helperKind is Runtime.RuntimeHelperKind.StringNew
                or Runtime.RuntimeHelperKind.StringNewLength or Runtime.RuntimeHelperKind.StringNewUtf16
                or Runtime.RuntimeHelperKind.StringIntern or Runtime.RuntimeHelperKind.TypeObject
                or Runtime.RuntimeHelperKind.ClassFromType;
            Report(DiagnosticCodes.UnresolvedCall,
                $"Call to {roleName} helper at sub_{target - sym.Registration.Reader.ImageBase:X} (role identified; arguments not recovered at this site).",
                ip,
                argumentMissing ? Provenance.LedgerReasonCodes.HelperRoleArgumentNotRecovered
                    : Provenance.LedgerReasonCodes.HelperRoleIdentityOnly,
                argumentMissing
                    ? $"helper role {helperKind} is proven but a required argument was not recovered at this site"
                    : $"helper role {helperKind} is proven but no honest C# form is proven for this site's arguments",
                target);
            EmitNative(ctx, roleName, tailFloatKind, typedResult: TypedHelperResult(ctx, helperKind));
            return false;
        }
        name ??= $"sub_{target - sym.Registration.Reader.ImageBase:X}";
        var discovery = helperMap?.DiscoveryOf(target);
        {
            var best = discovery is { Candidates.Count: > 0 } ? discovery.Candidates[0] : null;
            var rcxArg = ArgumentLocations.ReadHelperArg(regs, 0);
            var rdxArg = ArgumentLocations.ReadHelperArg(regs, 1);
            var r8Arg = ArgumentLocations.ReadHelperArg(regs, 2);
            string Shape(Expr? e) => e is MarkerExpr m ? $"Marker:{m.Marker}" : $"{e?.GetType().Name ?? "null"}/{e?.Kind}";
            Diagnostics.ShapeCounters.Hit(
                $"helper-decline:status={discovery?.Status.ToString() ?? "none"}:best={best?.Role.ToString() ?? "none"}" +
                $":score{(best is null ? "none" : best.Score >= 50 ? "50+" : best.Score >= 35 ? "35-49" : "<35")}" +
                $":sites{(discovery is null ? "none" : discovery.CallSites >= 10 ? "10+" : discovery.CallSites >= 2 ? "2-9" : "1")}" +
                $":rcx={Shape(rcxArg)}:rdx={Shape(rdxArg)}:r8={Shape(r8Arg)}");
        }
        Report(DiagnosticCodes.UnresolvedCall, $"Call to {name} (no metadata method; runtime helper or inlined-function thunk).", ip,
            discovery?.ReasonCode,
            discovery is null
                ? "call target identity was not proven to be a metadata method or known runtime helper"
                : $"helper role discovery declined: {discovery.Describe()}",
            target);
        EmitNative(ctx, name, tailFloatKind);
        return false;
    }

    /// <summary>Result type a proven helper role guarantees, for typed identity-only residue.</summary>
    private static AsmResolver.DotNet.Signatures.TypeSignature? TypedHelperResult(
        EmitContext ctx, Runtime.RuntimeHelperKind kind) => kind switch
    {
        Runtime.RuntimeHelperKind.StringNew or Runtime.RuntimeHelperKind.StringNewLength
            or Runtime.RuntimeHelperKind.StringNewUtf16 or Runtime.RuntimeHelperKind.StringIntern
            => ctx.Module.CorLibTypeFactory.String,
        Runtime.RuntimeHelperKind.TypeObject
            => ctx.Module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "Type").ToTypeSignature(false),
        Runtime.RuntimeHelperKind.ClassFromType or Runtime.RuntimeHelperKind.ObjectNew
            or Runtime.RuntimeHelperKind.ArrayNew or Runtime.RuntimeHelperKind.Box
            => ctx.Module.CorLibTypeFactory.Object,
        _ => null,
    };

    // A slot index can be materialized directly as a constant, or as constant arithmetic on a
    // zeroed register (`lea ecx, [r12+5]` with r12 tracked as 0); both are the same proven constant.
    internal static bool TryResolveVirtSlotTailCallArgs(int fixedSlot, Expr? arg0, Expr? arg1, out int slot, out Expr receiver)
    {
        if (fixedSlot >= 0)
        {
            slot = fixedSlot;
            receiver = arg1!;
        }
        else if (arg0 is ConstExpr { Value: >= 0 and var sv })
        {
            slot = (int)sv;
            receiver = arg1!;
        }
        else
        {
            slot = -1;
            receiver = null!;
            return false;
        }
        if (receiver is null or ConstExpr or FloatExpr)
        {
            slot = -1;
            receiver = null!;
            return false;
        }
        return true;
    }

    internal static bool TryConstSlot(Expr expr, out long slot)
    {
        switch (expr)
        {
            case ConstExpr c when c.Value is >= 0 and <= ushort.MaxValue:
                slot = c.Value;
                return true;
            case BinaryExpr b when b.Op.Code == CilCode.Add
                && TryConstSlot(b.Left, out var left) && TryConstSlot(b.Right, out var right)
                && left + right is >= 0 and <= ushort.MaxValue:
                slot = left + right;
                return true;
            default:
                slot = 0;
                return false;
        }
    }

}
