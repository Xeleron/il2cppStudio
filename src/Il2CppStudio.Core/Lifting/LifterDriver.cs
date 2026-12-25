using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Iced.Intel;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Disassembly;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Core.Lifting;

public sealed record LiftResult(int MethodIndex, bool Success, int NativeInstructions, int CilInstructions,
    int NativeFallbacks, int UnresolvedCalls, int ElidedRuntimeChecks, string? Error)
{
    /// <summary>Conversion / fallback notes collected during emission (written to the per-assembly error log).</summary>
    public IReadOnlyList<string> Notes { get; init; } = [];
    public int LoadsMaterialized { get; init; }
}

/// <summary>
/// Lifts one method: disassembles it with exact .pdata bounds, builds the block graph, wires the per-method
/// components (registers, operands, translators, calls, entry/return) and emits one CIL block per native block.
/// </summary>
public sealed class LifterDriver(NativeSymbolizer sym, StubAssemblyBuilder stubs, X64Disassembler disasm, IDiagnosticSink sink,
    Runtime.RuntimeHelperMap? helpers = null, NativeAbi abi = NativeAbi.Win64) : IMethodLifter
{
    private readonly Dictionary<string, int> _typeIndex = MemoryResolver.BuildTypeIndex(sym.Model);
    private readonly Runtime.PInvokeStubIndex _pinvokeIndex = new(sym);
    private readonly Lazy<InternalCallSignatures> _internalCallSignatures = new(() => new InternalCallSignatures(sym));

    public bool SupportsParallelLifting => true;

    // A jmp-only thunk (adjustor/ICF stub) hides the real callee: the thunk VA itself has no
    // metadata method, its implementation does. Resolve the chain before deciding a call is
    // native plumbing — otherwise cold-guard elision mistakes managed calls (e.g. a base
    // constructor call in the cold block) for init plumbing and deletes them.
    private bool IsManagedCallTarget(ulong targetVa)
    {
        if (sym.Map.SymbolAt(targetVa) is not null) return true;
        var impl = Runtime.RuntimeHelperAnchors.ResolveImplementation(sym.Registration.Reader, targetVa);
        return impl != targetVa && sym.Map.SymbolAt(impl) is not null;
    }

    public LiftResult Lift(int methodIndex)
    {
        var result = LiftCore(methodIndex, optimisticJoins: true, excluded: null, preferredTypes: null, out var rejected, out var inferredTypes);
        if (!result.Success || rejected is null) return result;
        result = LiftCore(methodIndex, optimisticJoins: true, excluded: rejected, preferredTypes: inferredTypes, out var remaining, out var moreTypes);
        return result.Success && remaining is not null
            ? LiftCore(methodIndex, optimisticJoins: false, excluded: null, preferredTypes: moreTypes ?? inferredTypes, out _, out _)
            : result;
    }

    private LiftResult LiftCore(int methodIndex, bool optimisticJoins,
        IReadOnlySet<RegisterTracker.DeferredJoinSite>? excluded,
        IReadOnlyDictionary<RegisterTracker.DeferredJoinSite, AsmResolver.DotNet.Signatures.TypeSignature>? preferredTypes,
        out HashSet<RegisterTracker.DeferredJoinSite>? rejected,
        out Dictionary<RegisterTracker.DeferredJoinSite, AsmResolver.DotNet.Signatures.TypeSignature>? inferredTypes)
    {
        rejected = null;
        inferredTypes = null;
        ArgumentLocations.Abi = abi;   // per-thread: argument registers, volatile set, struct passing rules
        var md = sym.Metadata;
        var image = stubs.ImageOfType(md.Methods[methodIndex].DeclaringType);
        if (image < 0) return new(methodIndex, false, 0, 0, 0, 0, 0, "no image");
        var stub = stubs.GetModule(image);   // builds the stub module (and its MethodDefinitions) on first use
        var method = stubs.GetMethodDef(methodIndex);
        var va = sym.Map.GetMethodVa(methodIndex);
        var donorSpec = -1;
        if (va == 0 && method is not null && !method.IsAbstract && sym.Map.TryGetGenericDonor(methodIndex, out var donorVa, out var specIdx))
        {
            va = donorVa;
            donorSpec = specIdx;
        }
        if (method is null || va == 0 || method.IsAbstract) return new(methodIndex, false, 0, 0, 0, 0, 0, "no native code");
        var loc = (ulong ip) => new DiagnosticLocation { Rva = ip - sym.Registration.Reader.ImageBase, MethodName = sym.MethodName(methodIndex) };
        // An internal-call declaration has no managed body: the native body is the runtime's resolver wrapper,
        // not source logic. Keep the declaration (StubAssemblyBuilder retains MethodImplOptions.InternalCall).
        if (donorSpec < 0 && (md.Methods[methodIndex].IFlags & 0x1000) != 0)
        {
            stub.MarkLifted(methodIndex);
            sink.Verbose(DiagnosticCategory.Lifting, DiagnosticCodes.LiftCompleted,
                "Internal call declaration", loc(va));
            return new(methodIndex, true, 0, 0, 0, 0, 0, null);
        }
        // A [DllImport] method has no managed body: IL2CPP compiles it to a marshalling stub that caches the resolved
        // function pointer, and the PInvokeArguments it builds are the declaration the source had. Recovering them
        // replaces the lifted marshalling plumbing with the attribute itself, which is both the readable form and the
        // only form in which the declaration is complete (entry point and calling convention are not in metadata).
        // The declaration can only be static: a non-static method with the same shape is a wrapper the stub was
        // inlined into, and it has managed work around the call that `extern` would delete.
        if (donorSpec < 0 && method.IsStatic && method.GenericParameters.Count == 0
            && Runtime.PInvokeStubReader.TryRead(sym.Registration.Reader, va, sym.Describe, out _,
                Runtime.PInvokeStubReader.TailArgumentMask(md, sym.Registration, methodIndex, abi, out var stackArrays),
                stackArrays) is { } import)
        {
            StubAssemblyBuilder.DefinePInvoke(stub.Module, method, import);
            stub.MarkLifted(methodIndex);
            sink.Verbose(DiagnosticCategory.Lifting, DiagnosticCodes.LiftCompleted,
                $"P/Invoke declaration recovered: [DllImport(\"{import.Module}\", EntryPoint = \"{import.EntryPoint}\")]", loc(va));
            return new(methodIndex, true, 0, 0, 0, 0, 0, null);
        }
        try
        {
            var fn = disasm.Disassemble(va);
            var icallScan = helpers is null ? null : InternalCallScan.Scan(fn.Instructions, sym, helpers, _internalCallSignatures.Value);
            var body = new CilMethodBody { InitializeLocals = true };
            var notes = new List<string>();
            if (fn.FailedVa != 0)
            {
                var warnMsg = $"x86/x64 decode failed at RVA 0x{fn.FailedVa - sym.Registration.Reader.ImageBase:X} (offset +0x{fn.FailedVa - fn.StartVa:X}): raw bytes [{fn.FailedBytesHex}]";
                sink.Warn(DiagnosticCategory.Lifting, DiagnosticCodes.DisassemblyFailed, warnMsg, loc(fn.FailedVa));
                notes.Add(warnMsg);
            }
            var ctx = new EmitContext(body.Instructions, stub.Module, stub.Intrinsics)
            {
                Log = notes.Add,
                InfoLog = msg => sink.Debug(DiagnosticCategory.Lifting, DiagnosticCodes.LiftCompleted, msg, loc(va)),
            };
            var f = stub.Module.CorLibTypeFactory;

            var isIteratorMoveNext = IsIteratorMoveNext(method);
            var regs = new RegisterTracker(body, f)
            {
                KeepHomeSlotsEnabled = !isIteratorMoveNext,
                AllowDeferredJoins = optimisticJoins,
                ExcludedDeferredJoins = excluded,
                PreferredJoinTypes = preferredTypes,
            };
            var slots = new StructSlotTable(regs);
            var mem = new MemoryResolver(md, sym.Model, sym.Registration, sym.Names, stubs, stub.Module, _typeIndex, hasTypeObjectField: sym.HasTypeObjectField)
            {
                RecoverStructMemory = abi is NativeAbi.Win64 or NativeAbi.SysV && !isIteratorMoveNext,
                CurrentMethodIndex = methodIndex,
            };
            var ops = new OperandReader(regs, slots, mem, sym, f)
            {
                InternalCallCache = icallScan?.CacheGlobals,
            };
            var writer = new OperandWriter(regs, slots, mem);
            var arith = new InstructionTranslators(regs, ops, writer, f, new ScalarIdioms(regs, ops, writer, f, sym.Registration.Reader, mem));
            var branch = new BranchTranslator(regs, ops, arith);
            writer.OnExprMaterialized = (old, rep) => branch.ReplaceExpr(old, rep);
            var binder = new StructBinder(regs, slots, mem);
            var emitter = new CallEmitter(md, sym.Registration, stubs, stub.Module, mem, regs, slots, binder) { CurrentTypeDef = md.Methods[methodIndex].DeclaringType };
            var helperEmitter = helpers is null ? null : new Runtime.RuntimeHelperEmitter(helpers, stubs, stub.Module, regs, binder, slots, mem);
            Dictionary<ulong, int>? inlinedImports = null;
            HashSet<ulong>? elidedResolvers = null;
            Dictionary<ulong, int> InlinedMap()
            {
                if (inlinedImports is not null) return inlinedImports;
                var map = InlinedImports(fn.Instructions, out var resolvers);
                elidedResolvers = resolvers;
                return inlinedImports = map;
            }
            var calls = new CallDispatcher(sym, emitter, regs, sink, loc, helperEmitter, helpers)
            {
                InConstructor = method.IsConstructor && !method.IsStatic,
                IsIteratorMoveNext = isIteratorMoveNext,
                CurrentMethodIndex = methodIndex,
                InternalCalls = helpers is null ? null : _internalCallSignatures.Value,
                InlinedImport = callVa => InlinedMap().GetValueOrDefault(callVa, -1),
                // The resolver call comes *before* the native call it feeds, so the map has to be built here first:
                // reaching the resolver is what proves this body has an inlined copy whose pointer is now unread.
                ElidedCall = (target, callSite) =>
                {
                    if (target != _pinvokeIndex.ResolverVa()) return false;
                    InlinedMap();
                    return elidedResolvers?.Contains(callSite) == true;
                },
            };
            var shape = MethodShape.Create(md, sym.Registration, stubs, mem, stub.Module, methodIndex, -1);
            var returnReg = Expr.KindOf(shape.ReturnType) == ValueKind.Void || shape.HasReturnBuffer
                ? Register.None
                : MethodShape.IsFloat(shape.ReturnType)
                    ? (abi == NativeAbi.Win32 ? Register.ST0 : Register.XMM0)
                    : Register.RAX;
            var returnRegs = abi == NativeAbi.SysV ? MethodShape.SysVReturnRegs(shape.ReturnType, mem)
                : abi == NativeAbi.Win32 && MethodShape.IsFloat(shape.ReturnType)
                    ? new[] { Register.ST0, Register.XMM0 }
                : abi == NativeAbi.Win32 && !shape.HasReturnBuffer
                    && (Expr.KindOf(shape.ReturnType) == ValueKind.I8 || (Expr.KindOf(shape.ReturnType) == ValueKind.Struct && mem.ValueSize(shape.ReturnType) == 8))
                    ? new[] { Register.RAX, Register.RDX }
                : null;
            var graph = new BlockGraph(fn.Instructions, sym.Registration, helpers is null ? null : helpers.KindOf, returnReg, ins => CallRegisters(ins, stub.Module, mem, icallScan), returnRegs, IsManagedCallTarget,
                elideColdGuards: method.Name != ".ctor",
                preElided: icallScan?.PreElided, preElidedGuards: icallScan?.ElidedGuards ?? 0,
                tryGetUsage: va => sym.TryGetUsage(va, out var usage) ? usage : null,
                typeHierarchyOffset: mem.TypeHierarchyOffset64,
                typeHierarchyDepthOffset: mem.TypeHierarchyDepthOffset64);
            if (abi is NativeAbi.Win64 or NativeAbi.SysV)
            {
                writer.ArrayCursors = new(graph, regs, mem);
                regs.UnliftedDefinitionMatches = (block, register, expected) => UnliftedMarkerReload.Matches(
                    graph.Instructions, graph.Elided, block, register, expected,
                    va => sym.TryGetUsage(va, out var usage) ? usage : null,
                    usage => OperandReader.UsageValue(sym, f, usage));
            }
            var entry = new EntryState(method, shape, regs, mem);
            var returns = new ReturnEmitter(shape, regs, entry, mem);
            var loads = new LoadMaterializer(graph, regs, branch);
            regs.Slots = slots;
            regs.Mem = mem;
            mem.OnFieldStored = (val, fieldExpr) => { regs.ReplaceStructurallyEqual(val, fieldExpr); branch.ReplaceStructurallyEqual(val, fieldExpr); arith.ReplaceLastResult(val, fieldExpr); };
            Func<ulong, Runtime.RuntimeHelperKind>? helperKind = helpers is null ? null : helpers.KindOf;
            var inlineJoinBlocks = ComputeInlineJoinBlocks(graph, helperKind, sym.Registration, target =>
            {
                if (sym.Map.SymbolAt(target) is not { MethodSpecIndex: >= 0 } symbol
                    || (uint)symbol.MethodIndex >= (uint)md.Methods.Length) return null;
                var targetShape = MethodShape.Create(md, sym.Registration, stubs, mem, stub.Module,
                    symbol.MethodIndex, symbol.MethodSpecIndex);
                return (symbol.MethodIndex, ArgumentLocations.IntRegister(targetShape.FirstParameterPosition + targetShape.Parameters.Count));
            });
            var knownZeroOnEntry = new Dictionary<NativeBlock, Register>();
            Func<Registration.MetadataUsage, TypeSignature?> resolveTypeSig = usage =>
                usage.Kind == Registration.MetadataUsageKind.TypeInfo
                    ? stubs.ToSig(stub.Module, usage.Index)
                    : null;
            var blocks = new BlockLifter(graph, regs, arith, branch, calls, returns, b => IsInitPath(graph, b), loads, helperKind, inlineJoinBlocks, knownZeroOnEntry, resolveTypeSig);

            for (var n = 0; n < graph.Blocks.Count; n++)
            {
                var b = graph.Blocks[n];
                if (b.IsPadding || inlineJoinBlocks.Contains(b)) continue;   // unreachable padding or inlined into every predecessor
                b.Label.Instruction = body.Instructions.Add(CilOpCodes.Nop);
                regs.EnterBlock(b, isEntry: n == 0);
                if (knownZeroOnEntry.TryGetValue(b, out var zr) && regs.TryGet(zr, out var cur))
                {
                    if (cur.Kind is ValueKind.I4 or ValueKind.I8)
                        regs.Set(zr, new ConstExpr(0, cur.Kind));
                    else if (cur.Kind == ValueKind.Ref && returnReg == Register.RAX && zr.IsGPR64()
                        && zr.GetFullRegister() == returnReg && Expr.KindOf(shape.ReturnType) is ValueKind.I4 or ValueKind.I8
                        && graph.LastLive(b) == b.Start && graph.Instructions[b.Start] is { FlowControl: FlowControl.UnconditionalBranch } jump
                        && graph.BlockAt(jump.NearBranchTarget) is { } epilogue && !epilogue.Def.Contains(returnReg)
                        && graph.LastLive(epilogue) is >= 0 and var lastIndex
                        && graph.Instructions[lastIndex].FlowControl == FlowControl.Return)
                        regs.Set(zr, new ConstExpr(0, ValueKind.I8));
                }
                if (n == 0) entry.Initialize();
                if (b.IsTrap) { body.Instructions.Add(CilOpCodes.Ldnull); body.Instructions.Add(CilOpCodes.Throw); continue; }
                blocks.Lift(ctx, b, n + 1 < graph.Blocks.Count ? graph.Blocks[n + 1] : null);
            }
            var last = body.Instructions[^1].OpCode.Code;
            if (last is not (CilCode.Ret or CilCode.Throw or CilCode.Br))
            {
                sink.Debug(DiagnosticCategory.Lifting, DiagnosticCodes.UnliftedReturn,
                    "Control reaches the end of the lifted body. A default return was emitted.", loc(va));
                returns.EmitDefault(ctx);
            }

            ConstantArithmeticFolder.Apply(body);
            body.Instructions.OptimizeMacros();
            if (donorSpec >= 0)
            {
                GenericBodyReparameterizer.Apply(body, stub.Module, sym.Registration, stubs, donorSpec, method);
                if (sym.Map.UsesSignatureDependentDonor(methodIndex)
                    && (HasUnboundGenericParameter(body, method) || HasDelegateConstruction(body, stub.Module)))
                {
                    // The reparameterized body references a generic parameter the definition
                    // does not declare, or constructs a delegate whose captured method group
                    // no longer matches after reparameterization; printing either would not
                    // compile. Fall back to the placeholder body instead.
                    StubAssemblyBuilder.SetPlaceholderBody(method);
                    // Verbose, not Warn: rejection is the expected fallback for donors that do
                    // not generalize; the placeholder comment in the printed body is the signal.
                    sink.Verbose(DiagnosticCategory.Lifting, DiagnosticCodes.LiftFailed,
                        "Generic donor body rejected: unbound generic parameter after reparameterization", loc(va));
                    return new LiftResult(methodIndex, false, fn.Instructions.Count, 0, 0, 0, 0,
                        "unbound generic parameter in donor body");
                }
            }
            else if (method.GenericParameters.Count > 0)
                GenericBodyReparameterizer.ApplyShared(body, method.GenericParameters);   // shared body, own code pointer: still compiled against object
            var repaired = LiftedBodyRepair.AnchorDanglingLabels(body);
            if (repaired > 0)
            {
                // Anchoring appends code at the end of the body, which can push a
                // short-form branch target out of range: widen all short branches.
                body.Instructions.ExpandMacros();
                var fixMsg = $"lifted body had {repaired} dangling branch target(s); anchored to throw";
                sink.Warn(DiagnosticCategory.Lifting, DiagnosticCodes.LiftFailed, fixMsg, loc(va));
                notes.Add(fixMsg);
            }
            LiftedBodyRepair.DropByRefConversionOperandAddresses(body);
            method.CilMethodBody = body;
            stub.MarkLifted(methodIndex);
            var result = new LiftResult(methodIndex, true, fn.Instructions.Count, body.Instructions.Count,
                blocks.Unsupported, calls.Unresolved, graph.ElidedGuards + branch.ElidedChecks + calls.Elided, null) { Notes = notes, LoadsMaterialized = loads.Materialized };
            sink.Verbose(DiagnosticCategory.Lifting, DiagnosticCodes.LiftCompleted,
                $"{result.NativeInstructions} native -> {result.CilInstructions} CIL, {result.NativeFallbacks} unsupported, " +
                $"{result.UnresolvedCalls} unresolved calls, {result.ElidedRuntimeChecks} runtime checks elided.", loc(va));
            if (optimisticJoins && !regs.ValidateDeferredJoins())
            {
                rejected = [];
                inferredTypes = [];
                regs.ValidateDeferredJoins(ctx.InfoLog, rejected, inferredTypes);
                if (inferredTypes.Count == 0) inferredTypes = null;
            }
            return result;
        }
        catch (Exception ex)
        {
            StubAssemblyBuilder.SetPlaceholderBody(method);
            sink.Warn(DiagnosticCategory.Lifting, DiagnosticCodes.LiftFailed, $"Lifting failed: {ex.Message}", loc(va), ex);
            return new(methodIndex, false, 0, 0, 0, 0, 0, ex.Message);
        }
    }

    /// <summary>
    /// True when a reparameterized donor body references a generic parameter beyond the
    /// definition's declared parameters (which would print as an unbound generic name).
    /// Walks locals and instruction operands through signatures and member references,
    /// stopping at type definitions.
    /// </summary>
    private static bool HasUnboundGenericParameter(CilMethodBody body, MethodDefinition method)
    {
        var typeParams = (method.DeclaringType as TypeDefinition)?.GenericParameters.Count ?? 0;
        var methodParams = method.GenericParameters.Count;
        var seen = new HashSet<object>(ReferenceEqualityComparer.Instance);

        bool Check(object? node)
        {
            switch (node)
            {
                case null:
                    return false;
                case GenericParameterSignature gp:
                    // Donor bodies can carry the other kind's parameters (e.g. a lambda on a
                    // generic type whose body references the outer method's parameter index);
                    // the printer resolves those by index across both lists. Only an index
                    // beyond the combined declared parameters is truly unbound.
                    return gp.Index >= typeParams + methodParams;
                case CilLocalVariable local:
                    return Check(local.VariableType);
                case TypeSignature sig:
                    if (!seen.Add(sig)) return false;
                    return sig switch
                    {
                        GenericInstanceTypeSignature gi => Check(gi.GenericType) || gi.TypeArguments.Any(Check),
                        ByReferenceTypeSignature br => Check(br.BaseType),
                        SzArrayTypeSignature sa => Check(sa.BaseType),
                        ArrayTypeSignature ar => Check(ar.BaseType),
                        PointerTypeSignature pt => Check(pt.BaseType),
                        PinnedTypeSignature pin => Check(pin.BaseType),
                        _ => false,
                    };
                case MemberReference mr:
                    if (!seen.Add(mr)) return false;
                    return Check(mr.DeclaringType) || Check(mr.Signature);
                case MethodSpecification ms:
                    return Check(ms.Method) || ms.Signature is { } msig && msig.TypeArguments.Any(Check);
                case MethodDefinition md:
                    return !seen.Add(md) ? false : Check(md.Signature);
                case FieldDefinition fd:
                    return !seen.Add(fd) ? false : Check(fd.Signature);
                case MethodSignature ms2:
                    return Check(ms2.ReturnType) || ms2.ParameterTypes.Any(Check);
                case FieldSignature fs:
                    return Check(fs.FieldType);
                case TypeSpecification ts:
                    return Check(ts.Signature);
                default:
                    return false;
            }
        }

        if (body.LocalVariables.Any(v => Check(v.VariableType))) return true;
        foreach (var ins in body.Instructions)
            if (Check(ins.Operand)) return true;
        return false;
    }

    /// <summary>True when a donor body constructs a delegate — after reparameterization the
    /// captured method group's signature may no longer match the delegate's Invoke, which
    /// prints as a compile error rather than a faithful body.</summary>
    private static bool HasDelegateConstruction(CilMethodBody body, ModuleDefinition module) =>
        body.Instructions.Any(ins => ins.Operand switch
        {
            MemberReference mr => IsDelegateCtor(mr, module),
            MethodSpecification { Method: MemberReference mr } => IsDelegateCtor(mr, module),
            _ => false,
        });

    private static bool IsDelegateCtor(MemberReference mr, ModuleDefinition module)
    {
        if ((mr.Name?.ToString() ?? "") != ".ctor") return false;
        var fullName = mr.DeclaringType?.FullName;
        if (fullName is null) return false;
        var defName = fullName.Split('<')[0];
        var def = module.TopLevelTypes.FirstOrDefault(t => t.FullName == defName) ?? FindNestedType(module.TopLevelTypes, defName);
        return def?.BaseType?.FullName == "System.MulticastDelegate";
    }

    private static TypeDefinition? FindNestedType(IEnumerable<TypeDefinition> types, string fullName)
    {
        foreach (var type in types)
        {
            if (type.FullName == fullName) return type;
            if (FindNestedType(type.NestedTypes, fullName) is { } nested) return nested;
        }
        return null;
    }

    /// <summary>
    /// The P/Invoke declarations whose marshalling stub the compiler inlined into the body at <paramref name="va"/>,
    /// keyed by the address of the native call that ends each inlined copy.
    /// </summary>
    private Dictionary<ulong, int> InlinedImports(IReadOnlyList<Instruction> instructions, out HashSet<ulong> resolversToElide)
    {
        var map = new Dictionary<ulong, int>();
        var resolvers = new HashSet<ulong>();
        var complete = true;
        foreach (var site in Runtime.PInvokeStubReader.FindInlined(sym.Registration.Reader, instructions, sym.Describe))
        {
            if (site.ResolverVa != _pinvokeIndex.ResolverVa()) continue;
            if (_pinvokeIndex.Find(site.Import.Module, site.Import.EntryPoint) is >= 0 and var method)
            {
                map[site.CallVa] = method;
                resolvers.Add(site.ResolverSite);
            }
            else complete = false;   // that copy still calls through the pointer, so the resolver call is live
        }
        resolversToElide = complete ? resolvers : [];
        return map;
    }

    private static Register[] AllCallArgs => ArgumentLocations.AllArgRegisters(ArgumentLocations.Abi);

    private Register[] CallRegisters(in Instruction ins, AsmResolver.DotNet.ModuleDefinition module, MemoryResolver mem, InternalCallScan? icallScan)
    {
        if (ins.Op0Kind is not (OpKind.NearBranch64 or OpKind.NearBranch32))
        {
            if (abi == NativeAbi.Win64 && icallScan is not null && icallScan.CacheCalls.TryGetValue(ins.IP, out var methodIndex)
                && InternalCallSignatures.IsInternalCall(sym.Metadata.Methods[methodIndex]))
                return WindowsCallRegisters(MethodShape.Create(sym.Metadata, sym.Registration, stubs, mem, module, methodIndex, -1), mem, hasMethodInfo: false);
            return AllCallArgs;
        }
        var target = ins.NearBranchTarget;
        if (sym.Map.SymbolAt(target) is { } s)
        {
            var mi = s.MethodIndex < 0 && s.MethodSpecIndex >= 0 && s.MethodSpecIndex < sym.Registration.MethodSpecs.Count
                ? sym.Registration.MethodSpecs[s.MethodSpecIndex].MethodDefinitionIndex : s.MethodIndex;
            if ((uint)mi < (uint)sym.Metadata.Methods.Length)
            {
                var sh = MethodShape.Create(sym.Metadata, sym.Registration, stubs, mem, module, mi, s.MethodSpecIndex);
                if (abi == NativeAbi.SysV)
                {
                    ArgumentLocations.Layout(sh.FloatLayout(mem), sh.SysVLayout(mem));
                    var total = sh.FirstParameterPosition + sh.Parameters.Count + 1;
                    var regs = new List<Register>();
                    for (var p = 0; p < total; p++)
                        foreach (var sl in ArgumentLocations.LocateAll(p))
                            if (sl.Reg != Register.None) regs.Add(sl.Reg);
                    return [.. regs];
                }
                return WindowsCallRegisters(sh, mem, hasMethodInfo: true);
            }
        }
        if (helpers is not null)
        {
            if (helpers.InterfaceTailArity(target) is >= 0 and var arity)
                return arity == 0 ? [Register.RCX, Register.RDX, Register.R8] : [Register.RCX, Register.RDX, Register.R8, Register.R9];
            switch (helpers.KindOf(target))
            {
                case Runtime.RuntimeHelperKind.Win64StackProbe:
                    return [Register.RAX];
                case Runtime.RuntimeHelperKind.MetadataInit or Runtime.RuntimeHelperKind.ClassInit or Runtime.RuntimeHelperKind.ObjectNew or Runtime.RuntimeHelperKind.ResolveInternalCall
                    or Runtime.RuntimeHelperKind.Raise or Runtime.RuntimeHelperKind.ThrowHelper or Runtime.RuntimeHelperKind.ExceptionFactory
                    or Runtime.RuntimeHelperKind.ScopeCleanup:
                    return [ArgumentLocations.IntArg(0)];
                case Runtime.RuntimeHelperKind.WriteBarrier or Runtime.RuntimeHelperKind.ArrayNew
                    or Runtime.RuntimeHelperKind.Box or Runtime.RuntimeHelperKind.Cast
                    or Runtime.RuntimeHelperKind.IsInst or Runtime.RuntimeHelperKind.ArrayStoreCheck
                    or Runtime.RuntimeHelperKind.ArrayElementAddress or Runtime.RuntimeHelperKind.MemZeroThunk:
                    return [ArgumentLocations.IntArg(0), ArgumentLocations.IntArg(1)];
                case Runtime.RuntimeHelperKind.Unbox or Runtime.RuntimeHelperKind.InterfaceLookup or Runtime.RuntimeHelperKind.ArrayElementCopy
                    or Runtime.RuntimeHelperKind.ReferenceCompareExchange or Runtime.RuntimeHelperKind.MemZero:
                    return [ArgumentLocations.IntArg(0), ArgumentLocations.IntArg(1), ArgumentLocations.IntArg(2)];
                case Runtime.RuntimeHelperKind.ArrayElementStore or Runtime.RuntimeHelperKind.ArrayElementStoreByte
                    or Runtime.RuntimeHelperKind.Array2DElementLoad:
                    return abi == NativeAbi.Win32 ? [Register.RCX] : [ArgumentLocations.IntArg(0), ArgumentLocations.IntArg(1), ArgumentLocations.IntArg(2)];
                case Runtime.RuntimeHelperKind.Array2DElementStore:
                    return [ArgumentLocations.IntArg(0), ArgumentLocations.IntArg(1), ArgumentLocations.IntArg(2), ArgumentLocations.IntArg(3)];
            }
            if (helpers.ExportNames.TryGetValue(target, out var name) && Runtime.CrtMath.ArgCount(name) is > 0 and var n)
            {
                if (name == "__dtol3") return [Register.XMM0];
                if (abi == NativeAbi.Win32 && helpers.Win32MathAbis.TryGetValue(target, out var mAbi))
                {
                    return mAbi switch
                    {
                        Runtime.Win32MathAbi.XmmToXmm => n == 1 ? [Register.XMM0] : [Register.XMM0, Register.XMM1],
                        Runtime.Win32MathAbi.X87ToSt0 => n == 1 ? [Register.ST0] : [Register.ST0, Register.ST1],
                        _ => [],
                    };
                }
                return name is "modf" or "modff"
                    ? [Register.XMM0, ArgumentLocations.IntArg(abi == NativeAbi.SysV ? 0 : 1)]
                    : n == 1 ? [Register.XMM0] : [Register.XMM0, Register.XMM1];
            }
            if (abi == NativeAbi.Win64 && helpers.KindOf(target) == Runtime.RuntimeHelperKind.Unknown
                && !helpers.ExportNames.ContainsKey(target)
                && helpers.ProvenIncomingArgumentRegisters(target) is { } provenArgRegisters)
                return provenArgRegisters;
        }
        return AllCallArgs;
    }

    private static Register[] WindowsCallRegisters(MethodShape shape, MemoryResolver mem, bool hasMethodInfo)
    {
        var regs = new List<Register>();
        for (var position = 0; position < shape.FirstParameterPosition; position++)
            if (ArgumentLocations.IntRegister(position) is var reg && reg != Register.None) regs.Add(reg);
        for (var index = 0; index < shape.Parameters.Count; index++)
        {
            var parameter = shape.Parameters[index];
            var position = shape.FirstParameterPosition + index;
            var isFloat = parameter is not AsmResolver.DotNet.Signatures.ByReferenceTypeSignature
                && !MethodShape.PassedByPointer(parameter, mem) && MethodShape.IsFloat(parameter);
            var reg = isFloat ? ArgumentLocations.FloatRegister(position) : ArgumentLocations.IntRegister(position);
            if (reg != Register.None) regs.Add(reg);
        }
        if (hasMethodInfo && ArgumentLocations.IntRegister(shape.FirstParameterPosition + shape.Parameters.Count) is var methodInfo
            && methodInfo != Register.None) regs.Add(methodInfo);
        return [.. regs];
    }

    /// <summary>
    /// The <c>MoveNext</c> of a compiler-generated iterator. Obfuscated builds strip the angle brackets from the
    /// state field name, so only the <c>1__state</c> suffix is matched.
    /// </summary>
    private static bool IsIteratorMoveNext(MethodDefinition method)
    {
        if (method.Name?.Value != "MoveNext" || method.DeclaringType is not { } type) return false;
        return type.Fields.Any(f => f.Name?.Value is { } name && name.Contains("1__state", StringComparison.Ordinal));
    }

    /// <summary>Short block whose only call goes to a non-metadata helper (class init / metadata init).</summary>
    private bool IsInitPath(BlockGraph graph, NativeBlock b)
    {
        var live = Enumerable.Range(b.Start, b.End - b.Start).Where(i => !graph.Elided.Contains(i)).Select(i => graph.Instructions[i]).ToList();
        var calls = live.Where(i => i.FlowControl == FlowControl.Call).ToList();
        return live.Count <= 6 && calls.Count > 0 && calls.All(c => sym.Map.SymbolAt(c.NearBranchTarget) is null);
    }

    /// <summary>
    /// Small non-loop join blocks that consume a stack-allocated struct (<c>lea reg, [rsp/rbp+disp]</c>) filled
    /// independently in each predecessor branch: inlining them preserves pending struct stack slots across the join.
    /// Blocks targeted by a conditional branch are never inlined: that edge is emitted as <c>brtrue label</c> and the
    /// inlined copy leaves the label unanchored.
    /// </summary>
    private static HashSet<NativeBlock> ComputeInlineJoinBlocks(BlockGraph graph, Func<ulong, Runtime.RuntimeHelperKind>? helperKind,
        Il2CppRegistration registration, Func<ulong, (int Definition, Register Register)?> directMethodInfo)
    {
        var result = new HashSet<NativeBlock>();
        var jumpTableTargets = new HashSet<ulong>();
        foreach (var jt in graph.JumpTables.Values)
            foreach (var targetVa in jt.Targets)
                jumpTableTargets.Add(targetVa);

        for (var i = 1; i < graph.Blocks.Count; i++)
        {
            var b = graph.Blocks[i];
            if (b.IsTrap || b.IsPadding || b.Predecessors.Count < 2) continue;
            if (b.Successors.Contains(b) || jumpTableTargets.Contains(b.Va) || graph.HasIncomingStoresToSameScalarSlot(b)) continue;
            // A join with separately computed floating-point values needs one shared continuation and its phi
            // stores. Duplicating it would save only the first copy's downstream stack state.
            if (b.LiveIn.Any(r => r.IsXMM() && b.Predecessors.Count(p => p.Def.Contains(r)) > 1)) continue;

            var hasEntryObjectNew = false;
            for (var k = b.Start; k < b.End; k++)
            {
                if (graph.Elided.Contains(k)) continue;
                var firstIns = graph.Instructions[k];
                if (firstIns.FlowControl == FlowControl.Call
                    && firstIns.Op0Kind is OpKind.NearBranch32 or OpKind.NearBranch64
                    && helperKind?.Invoke(firstIns.NearBranchTarget) == Runtime.RuntimeHelperKind.ObjectNew)
                    hasEntryObjectNew = true;
                break;
            }
            var maxLen = hasEntryObjectNew ? 35 : 25;
            if (b.End - b.Start > maxLen) continue;

            var hasStackLea = false;
            var hasZeroOffsetDeref = false;
            for (var k = b.Start; k < b.End; k++)
            {
                if (graph.Elided.Contains(k)) continue;
                var ins = graph.Instructions[k];
                if (ins.Mnemonic == Mnemonic.Lea && ins.MemoryIndex == Register.None
                    && ins.MemoryBase is Register.RSP or Register.ESP or Register.RBP or Register.EBP)
                {
                    hasStackLea = true;
                    break;
                }
                if (b.End - b.Start <= 15 && b.Successors.Count == 0
                    && (ins.Op0Kind == OpKind.Memory || ins.Op1Kind == OpKind.Memory)
                    && ins.MemoryIndex == Register.None && ins.MemoryDisplacement64 == 0
                    && ins.MemoryBase is not (Register.None or Register.RSP or Register.ESP or Register.RBP or Register.EBP)
                    && b.LiveIn.Contains(BlockGraph.Normalize(ins.MemoryBase)))
                {
                    hasZeroOffsetDeref = true;
                }
            }
            if (!hasStackLea && !hasZeroOffsetDeref && !hasEntryObjectNew
                && !HasDistinctMethodInfoInputs(graph, b, registration.MetadataUsages,
                    spec => (uint)spec < (uint)registration.MethodSpecs.Count ? registration.MethodSpecs[spec].MethodDefinitionIndex : -1,
                    directMethodInfo)) continue;

            var safePreds = true;
            foreach (var p in b.Predecessors)
            {
                if (p.IsTrap || p.IsPadding) { safePreds = false; break; }
                var lastIdx = graph.LastLive(p);
                if (lastIdx < 0) { safePreds = false; break; }
                var last = graph.Instructions[lastIdx];
                if (last.FlowControl is FlowControl.Return or FlowControl.Interrupt or FlowControl.IndirectBranch) { safePreds = false; break; }
                if (last.FlowControl == FlowControl.ConditionalBranch && last.NearBranchTarget == b.Va) { safePreds = false; break; }
                if (last.FlowControl == FlowControl.UnconditionalBranch && last.NearBranchTarget != b.Va) { safePreds = false; break; }
            }
            if (safePreds) result.Add(b);
        }

        // A conditional branch that targets a join block emits `brtrue` to that block's label, but inlined blocks are
        // skipped in the main loop and therefore never anchor it. Excluding every conditional-branch target keeps
        // those edges anchored (the block is lifted normally and each predecessor branches to it).
        var conditionalTargets = new HashSet<ulong>();
        foreach (var b in graph.Blocks)
        {
            for (var k = b.Start; k < b.End; k++)
            {
                if (graph.Elided.Contains(k)) continue;
                var ins = graph.Instructions[k];
                if (ins.FlowControl == FlowControl.ConditionalBranch && ins.Op0Kind is OpKind.NearBranch32 or OpKind.NearBranch64)
                    conditionalTargets.Add(ins.NearBranchTarget);
            }
        }
        result.RemoveWhere(b => conditionalTargets.Contains(b.Va));

        // Prevent chained inlining of join blocks so depth stays bounded cleanly at 1.
        result.RemoveWhere(b => b.Predecessors.Any(result.Contains));
        return result;
    }

    internal static bool HasDistinctMethodInfoInputs(BlockGraph graph, NativeBlock join,
        IReadOnlyDictionary<ulong, MetadataUsage> usages, Func<int, int> definitionOf,
        Func<ulong, (int Definition, Register Register)?>? directMethodInfo = null)
    {
        if (ArgumentLocations.Abi != NativeAbi.Win64 || join.Predecessors.Count < 2) return false;
        var overwritten = new HashSet<Register>();
        var source = Register.None;
        var callDefinition = -1;
        for (var index = join.Start; index < join.End; index++)
        {
            if (graph.Elided.Contains(index)) continue;
            var ins = graph.Instructions[index];
            if (ins is { FlowControl: FlowControl.Call, Op0Kind: OpKind.NearBranch64 }
                && IsTerminalCallJoin(graph, join, index)
                && directMethodInfo?.Invoke(ins.NearBranchTarget) is { Definition: >= 0, Register: not Register.None } call)
            {
                source = call.Register;
                callDefinition = call.Definition;
                break;
            }
            if (ins.Mnemonic != Mnemonic.Mov) return false;
            if (ins.Op0Kind == OpKind.Register && ins.Op0Register.IsGPR())
            {
                var destination = BlockGraph.Normalize(ins.Op0Register);
                if (destination == Register.RSP) return false;
                overwritten.Add(destination);
                continue;
            }
            if (ins.Op0Kind != OpKind.Memory || ins.MemoryBase != Register.RSP || ins.MemoryIndex != Register.None
                || ins.MemoryDisplacement64 < 0x20 || ins.MemoryDisplacement64 % 8 != 0
                || ins.Op1Kind != OpKind.Register || !ins.Op1Register.IsGPR64()) return false;
            source = ins.Op1Register;
            break;
        }
        if (source == Register.None || overwritten.Contains(source) || !join.LiveIn.Contains(source)) return false;

        var firstSpec = -1;
        var definition = callDefinition;
        var distinct = false;
        foreach (var predecessor in join.Predecessors)
        {
            if (callDefinition < 0 && predecessor.Start >= join.Start) return false;
            var index = graph.LastLive(predecessor);
            if (index < 0) return false;
            var last = graph.Instructions[index];
            if (last.FlowControl == FlowControl.UnconditionalBranch)
            {
                do { index--; } while (index >= predecessor.Start && graph.Elided.Contains(index));
                if (index < predecessor.Start) return false;
                last = graph.Instructions[index];
            }
            if (last.Mnemonic != Mnemonic.Mov || last.Op0Kind != OpKind.Register || last.Op0Register != source
                || last.Op1Kind != OpKind.Memory || !last.IsIPRelativeMemoryOperand
                || !usages.TryGetValue(last.IPRelativeMemoryAddress, out var usage) || usage.Kind != MetadataUsageKind.MethodRef
                || definitionOf(usage.Index) is not (>= 0 and var owner)) return false;
            if (definition >= 0 && definition != owner) return false;
            if (firstSpec < 0) { firstSpec = usage.Index; definition = owner; }
            else distinct |= firstSpec != usage.Index;
        }
        return distinct;
    }

    private static bool IsTerminalCallJoin(BlockGraph graph, NativeBlock join, int callIndex)
    {
        var start = callIndex + 1;
        var end = join.End;
        if (join.Successors.Count == 1 && start == end
            && join.Successors[0] is { IsTrap: false, IsPadding: false } epilogue
            && epilogue.Va == graph.Instructions[callIndex].NextIP && epilogue.Successors.Count == 0)
        {
            start = epilogue.Start;
            end = epilogue.End;
        }
        else if (join.Successors.Count != 0) return false;

        if (end - start is <= 0 or > 12 || graph.Instructions[end - 1].Code != Code.Retnq) return false;
        for (var index = start; index < end - 1; index++)
        {
            var ins = graph.Instructions[index];
            if (ins.Mnemonic == Mnemonic.Nop) continue;
            if (ins is { Code: Code.Pop_r64 } && CalleeSaveElision.Registers.Contains(ins.Op0Register)) continue;
            if (ins is { MemoryBase: Register.RSP, SegmentPrefix: Register.None }
                && CalleeSaveElision.TryMatch(ins, out _, out var isStore) && !isStore) continue;
            if (ins is { Mnemonic: Mnemonic.Add, Op0Register: Register.RSP,
                    Op1Kind: OpKind.Immediate8to64 or OpKind.Immediate32to64 }
                && unchecked((long)ins.GetImmediate(1)) is > 0 and var adjustment && adjustment % 8 == 0) continue;
            return false;
        }
        return true;
    }
}
