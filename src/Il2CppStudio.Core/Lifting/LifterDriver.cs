using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Iced.Intel;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Evidence;
using Il2CppStudio.Core.Disassembly;
using Il2CppStudio.Core.Provenance;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Core.Lifting;

public sealed record LiftResult(int MethodIndex, bool Success, int NativeInstructions, int CilInstructions,
    int NativeFallbacks, int UnresolvedCalls, int ElidedRuntimeChecks, string? Error)
{
    /// <summary>Conversion / fallback notes collected during emission (written to the per-assembly error log).</summary>
    public IReadOnlyList<string> Notes { get; init; } = [];

    /// <summary>Known-alias canonicalisation notes for this method's emitted calls,
    /// printed as comments in the reconstructed C#.</summary>
    public IReadOnlyList<string> AliasNotes { get; init; } = [];
    public int LoadsMaterialized { get; init; }

    /// <summary>
    /// Per-method provenance ledger: every native instruction classified as reconstructed,
    /// boilerplate-elided under a named proof rule, inlined-callee, unresolved with evidence,
    /// or explicitly unaccounted. Identity is filled in by the census builder, which knows the
    /// assembly/type/signature; lifters book the accounting only.
    /// </summary>
    public MethodLedger? Ledger { get; init; }
}

/// <summary>
/// Lifts one method: disassembles it with exact .pdata bounds, builds the block graph, wires the per-method
/// components (registers, operands, translators, calls, entry/return) and emits one CIL block per native block.
/// </summary>
public sealed class LifterDriver(NativeSymbolizer sym, StubAssemblyBuilder stubs, X64Disassembler disasm, IDiagnosticSink sink,
    Runtime.RuntimeHelperMap? helpers = null, NativeAbi abi = NativeAbi.Win64,
    Func<uint, Binary.X64ExceptionInfo?>? exceptionInfo = null) : IMethodLifter
{
    private readonly Dictionary<string, int> _typeIndex = MemoryResolver.BuildTypeIndex(sym.Model);
    private readonly Runtime.PInvokeStubIndex _pinvokeIndex = new(sym);
    private readonly Lazy<InternalCallSignatures> _internalCallSignatures = new(() => new InternalCallSignatures(sym));

    public bool SupportsParallelLifting => true;

    /// <summary>
    /// Per-method lift budget in native instructions. A body past the budget is
    /// declined as visible residue (stub + <c>LiftBudgetExceeded</c> ledger entry
    /// accounting every instruction) instead of letting expression blowup in one
    /// huge method exhaust memory for the whole run. Override with
    /// <c>IL2CPPSTUDIO_LIFT_BUDGET</c> (0 disables the guard). The default sits
    /// far above ordinary managed methods; only unrolled/generated mega-bodies
    /// decline, and they decline visibly, never silently.
    /// </summary>
    public static int LiftBudgetInstructions { get; set; } =
        EnvSwitches.GetInt(EnvSwitches.LiftBudget, 8192);

    /// <summary>
    /// Per-method allocated-bytes budget, checked between blocks: expression
    /// blowup in a body under the instruction budget still declines visibly
    /// instead of exhausting memory. <c>IL2CPPSTUDIO_LIFT_BUDGET_BYTES</c>
    /// overrides; 0 disables.
    /// </summary>
    public static long LiftBudgetBytes { get; set; } =
        EnvSwitches.GetLong(EnvSwitches.LiftBudgetBytes, 512L * 1024 * 1024);


    // A jmp-only thunk (adjustor/ICF stub) hides the real callee: the thunk VA itself has no
    // metadata method, its implementation does. Resolve the chain before deciding a call is
    // native plumbing — otherwise cold-guard elision mistakes managed calls (e.g. a base
    // constructor call in the cold block) for init plumbing and deletes them.
    /// <summary>Native instruction count and unread bytes for declaration bodies that are accounted but not lifted; zero when unreadable.</summary>
    private (int Count, int UnreadBytes) NativeInstructionCount(ulong va)
    {
        try
        {
            var fn = disasm.Disassemble(va);
            return (fn.Instructions.Count, fn.UnreadBytes);
        }
        catch { return (0, 0); }
    }

    private bool IsManagedCallTarget(ulong targetVa)
    {
        if (sym.Map.SymbolAt(targetVa) is not null) return true;
        var impl = Runtime.RuntimeHelperAnchors.ResolveImplementation(sym.Registration.Reader, targetVa);
        return impl != targetVa && sym.Map.SymbolAt(impl) is not null;
    }

    private readonly object _warmupGate = new();
    private bool _warmedUp;

    public LiftResult Lift(int methodIndex)
    {
        // Build the whole-image indexes before any per-method allocation
        // budget starts: whichever method happened to trigger the lazy
        // build was charged hundreds of MiB for scanning every stub in
        // the image and declined as a budget stub, nondeterministically
        // under parallel lifting. Index construction is workspace work,
        // not this method's expression blowup.
        if (!_warmedUp)
            lock (_warmupGate)
            {
                if (!_warmedUp)
                {
                    _pinvokeIndex.ResolverVa();
                    _ = _internalCallSignatures.Value;
                    _warmedUp = true;
                }
            }
        // Optimistic deferred joins with accumulating exclusions: each
        // retry excludes only the sites validation rejected, so proven
        // tentative recoveries elsewhere in the body survive. Dropping
        // to a non-optimistic lift after two attempts lost every
        // validated recovery in a body with two rounds of conflicts.
        // Bounded; a body still conflicting after the bound falls back
        // to the non-optimistic lift, which makes no tentative claim.
        HashSet<RegisterTracker.DeferredJoinSite>? excluded = null;
        Dictionary<RegisterTracker.DeferredJoinSite, AsmResolver.DotNet.Signatures.TypeSignature>? preferred = null;
        for (var attempt = 0; attempt < 4; attempt++)
        {
            var result = LiftCore(methodIndex, optimisticJoins: true, excluded, preferred,
                out var rejected, out var inferredTypes);
            if (!result.Success || rejected is null) return result;
            excluded ??= [];
            var added = false;
            foreach (var site in rejected) added |= excluded.Add(site);
            if (inferredTypes is not null)
            {
                preferred ??= [];
                foreach (var (site, type) in inferredTypes) preferred[site] = type;
            }
            if (!added) break;
        }
        return LiftCore(methodIndex, optimisticJoins: false, excluded: null, preferred, out _, out _);
    }

    private LiftResult LiftCore(int methodIndex, bool optimisticJoins,
        IReadOnlySet<RegisterTracker.DeferredJoinSite>? excluded,
        IReadOnlyDictionary<RegisterTracker.DeferredJoinSite, AsmResolver.DotNet.Signatures.TypeSignature>? preferredTypes,
        out HashSet<RegisterTracker.DeferredJoinSite>? rejected,
        out Dictionary<RegisterTracker.DeferredJoinSite, AsmResolver.DotNet.Signatures.TypeSignature>? inferredTypes)
    {
        rejected = null;
        inferredTypes = null;
        using var _abiScope = ArgumentLocations.Push(abi);   // per-thread: argument registers, volatile set, struct passing rules
        var md = sym.Metadata;
        var image = stubs.ImageOfType(md.Methods[methodIndex].DeclaringType);
        if (image < 0) return new(methodIndex, false, 0, 0, 0, 0, 0, "no image")
            { Ledger = LedgerBuilder.Unlifted(null, 0, LedgerReasonCodes.NoNativeCode, "the declaring type belongs to no image") };
        var stub = stubs.GetModule(image);   // builds the stub module (and its MethodDefinitions) on first use
        var method = stubs.GetMethodDef(methodIndex);
        var va = sym.Map.GetMethodVa(methodIndex);
        var donorSpec = -1;
        if (va == 0 && method is not null && !method.IsAbstract && sym.Map.TryGetGenericDonor(methodIndex, out var donorVa, out var specIdx))
        {
            va = donorVa;
            donorSpec = specIdx;
        }
        if (method is null || va == 0 || method.IsAbstract) return new(methodIndex, false, 0, 0, 0, 0, 0, "no native code")
            { Ledger = LedgerBuilder.Unlifted(null, 0, LedgerReasonCodes.NoNativeCode, "no native body address is known for this method") };
        var loc = (ulong ip) => new DiagnosticLocation { Rva = ip - sym.Registration.Reader.ImageBase, MethodName = sym.MethodName(methodIndex) };
        // An internal-call declaration has no managed body: the native body is the runtime's resolver wrapper,
        // not source logic. Keep the declaration (StubAssemblyBuilder retains MethodImplOptions.InternalCall).
        if (donorSpec < 0 && (md.Methods[methodIndex].IFlags & 0x1000) != 0)
        {
            stub.MarkLifted(methodIndex);
            sink.Verbose(DiagnosticCategory.Lifting, DiagnosticCodes.LiftCompleted,
                "Internal call declaration", loc(va));
            var (nativeCount, nativeUnread) = NativeInstructionCount(va);
            return new(methodIndex, true, nativeCount, 0, 0, 0, 0, null)
            {
                Ledger = LedgerBuilder.Build(null, nativeCount,
                    [new LedgerEntry(LedgerDisposition.BoilerplateElided, nativeCount,
                        ProofRuleId: LedgerProofRules.RuntimeHelperCall,
                        Evidence: new LedgerEvidence(Target: "internal-call resolver wrapper"))],
                    nativeUnread),
            };
        }
        // A delegate type's constructor/Invoke/BeginInvoke/EndInvoke are runtime-implemented
        // by definition (see StubAssemblyBuilder.IsDelegateRuntimeMethod for the exact
        // signature proof): the shared native wrapper is runtime plumbing and the delegate
        // declaration is the complete source form, so there is no body to lift.
        // A generic delegate definition may only have a donor instantiation body;
        // it is still a declaration, never a body to lift into the definition.
        if (StubAssemblyBuilder.IsDelegateRuntimeMethod(method))
        {
            stub.MarkLifted(methodIndex);
            Diagnostics.ShapeCounters.Hit($"delegate-runtime-declaration:{method.Name}");
            var (nativeCount, nativeUnread) = NativeInstructionCount(va);
            return new(methodIndex, true, nativeCount, 0, 0, 0, 0, null)
            {
                Ledger = LedgerBuilder.Build(null, nativeCount,
                    [new LedgerEntry(LedgerDisposition.BoilerplateElided, nativeCount,
                        ProofRuleId: LedgerProofRules.RuntimeHelperCall,
                        Evidence: new LedgerEvidence(Target: "delegate runtime-implemented member"))],
                    nativeUnread),
            };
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
            var (stubCount, stubUnread) = NativeInstructionCount(va);
            return new(methodIndex, true, stubCount, 0, 0, 0, 0, null)
            {
                Ledger = LedgerBuilder.Build(null, stubCount,
                    [new LedgerEntry(LedgerDisposition.InlinedCallee, stubCount,
                        Evidence: new LedgerEvidence(Target: $"{import.Module}!{import.EntryPoint}"))],
                    stubUnread),
            };
        }
        var nativeTotal = 0;
        var unreadTotal = 0;
        try
        {
            var fn = disasm.Disassemble(va);
            nativeTotal = fn.Instructions.Count;
            unreadTotal = fn.UnreadBytes;
            if (LiftBudgetInstructions > 0 && nativeTotal > LiftBudgetInstructions)
            {
                ShapeCounters.Hit("lift-budget-decline");
                return new(methodIndex, false, nativeTotal, 0, 0, 0, 0,
                    $"lift budget exceeded: {nativeTotal:N0} native instructions (budget {LiftBudgetInstructions:N0}); " +
                    "body left as visible residue (raise IL2CPPSTUDIO_LIFT_BUDGET to lift it)")
                {
                    Ledger = LedgerBuilder.Build(null, nativeTotal,
                        [new LedgerEntry(LedgerDisposition.Unresolved, nativeTotal,
                            ReasonCode: LedgerReasonCodes.LiftBudgetExceeded,
                            Evidence: new LedgerEvidence(MissingProof:
                                $"native body of {nativeTotal} instructions exceeds the per-method lift budget of {LiftBudgetInstructions}"))],
                        fn.UnreadBytes),
                };
            }
            var icallScan = helpers is null ? null : InternalCallScan.Scan(fn.Instructions, sym, helpers, _internalCallSignatures.Value);
            var body = new CilMethodBody { InitializeLocals = true };
            var notes = new List<string>();
            if (fn.FailedVa != 0)
            {
                var warnMsg = $"x86/x64 decode failed at RVA 0x{fn.FailedVa - sym.Registration.Reader.ImageBase:X} (offset +0x{fn.FailedVa - fn.StartVa:X}): raw bytes [{fn.FailedBytesHex}]";
                sink.Warn(DiagnosticCategory.Lifting, DiagnosticCodes.DisassemblyFailed, warnMsg, loc(fn.FailedVa));
                notes.Add(warnMsg);
            }
            else if (fn.DecodeWarning is not null)
            {
                var warnMsg = $"x86/x64 disassembly truncated: {fn.DecodeWarning} ({fn.UnreadBytes} byte(s) unread)";
                sink.Warn(DiagnosticCategory.Lifting, DiagnosticCodes.DisassemblyTruncated, warnMsg, loc(va));
                notes.Add(warnMsg);
            }
            var ctx = new EmitContext(body.Instructions, stub.Module, stub.Intrinsics)
            {
                Log = notes.Add,
                InfoLog = msg => sink.Debug(DiagnosticCategory.Lifting, DiagnosticCodes.LiftCompleted, msg, loc(va)),
                AllocatedAtStart = GC.GetAllocatedBytesForCurrentThread(),
                BudgetBytes = LiftBudgetBytes,
            };
            var f = stub.Module.CorLibTypeFactory;
            void AllocTrace(string phase)
            {
                if (!EnvSwitches.IsOn(EnvSwitches.AllocTrace)) return;
                var mib = (GC.GetAllocatedBytesForCurrentThread() - ctx.AllocatedAtStart) / (1024 * 1024);
                if (mib > 50) Console.Error.WriteLine($"alloc-trace phase={phase} mib={mib} native={nativeTotal}");
            }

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
                RecoverStructMemory = abi is NativeAbi.Win64 or NativeAbi.SysV or NativeAbi.Win32 && !isIteratorMoveNext,
                CurrentMethodIndex = methodIndex,
            };
            ctx.NewLocal = regs.NewLocal;
            ctx.BoxProducerShape = regs.BoxProducerShape;
            ctx.TryEmitSingleFieldStruct = mem.TryEmitSingleFieldStructValue;
            ctx.TryEmitStructFieldValue = mem.TryEmitStructFieldValue;
            ctx.TryEmitChunkFieldValue = mem.TryEmitChunkFieldValue;
            var ops = new OperandReader(regs, slots, mem, sym, f)
            {
                InternalCallCache = icallScan?.CacheGlobals,
            };
            var writer = new OperandWriter(regs, slots, mem);
            var arith = new InstructionTranslators(regs, ops, writer, f, new ScalarIdioms(regs, ops, writer, f, sym.Registration.Reader, mem));
            var branch = new BranchTranslator(regs, ops, arith, mem);
            writer.OnExprMaterialized = (old, rep) => branch.ReplaceExpr(old, rep);
            var binder = new StructBinder(regs, slots, mem);
            var emitter = new CallEmitter(md, sym.Registration, stubs, stub.Module, mem, regs, slots, binder) { CurrentTypeDef = md.Methods[methodIndex].DeclaringType };
            var helperEmitter = helpers is null ? null : new Runtime.RuntimeHelperEmitter(helpers, stubs, stub.Module, regs, binder, slots, mem)
            {
                CurrentMethod = method,
            };
            Dictionary<ulong, int>? inlinedImports = null;
            HashSet<ulong>? elidedResolvers = null;
            List<Runtime.PInvokeStubReader.InlinedSite>? inlinedSites = null;
            Dictionary<ulong, int> InlinedMap()
            {
                if (inlinedImports is not null) return inlinedImports;
                var map = InlinedImports(fn.Instructions, out var resolvers, out var sites);
                elidedResolvers = resolvers;
                inlinedSites = sites;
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
            AllocTrace("setup");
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
            // Proven P/Invoke cache-probe elision: when a marshalling
            // stub was inlined here and its declaration was recovered, the probe block is runtime
            // plumbing the recovered extern call already implies. Plan it before the block graph so
            // control flow and liveness see the body without the probe. The candidate gate is
            // syntactic (a direct call plus an indirect call/jump) so bodies without an inlined
            // stub never build the declaration index for this.
            HashSet<int>? probeElided = null;
            var probeSitesElided = 0;
            if (abi == NativeAbi.Win64
                && fn.Instructions.Any(ins => ins.FlowControl == FlowControl.Call
                    && ins.Op0Kind is OpKind.NearBranch64 or OpKind.NearBranch32)
                && fn.Instructions.Any(ins => ins.FlowControl is FlowControl.IndirectCall or FlowControl.IndirectBranch))
            {
                InlinedMap();
                if (inlinedSites is { Count: > 0 })
                {
                    var plan = Runtime.PInvokeProbeElision.Plan(fn.Instructions, inlinedSites,
                        _pinvokeIndex.ResolverVa(), site =>
                        {
                            var declaration = _pinvokeIndex.FindUnique(site.Import.Module, site.Import.EntryPoint);
                            if (declaration == -2)
                            {
                                ShapeCounters.Hit(
                                    $"pinvoke-ambiguous:{_pinvokeIndex.AmbiguityShape(site.Import.Module, site.Import.EntryPoint, methodIndex)}");
                                // Probe-site signature shape: argument registers
                                // and stack slots written in the marshalling
                                // window before the native call, and whether
                                // the return register is read after it. This
                                // is the evidence that could separate two
                                // declarations sharing one module/entry pair;
                                // counts only, identity is not guessed here.
                                var callIndex = -1;
                                for (var n = 0; n < fn.Instructions.Count; n++)
                                    if (fn.Instructions[n].IP == site.CallVa) { callIndex = n; break; }
                                if (callIndex >= 0 && ShapeCounters.Enabled)
                                {
                                    var argWrites = new SortedSet<string>();
                                    var stackWrites = new SortedSet<long>();
                                    for (var n = Math.Max(0, callIndex - 16); n < callIndex; n++)
                                    {
                                        var ins = fn.Instructions[n];
                                        if (ins.Op0Kind == OpKind.Register
                                            && ins.Mnemonic is not (Mnemonic.Cmp or Mnemonic.Test))
                                        {
                                            var reg = BlockGraph.Normalize(ins.Op0Register);
                                            if (reg is Register.RCX or Register.RDX or Register.R8 or Register.R9
                                                or Register.XMM0 or Register.XMM1 or Register.XMM2 or Register.XMM3)
                                                argWrites.Add(reg.ToString().ToLowerInvariant());
                                        }
                                        if (ins.Op0Kind == OpKind.Memory && ins.MemoryBase == Register.RSP
                                            && ins.MemoryIndex == Register.None
                                            && unchecked((long)ins.MemoryDisplacement64) is var disp and >= 0x20 and <= 0x60)
                                            stackWrites.Add(disp);
                                    }
                                    var returnUse = "none";
                                    for (var n = callIndex + 1; n < Math.Min(fn.Instructions.Count, callIndex + 9); n++)
                                    {
                                        var ins = fn.Instructions[n];
                                        var reads = new[] { ins.Op0Kind == OpKind.Register ? BlockGraph.Normalize(ins.Op0Register) : Register.None,
                                            ins.Op1Kind == OpKind.Register ? BlockGraph.Normalize(ins.Op1Register) : Register.None };
                                        if (reads.Contains(Register.XMM0)) { returnUse = "xmm0"; break; }
                                        if (reads.Contains(Register.RAX)) { returnUse = "rax"; break; }
                                        if (ins.FlowControl != FlowControl.Next) break;
                                    }
                                    ShapeCounters.Hit(
                                        $"pinvoke-ambiguous-site:argwrites{(argWrites.Count == 0 ? "none" : string.Join("+", argWrites))}"
                                        + $":stackwrites{stackWrites.Count}:returnuse{returnUse}"
                                        + $":tail{(fn.Instructions[callIndex].Mnemonic == Mnemonic.Jmp ? "yes" : "no")}");
                                    // Struct-build-excluding window: an argument
                                    // struct built in the outgoing area writes
                                    // stack slots and ends in lea argreg,[rsp+X];
                                    // those writes are the struct, not separate
                                    // arguments. Excluding the lea register and
                                    // stack writes inside [X, X+64) leaves the
                                    // writes that could separate candidate
                                    // arities. Counts only.
                                    var leaRegs = new SortedSet<string>();
                                    var leaDisps = new List<long>();
                                    for (var n = Math.Max(0, callIndex - 16); n < callIndex; n++)
                                    {
                                        var ins = fn.Instructions[n];
                                        if (ins.Mnemonic == Mnemonic.Lea && ins.Op0Kind == OpKind.Register
                                            && ins.MemoryBase == Register.RSP && ins.MemoryIndex == Register.None)
                                        {
                                            var reg = BlockGraph.Normalize(ins.Op0Register);
                                            if (reg is Register.RCX or Register.RDX or Register.R8 or Register.R9)
                                            {
                                                leaRegs.Add(reg.ToString().ToLowerInvariant());
                                                leaDisps.Add(unchecked((long)ins.MemoryDisplacement64));
                                            }
                                        }
                                    }
                                    var exclArgWrites = argWrites.Where(r => !leaRegs.Contains(r)).ToList();
                                    var exclStackWrites = stackWrites.Count(d =>
                                        !leaDisps.Any(x => d >= x && d < x + 64));
                                    ShapeCounters.Hit(
                                        $"pinvoke-ambiguous-site-excl:lea{(leaRegs.Count == 0 ? "none" : string.Join("+", leaRegs))}"
                                        + $":argwrites{(exclArgWrites.Count == 0 ? "none" : string.Join("+", exclArgWrites))}"
                                        + $":stackwrites{exclStackWrites}:returnuse{returnUse}");
                                }
                            }
                            if (declaration < 0) return (declaration, Array.Empty<Register>());
                            if (stubs.MethodRefFor(stub.Module, declaration, -1) is null)
                                return (-3, Array.Empty<Register>());
                            var declarationShape = MethodShape.Create(md, sym.Registration, stubs, mem, stub.Module, declaration, -1);
                            var callIns = fn.Instructions.FirstOrDefault(ins => ins.IP == site.CallVa);
                            if (callIns.Mnemonic == Mnemonic.Jmp
                                && !CallDispatcher.CanForwardPInvokeResult(declarationShape.ReturnType, shape.ReturnType))
                                return (-4, Array.Empty<Register>());
                            var argumentRegisters = new List<Register>();
                            for (var i = 0; i < declarationShape.Parameters.Count; i++)
                            {
                                var position = declarationShape.FirstParameterPosition + i;
                                var parameter = declarationShape.Parameters[i];
                                var reg = parameter is not ByReferenceTypeSignature && MethodShape.IsFloat(parameter)
                                    ? ArgumentLocations.FloatRegister(position)
                                    : ArgumentLocations.IntRegister(position);
                                if (reg != Register.None) argumentRegisters.Add(reg);
                            }
                            if (declarationShape.HasReturnBuffer
                                && ArgumentLocations.IntRegister(0) is { } bufferReg && bufferReg != Register.None)
                                argumentRegisters.Add(bufferReg);
                            return (declaration, argumentRegisters.ToArray());
                        });
                    probeElided = plan.Elided;
                    probeSitesElided = plan.SitesElided;
                    var imageBase = sym.Registration.Reader.ImageBase;
                    ShapeCounters.Hit($"pinvoke-probe:elided-sites:{Math.Min(plan.SitesElided, 8)}");
                    foreach (var decline in plan.Declines)
                    {
                        // Generic decline reason only: sizes the shared-probe
                        // attribution pool without naming any import.
                        ShapeCounters.Hit($"pinvoke-probe-decline:{decline.Reason}");
                        notes.Add($"probe-not-elided:{decline.Reason} {decline.Import.Module}!{decline.Import.EntryPoint} " +
                            $"cell RVA 0x{decline.Cell - imageBase:X} call RVA 0x{decline.CallVa - imageBase:X}");
                        sink.Verbose(DiagnosticCategory.Lifting, DiagnosticCodes.PInvokeProbeNotElided,
                            $"P/Invoke probe not elided for {decline.Import.Module}!{decline.Import.EntryPoint} " +
                            $"cell RVA 0x{decline.Cell - imageBase:X} call RVA 0x{decline.CallVa - imageBase:X}: " +
                            $"{decline.Reason} at RVA 0x{decline.AtVa - imageBase:X}.",
                            loc(decline.AtVa));
                    }
                }
            }
            AllocTrace("probe");
            HashSet<int>? preElided = null;
            if (icallScan?.PreElided is { Count: > 0 } || probeElided is { Count: > 0 })
            {
                preElided = [];
                if (icallScan?.PreElided is { } icallElided) preElided.UnionWith(icallElided);
                if (probeElided is not null) preElided.UnionWith(probeElided);
            }
            // Proven catch region candidates (Windows x64): every clause
            // that plans is offered for sequential emission; a clause that
            // declines on a later obligation does not block its siblings,
            // and any failure leaves the lifted body untouched.
            var handlerInputs = new List<HandlerRegionInput>();
            var asyncCandidate = abi == NativeAbi.Win64 && AsyncHandler.IsCandidate(method);
            if (asyncCandidate && ShapeCounters.Enabled)
            {
                ShapeCounters.Hit("async:eh:candidate");
                if (donorSpec >= 0) ShapeCounters.Hit("async:eh:declined:donor");
                else if (exceptionInfo is null) ShapeCounters.Hit("async:eh:declined:no-provider");
                else if (EnvSwitches.IsOn(EnvSwitches.NoHandlerEmission)) ShapeCounters.Hit("async:eh:declined:disabled");
            }
            if (abi == NativeAbi.Win64 && donorSpec < 0 && exceptionInfo is not null
                && !EnvSwitches.IsOn(EnvSwitches.NoHandlerEmission))
            {
                var imageBase = sym.Registration.Reader.ImageBase;
                var eh = exceptionInfo((uint)(va - imageBase));
                if (asyncCandidate && eh is not { TryBlocks.Count: > 0 })
                    ShapeCounters.Hit(eh is null ? "async:eh:declined:no-metadata" : "async:eh:declined:no-try");
                if (eh is { TryBlocks.Count: > 0 })
                {
                    var proven = new List<(HandlerEmissionPlan Plan, Binary.X64CatchClause Clause)>();
                    var treeRequired = asyncCandidate && AsyncHandler.RequiresTree(eh);
                    var single = !treeRequired && eh.TryBlocks is [{ Catches: [{ HandlerRva: > 0 }] }];
                    void AsyncDecline(string reason)
                    {
                        if (ShapeCounters.Enabled) ShapeCounters.Hit("async:eh:declined:" + reason);
                        notes.Add("async-handler-not-recovered:" + reason);
                    }
                    if (asyncCandidate && !single)
                    {
                        if (eh.TryBlocks[0].Catches is not [{ HandlerRva: > 0 } first])
                            AsyncDecline("regions:clauses");
                        else
                        {
                            var funclet = disasm.Disassemble(imageBase + first.HandlerRva, maxBytes: 0x2000);
                            if (PlanAsyncHandler(method, methodIndex, eh, first, fn, funclet, out var completion) is { } reason)
                                AsyncDecline(reason);
                            else
                            {
                                ShapeCounters.Hit("async:eh:proven:setexception");
                                proven.Add((completion!, first));
                            }
                        }
                    }
                    // A nested tree is atomic. Falling back to a slot-only
                    // subset could catch through a missing child or cleanup.
                    if (proven.Count == 0 && !treeRequired)
                    foreach (var tryBlock in eh.TryBlocks)
                        foreach (var clause in tryBlock.Catches)
                        {
                            if (clause.HandlerRva == 0) continue;
                            var funclet = disasm.Disassemble(imageBase + clause.HandlerRva, maxBytes: 0x2000);
                            var plan = HandlerEmission.Analyze(
                                eh, tryBlock, clause, funclet.Instructions,
                                uva => sym.TryGetUsage(uva, out var usage) ? usage : null,
                                helpers is null ? (_ => Runtime.RuntimeHelperKind.Unknown) : helpers.KindOf,
                                imageBase, (uint)(va - imageBase),
                                (uint)(fn.EndVa - imageBase));
                            if (asyncCandidate && single)
                            {
                                if (plan.IsProven) ShapeCounters.Hit("async:eh:slot-handler");
                                else if (PlanAsyncHandler(method, methodIndex, eh, clause, fn, funclet, out var completion) is { } reason)
                                    AsyncDecline(reason);
                                else
                                {
                                    ShapeCounters.Hit("async:eh:proven:setexception");
                                    plan = completion!;
                                }
                            }
                            if (plan.IsProven) proven.Add((plan, clause));
                        }
                    proven.Sort((a, b) => a.Plan.ProtectedRanges[0].StartRva
                        .CompareTo(b.Plan.ProtectedRanges[0].StartRva));
                    foreach (var (plan, clause) in proven.Take(4))
                        if (plan.CatchTypeUsage is { } catchUsage)
                            handlerInputs.Add(new HandlerRegionInput(
                                plan, clause, stubs.ToSig(stub.Module, catchUsage.Index)));
                    if (proven.Count > 4)
                        ShapeCounters.Hit("eh-emit-decline:multi-proven-clause-overflow");
                }
            }
            // Extra leaders split blocks at clause boundaries. For a
            // single clause they are always added. For several clauses,
            // splitting at every boundary changed lifting residue in
            // methods whose clauses then declined on their own
            // obligations, so the natural graph is built first and a
            // pre-lift viability check decides which clauses can
            // plausibly emit; leaders (and the inline-join disabling
            // that goes with them) apply only when a viable clause
            // actually needs splitting, otherwise lifting is exactly
            // the natural baseline and the emitter declines honestly.
            AllocTrace("handlers");
            var splitForHandlers = handlerInputs.Count == 1;
            ulong[] LeaderVas(IEnumerable<HandlerRegionInput> inputs) => inputs
                .SelectMany(input => input.Plan.ProtectedRanges
                        .SelectMany(r => new[] { r.StartRva, r.EndRva })
                        .Concat(input.Plan.Async?.Regions.SelectMany(r => r.Finally is { } f
                            ? new[] { r.Start, r.End, f.Resume } : [r.Start, r.End]) ?? [])
                        .Append(input.Plan.ContinuationRva))
                .Select(rva => sym.Registration.Reader.ImageBase + rva)
                .ToArray();
            BlockGraph MakeGraph(ulong[]? leaderVas) => new(
                fn.Instructions, sym.Registration,
                helpers is null ? null : helpers.KindOf, returnReg,
                ins => CallRegisters(ins, stub.Module, mem, icallScan),
                returnRegs, IsManagedCallTarget,
                elideColdGuards: method.Name != ".ctor",
                preElided: preElided,
                preElidedGuards: (icallScan?.ElidedGuards ?? 0) + probeSitesElided,
                tryGetUsage: va => sym.TryGetUsage(va, out var usage) ? usage : null,
                typeHierarchyOffset: mem.TypeHierarchyOffset,
                typeHierarchyDepthOffset: mem.TypeHierarchyDepthOffset,
                extraLeaderVas: leaderVas,
                isInterfaceLookup: helpers is null ? null : helpers.IsInterfaceInvokeDataLookup,
                elementClassOffset: mem.ElementClassOffset);
            if (helpers is not null)
                mem.ProvenArrayBackingRefArgs = FindProvenArrayBackingRefArgs(method, fn.Instructions, helpers.KindOf, mem.ArrayLengthOffset);
            BlockGraph graph;
            if (handlerInputs.Count > 1
                && !EnvSwitches.IsOn(EnvSwitches.NoMultiClauseViability))
            {
                graph = MakeGraph(null);
                var viability = HandlerRegionEmitter.AssessViability(
                    graph, handlerInputs, sym.Registration.Reader.ImageBase);
                var viable = handlerInputs
                    .Where((_, index) => viability[index].Viable).ToList();
                if (viability.Any(v => v.Viable && v.NeedsLeaders))
                {
                    graph = MakeGraph(LeaderVas(viable));
                    splitForHandlers = true;
                }
            }
            else
            {
                graph = MakeGraph(handlerInputs.Count == 1
                    ? LeaderVas(handlerInputs) : null);
            }
            if (abi is NativeAbi.Win64 or NativeAbi.SysV)
            {
                writer.ArrayCursors = new(graph, regs, mem);
                regs.UnliftedDefinitionMatches = (block, register, expected) => UnliftedMarkerReload.Matches(
                    graph.Instructions, graph.Elided, block, register, expected,
                    va => sym.TryGetUsage(va, out var usage) ? usage : null,
                    usage => OperandReader.UsageValue(sym, f, usage));
            }
            else if (abi == NativeAbi.Win32)
            {
                var w32Cursors = new Win32ArrayCursorRecovery(graph, regs, mem);
                writer.Win32ArrayCursors = w32Cursors;
                ops.Win32ArrayCursors = w32Cursors;
            }
            AllocTrace("graph");
            regs.SlotWebs = StackSlotWebMap.Analyze(graph, ArgumentLocations.PointerSize);
            var entry = new EntryState(method, shape, regs, mem);
            var returns = new ReturnEmitter(shape, regs, entry, mem);
            var loads = new LoadMaterializer(graph, regs, branch);
            regs.Slots = slots;
            regs.Mem = mem;
            mem.SpillOriginResolver = regs.GetSpillOrigin;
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
            // Inline joins are disabled only when blocks were split for
            // handler emission (single clause, or a viable multi-clause
            // set): disabling them otherwise changed lifting residue in
            // methods whose clauses then declined, while the emitter
            // declines honestly when a join block sits inside a range.
            if (splitForHandlers) inlineJoinBlocks = [];
            var blocks = new BlockLifter(graph, regs, arith, branch, calls, returns, b => IsInitPath(graph, b), loads, helperKind, inlineJoinBlocks, knownZeroOnEntry, resolveTypeSig)
            {
                DisableInlineDuplication = splitForHandlers,
            };

            AllocTrace("pre-blocks");
            var emittedOrder = new List<NativeBlock>();
            var cilRanges = new Dictionary<NativeBlock, (int Start, int End)>();
            var entrySnapshots = new Dictionary<NativeBlock, BlockEntrySnapshot>();

            for (var n = 0; n < graph.Blocks.Count; n++)
            {
                if (EnvSwitches.IsOn(EnvSwitches.BlockTrace))
                    Console.Error.WriteLine($"block {n}/{graph.Blocks.Count} alloc {(GC.GetAllocatedBytesForCurrentThread() - ctx.AllocatedAtStart) / (1024 * 1024)} MiB");
                AllocTrace($"block{n}of{graph.Blocks.Count}");
                ctx.CheckBudget();
                var b = graph.Blocks[n];
                if (b.IsPadding || inlineJoinBlocks.Contains(b)) continue;   // unreachable padding or inlined into every predecessor
                var cilStart = body.Instructions.Count;
                emittedOrder.Add(b);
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
                if (handlerInputs.Count > 0)
                    entrySnapshots[b] = new BlockEntrySnapshot(
                        regs.RspDelta,
                        new Dictionary<long, Expr>(regs.SlotsRaw),
                        b.LiveIn.ToDictionary(
                            r => r, r => regs.TryGet(r, out var e) ? e : null));
                if (b.IsTrap)
                {
                    body.Instructions.Add(CilOpCodes.Ldnull);
                    body.Instructions.Add(CilOpCodes.Throw);
                    cilRanges[b] = (cilStart, body.Instructions.Count);
                    continue;
                }
                blocks.Lift(ctx, b, n + 1 < graph.Blocks.Count ? graph.Blocks[n + 1] : null);
                cilRanges[b] = (cilStart, body.Instructions.Count);
            }
            if (handlerInputs.Count > 0)
            {
                HandlerRegionEmitter.TryEmitRegions(
                    ctx, body, graph, handlerInputs,
                    sym.Registration.Reader.ImageBase,
                    emittedOrder, cilRanges, entrySnapshots, inlineJoinBlocks,
                    regs.NewLocal, shape.ReturnType);
            }
            var last = body.Instructions[^1].OpCode.Code;
            if (last is not (CilCode.Ret or CilCode.Throw or CilCode.Br or CilCode.Leave))
            {
                // Why control reaches the end: the last emitted block's
                // terminator form and what follows it in layout order
                // (padding, trap, inlined join, or a reachable block the
                // fallthrough should have entered). Generic forms only.
                if (ShapeCounters.Enabled && emittedOrder.Count > 0)
                {
                    var lastBlock = emittedOrder[^1];
                    var lastLive = graph.LastLive(lastBlock);
                    var terminator = lastLive >= 0
                        ? graph.Instructions[lastLive].FlowControl.ToString() : "empty";
                    var layoutIndex = graph.Blocks.IndexOf(lastBlock);
                    var nextBlock = layoutIndex >= 0 && layoutIndex + 1 < graph.Blocks.Count
                        ? graph.Blocks[layoutIndex + 1] : null;
                    var nextForm = nextBlock is null ? "none"
                        : nextBlock.IsPadding ? "padding"
                        : nextBlock.IsTrap ? "trap"
                        : inlineJoinBlocks.Contains(nextBlock) ? "inline-join"
                        : nextBlock.IsEntryReachable ? "reachable" : "unreachable";
                    ShapeCounters.Hit(
                        $"fallthrough-end:term={terminator}:next={nextForm}"
                        + $":lastcil={last}:ret={Expr.KindOf(shape.ReturnType)}"
                        + $":succ{Math.Min(lastBlock.Successors.Count, 4)}");
                }
                var endReachable = CilEndReachability.IsEndReachable(body);
                Diagnostics.ShapeCounters.Hit(
                    $"fallthrough-end:end-reachable-{(endReachable ? "yes" : "no")}:lastcil={last}");
                sink.Debug(DiagnosticCategory.Lifting, DiagnosticCodes.UnliftedReturn,
                    "Control reaches the end of the lifted body. A default return was emitted.", loc(va));
                returns.EmitDefault(ctx, marker: endReachable);
            }

            ConstantArithmeticFolder.Apply(body);
            // Completed-body witness propagation, as on ARM64: a proven
            // zero spill local flowing into a reference slot is ldnull,
            // and a reinterpretation whose producer and target slot are
            // both proven carries no missing identity. Declines keep the
            // visible residue; nothing here guesses an identity the body
            // does not already prove.
            ProvenNullLocals.Apply(body, stub.Intrinsics);
            SlotWitnessPropagation.Apply(body, stub.Intrinsics, stub.Module,
                shape.Parameters, shape.IsStatic, mem.FirstFieldOfType, mem.FirstFieldPrimitive);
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
                        "unbound generic parameter in donor body")
                    {
                        Ledger = LedgerBuilder.Unlifted(null, fn.Instructions.Count, LedgerReasonCodes.LiftFailed,
                            "generic donor body does not generalize to this definition (unbound generic parameter)", fn.UnreadBytes),
                    };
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
            LiftedBodyRepair.DropDeadStackReadSpills(body);
            method.CilMethodBody = body;
            stub.MarkLifted(methodIndex);
            var result = new LiftResult(methodIndex, true, fn.Instructions.Count, body.Instructions.Count,
                blocks.Unsupported, calls.Unresolved, graph.ElidedGuards + branch.ElidedChecks + calls.Elided, null)
            {
                Notes = notes,
                AliasNotes = ctx.AliasNotes,
                LoadsMaterialized = loads.Materialized,
                Ledger = BuildLedger(fn, graph, blocks, calls, writer, probeElided, icallScan?.PreElided, inlinedSites, inlinedImports),
            };
            ObserveEvidenceShadow(fn, graph, calls, writer, handlerInputs, result.Ledger);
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
        catch (LiftBudgetException ex)
        {
            if (EnvSwitches.IsOn(EnvSwitches.AllocTrace))
                Console.Error.WriteLine($"alloc-trace budget native={nativeTotal} last={ex.LastInstructionForm} stack={ex.StackTrace}");
            StubAssemblyBuilder.SetPlaceholderBody(method);
            ShapeCounters.Hit("lift-budget-bytes-decline");
            sink.Warn(DiagnosticCategory.Lifting, DiagnosticCodes.LiftFailed, ex.Message, loc(va));
            return new(methodIndex, false, nativeTotal, 0, 0, 0, 0, ex.Message)
            {
                Ledger = LedgerBuilder.Unlifted(null, nativeTotal, LedgerReasonCodes.LiftBudgetExceeded,
                    $"allocated-bytes budget exceeded after {ex.Allocated / (1024 * 1024)} MiB in one method", unreadTotal),
            };
        }
        catch (Exception ex)
        {
            StubAssemblyBuilder.SetPlaceholderBody(method);
            sink.Warn(DiagnosticCategory.Lifting, DiagnosticCodes.LiftFailed, $"Lifting failed: {ex.Message}", loc(va), ex);
            return new(methodIndex, false, nativeTotal, 0, 0, 0, 0, ex.Message)
            {
                Ledger = LedgerBuilder.Unlifted(null, nativeTotal, LedgerReasonCodes.LiftFailed,
                    $"lifting threw {ex.GetType().Name}: {ex.Message}", unreadTotal),
            };
        }
    }

    /// <summary>
    /// Books every native instruction of a successful lift into exactly one ledger disposition.
    /// Claims run in a fixed priority order over instruction indices (probe elision, internal-call
    /// guard, runtime guards, trap/padding, recovered inlined calls, boilerplate helper calls,
    /// unresolved sites, unsupported instructions, unproven store targets); visited-but-unclaimed
    /// instructions are reconstructed, and anything never visited is explicitly unaccounted.
    /// Detailed unresolved evidence is capped per method, with the remainder aggregated under its
    /// own reason code so the count stays exact.
    /// </summary>
    /// <summary>
    /// Shared-evidence shadow (batches 1-2: places, calls + dispatch): state facts for
    /// this body, predict the place/call/guard decisions from facts alone,
    /// and count disagreements against the decisions this lift already
    /// made, places and calls by shape. Observation only — the result above
    /// is already final, and the shadow cannot change it.
    /// </summary>
    private void ObserveEvidenceShadow(Disassembly.DisassembledFunction fn, BlockGraph graph,
        CallDispatcher calls, OperandWriter writer, List<HandlerRegionInput> handlerInputs,
        MethodLedger? ledger)
    {
        if (!EvidenceShadow.Enabled) return;
        HashSet<ulong>? unresolvedIps = calls.UnresolvedSites.Count > 0
            ? new HashSet<ulong>(calls.UnresolvedSites.Select(site => site.Ip)) : null;
        HashSet<ulong>? boilerplateIps = calls.BoilerplateCallSites.Count > 0
            ? new HashSet<ulong>(calls.BoilerplateCallSites) : null;
        HashSet<ulong>? fallbackIps = writer.FallbackSites.Count > 0
            ? new HashSet<ulong>(writer.FallbackSites) : null;
        var current = new List<EvidenceDecision>(fn.Instructions.Count / 2);
        for (var i = 0; i < fn.Instructions.Count; i++)
        {
            var ins = fn.Instructions[i];
            if (ins.FlowControl is FlowControl.Call or FlowControl.IndirectCall)
            {
                var shape = CallShapeOf(ins);
                current.Add(new EvidenceDecision(EvidenceDecisionKind.CallResolution, i,
                    unresolvedIps?.Contains(ins.IP) == true
                        ? EvidenceOutcomes.Call(shape, resolved: false)
                    : boilerplateIps?.Contains(ins.IP) == true
                        ? EvidenceOutcomes.CallElided(shape)
                    : EvidenceOutcomes.Call(shape, resolved: true)));
            }
            else if (ins.FlowControl == FlowControl.ConditionalBranch)
            {
                current.Add(new EvidenceDecision(EvidenceDecisionKind.GuardDisposition, i,
                    graph.Elided.Contains(i) ? EvidenceOutcomes.Elided : EvidenceOutcomes.Emitted));
            }
            else if (HasMemoryOperand(ins))
            {
                current.Add(new EvidenceDecision(EvidenceDecisionKind.PlaceBinding, i,
                    EvidenceOutcomes.Place(PlaceShapeOf(ins),
                        fallbackIps?.Contains(ins.IP) != true)));
            }
        }

        var imageBase = sym.Registration.Reader.ImageBase;
        var indexOfVa = new Dictionary<ulong, int>();
        for (var i = 0; i < fn.Instructions.Count; i++) indexOfVa.TryAdd(fn.Instructions[i].IP, i);
        var regions = new List<(RegionKind, int, int)>();
        foreach (var input in handlerInputs)
        {
            if (indexOfVa.TryGetValue(imageBase + input.Clause.HandlerRva, out var handlerIndex))
                regions.Add((RegionKind.Catch, handlerIndex, fn.Instructions.Count));
        }

        var argumentRegisters = ArgumentRegistersOf(abi);
        EvidenceShadow.Observe(fn.Instructions.Count,
            () => X64ShadowEvidence.Build(fn.Instructions, regions, ledger,
                argumentRegisters),
            current,
            ledger is null ? 0 : ledger.Accounted - ledger.Unaccounted);
    }

    /// <summary>Integer argument registers of the active ABI, in position order.</summary>
    private static Register[] ArgumentRegistersOf(NativeAbi abi)
    {
        var count = abi switch { NativeAbi.SysV => 6, NativeAbi.Win64 => 4, _ => 0 };
        var registers = new Register[count];
        for (var position = 0; position < count; position++)
            registers[position] = ArgumentLocations.IntArg(position, abi);
        return registers;
    }

    /// <summary>
    /// The current path's call shape for the batch-2 differ, in the same
    /// vocabulary the shadow resolver predicts from facts. Shape only; the
    /// resolved/unresolved/elided half is the call-site record above. A
    /// value-base slot is stated as the weaker vtable-slot shape, matching
    /// the fact producer: vtable, interface and delegate dispatch are
    /// indistinguishable from the encoding alone.
    /// </summary>
    private static string CallShapeOf(Instruction ins)
    {
        if (ins.Op0Kind is OpKind.NearBranch64 or OpKind.NearBranch32 or OpKind.NearBranch16)
            return EvidenceOutcomes.CallDirect;
        if (ins.Op0Kind == OpKind.Register)
            return EvidenceOutcomes.CallRegister;
        if (ins.Op0Kind != OpKind.Memory)
            return EvidenceOutcomes.CallUnknown;
        if (ins.IsIPRelativeMemoryOperand)
            return EvidenceOutcomes.CallGlobalSlot;
        if (ins.MemoryIndex != Register.None)
            return EvidenceOutcomes.CallIndexedSlot;
        if (ins.MemoryBase is Register.RSP or Register.RBP or Register.ESP or Register.EBP)
            return EvidenceOutcomes.CallFrameSlot;
        if (ins.MemoryBase != Register.None)
            return EvidenceOutcomes.CallVTableSlot;
        return EvidenceOutcomes.CallGlobalSlot;
    }

    /// <summary>
    /// The current path's place shape for the batch-1 differ, in the same
    /// vocabulary the shadow resolver predicts from facts. Shape only; the
    /// bound/declined half is the fallback-site record above.
    /// </summary>
    private static string PlaceShapeOf(Instruction ins)
    {
        if (ins.MemoryIndex != Register.None) return EvidenceOutcomes.PlaceIndexed;
        if (ins.IsIPRelativeMemoryOperand) return EvidenceOutcomes.PlaceInstructionPointer;
        if (ins.MemoryBase is Register.RSP or Register.RBP or Register.ESP or Register.EBP)
            return EvidenceOutcomes.PlaceFrame;
        if (ins.MemoryBase != Register.None) return EvidenceOutcomes.PlaceValue;
        return EvidenceOutcomes.PlaceAbsolute;
    }

    private static bool HasMemoryOperand(Instruction ins)
    {
        for (var op = 0; op < ins.OpCount; op++)
            if (ins.GetOpKind(op) == OpKind.Memory) return true;
        return false;
    }

    private MethodLedger BuildLedger(Disassembly.DisassembledFunction fn, BlockGraph graph, BlockLifter blocks,
        CallDispatcher calls, OperandWriter writer, HashSet<int>? probeElided, HashSet<int>? icallElided,
        List<Runtime.PInvokeStubReader.InlinedSite>? inlinedSites, Dictionary<ulong, int>? inlinedImports)
    {
        const int maxDetailedSites = 32;
        var imageBase = sym.Registration.Reader.ImageBase;
        string Rva(ulong ip) => $"0x{ip - imageBase:X}";
        var indexOfVa = new Dictionary<ulong, int>();
        for (var i = 0; i < fn.Instructions.Count; i++) indexOfVa.TryAdd(fn.Instructions[i].IP, i);
        var claimed = new HashSet<int>();
        var entries = new List<LedgerEntry>();

        void Claim(IEnumerable<int> indices, LedgerDisposition disposition, string? reason, string? rule, LedgerEvidence? evidence)
        {
            var count = indices.Count(i => (uint)i < (uint)fn.Instructions.Count && claimed.Add(i));
            if (count > 0) entries.Add(new LedgerEntry(disposition, count, reason, rule, evidence));
        }

        // The plan's elided index set is authoritative for the probe count; site names are evidence only.
        if (probeElided is { Count: > 0 })
        {
            var targets = inlinedSites is null ? null
                : string.Join(", ", inlinedSites.Select(site => $"{site.Import.Module}!{site.Import.EntryPoint}").Distinct());
            Claim(probeElided, LedgerDisposition.BoilerplateElided, null, LedgerProofRules.PInvokeCacheProbe,
                new LedgerEvidence(Target: targets));
        }
        if (icallElided is { Count: > 0 })
            Claim(icallElided, LedgerDisposition.BoilerplateElided, null, LedgerProofRules.InternalCallCacheGuard, null);
        Claim(graph.Elided, LedgerDisposition.BoilerplateElided, null, LedgerProofRules.RuntimeGuard, null);
        Claim(graph.Blocks.Where(b => b.IsTrap || b.IsPadding)
                .SelectMany(b => Enumerable.Range(b.Start, b.End - b.Start)),
            LedgerDisposition.BoilerplateElided, null, LedgerProofRules.TrapOrPadding, null);
        if (inlinedSites is not null && inlinedImports is not null)
            foreach (var site in inlinedSites)
            {
                if (!inlinedImports.ContainsKey(site.CallVa)) continue;
                if (indexOfVa.TryGetValue(site.CallVa, out var callIndex))
                    Claim([callIndex], LedgerDisposition.InlinedCallee, null, null,
                        new LedgerEvidence(Target: $"{site.Import.Module}!{site.Import.EntryPoint}", SiteRva: Rva(site.CallVa)));
            }
        Claim(calls.BoilerplateCallSites.Where(ip => indexOfVa.ContainsKey(ip)).Select(ip => indexOfVa[ip]),
            LedgerDisposition.BoilerplateElided, null, LedgerProofRules.RuntimeHelperCall, null);

        var detailed = 0;
        var aggregatedUnresolved = new List<int>();
        foreach (var site in calls.UnresolvedSites)
        {
            if (!indexOfVa.TryGetValue(site.Ip, out var index) || claimed.Contains(index)) continue;
            if (detailed >= maxDetailedSites) { aggregatedUnresolved.Add(index); continue; }
            detailed++;
            Claim([index], LedgerDisposition.Unresolved,
                site.ReasonCode ?? (site.Code == DiagnosticCodes.UnresolvedVTableCall
                    ? LedgerReasonCodes.UnresolvedVTableCall : LedgerReasonCodes.UnresolvedCall),
                null,
                new LedgerEvidence(Target: site.Message,
                    TargetRva: site.TargetVa != 0 ? Rva(site.TargetVa) : null,
                    SiteRva: Rva(site.Ip),
                    MissingProof: site.MissingProof
                        ?? "call target identity was not proven to be a metadata method or known runtime helper"));
        }
        Claim(aggregatedUnresolved, LedgerDisposition.Unresolved, LedgerReasonCodes.AdditionalUnresolvedSites, null,
            new LedgerEvidence(MissingProof:
                $"more than {maxDetailedSites} unresolved sites in this method; see diagnostics for each target"));

        detailed = 0;
        var aggregatedUnsupported = new List<int>();
        foreach (var index in blocks.UnsupportedIndices)
        {
            if ((uint)index >= (uint)fn.Instructions.Count || claimed.Contains(index)) continue;
            if (detailed >= maxDetailedSites) { aggregatedUnsupported.Add(index); continue; }
            detailed++;
            var ins = fn.Instructions[index];
            Claim([index], LedgerDisposition.Unresolved, LedgerReasonCodes.UnsupportedInstruction, null,
                new LedgerEvidence(Target: ins.ToString(), SiteRva: Rva(ins.IP),
                    MissingProof: "no translation rule covers this instruction shape"));
        }
        Claim(aggregatedUnsupported, LedgerDisposition.Unresolved, LedgerReasonCodes.AdditionalUnresolvedSites, null,
            new LedgerEvidence(MissingProof:
                $"more than {maxDetailedSites} unsupported instructions in this method; see conversion notes for each"));

        // A store emitted as a statement marker was visited but not reconstructed:
        // name it unresolved so a marker-only body can never look ledger-clean.
        detailed = 0;
        var aggregatedStores = new List<int>();
        foreach (var ip in writer.FallbackSites)
        {
            if (!indexOfVa.TryGetValue(ip, out var index) || claimed.Contains(index)) continue;
            if (detailed >= maxDetailedSites) { aggregatedStores.Add(index); continue; }
            detailed++;
            var ins = fn.Instructions[index];
            Claim([index], LedgerDisposition.Unresolved, LedgerReasonCodes.UnresolvedStoreTarget, null,
                new LedgerEvidence(Target: ins.ToString(), SiteRva: Rva(ins.IP),
                    MissingProof: "store target was not proven to be a field, element or local"));
        }
        Claim(aggregatedStores, LedgerDisposition.Unresolved, LedgerReasonCodes.UnresolvedStoreTarget, null,
            new LedgerEvidence(MissingProof:
                $"more than {maxDetailedSites} unproven store targets in this method; see the statement markers in the body"));

        var reconstructed = blocks.VisitedIndices.Count(i => !claimed.Contains(i));
        if (reconstructed > 0)
            entries.Insert(0, new LedgerEntry(LedgerDisposition.Reconstructed, reconstructed));
        // LedgerBuilder books any shortfall (never-visited instructions) as explicit unaccounted.
        return LedgerBuilder.Build(null, fn.Instructions.Count, entries, fn.UnreadBytes);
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
    private Dictionary<ulong, int> InlinedImports(IReadOnlyList<Instruction> instructions, out HashSet<ulong> resolversToElide,
        out List<Runtime.PInvokeStubReader.InlinedSite> sites)
    {
        var map = new Dictionary<ulong, int>();
        var resolvers = new HashSet<ulong>();
        var complete = true;
        sites = Runtime.PInvokeStubReader.FindInlined(sym.Registration.Reader, instructions, sym.Describe);
        foreach (var site in sites)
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
                    or Runtime.RuntimeHelperKind.ArrayElementAddress or Runtime.RuntimeHelperKind.MemZeroThunk
                    or Runtime.RuntimeHelperKind.CheckedSubtract or Runtime.RuntimeHelperKind.CheckedSubtract64:
                    return [ArgumentLocations.IntArg(0), ArgumentLocations.IntArg(1)];
                case Runtime.RuntimeHelperKind.InterlockedInteger:
                    return helpers.InterlockedIntegerOp(target)?.Op switch
                    {
                        "Increment" or "Decrement" or "Read" => [ArgumentLocations.IntArg(0)],
                        "CompareExchange" => [ArgumentLocations.IntArg(0), ArgumentLocations.IntArg(1), ArgumentLocations.IntArg(2)],
                        _ => [ArgumentLocations.IntArg(0), ArgumentLocations.IntArg(1)],
                    };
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

    // The assignability API often exports a direct jump to the implementation.
    // Only a pure jump preserves both arguments and the boolean result.
    private readonly Lazy<HashSet<ulong>> _assignableTargets = new(() =>
    {
        var reader = sym.Registration.Reader;
        var targets = new HashSet<ulong>();
        foreach (var (name, rva) in reader.Image.GetSymbols())
        {
            if (name != "il2cpp_class_is_assignable_from") continue;
            var va = reader.ImageBase + rva;
            targets.Add(va);
            if (reader.Slice(va, 5) is [0xE9, ..])
                targets.Add((ulong)((long)va + 5 + reader.ReadI32(va + 1)));
        }
        return targets;
    });

    private string? PlanAsyncHandler(MethodDefinition method, int methodIndex, Binary.X64ExceptionInfo eh,
        Binary.X64CatchClause clause, DisassembledFunction parent, DisassembledFunction funclet, out HandlerEmissionPlan? plan)
    {
        var module = method.DeclaringModule!;
        var reg = sym.Registration;
        var reader = reg.Reader;
        var owner = sym.Metadata.Methods[methodIndex].DeclaringType;
        var definition = sym.Metadata.TypeDefinitions[owner];
        int Offset(FieldDefinition field)
        {
            var ordinal = method.DeclaringType!.Fields.IndexOf(field);
            if ((uint)ordinal >= definition.FieldCount || stubs.GetFieldDef(definition.FieldStart + ordinal) != field) return -1;
            var raw = reg.GetFieldOffset(owner, ordinal);
            return raw < reg.Ptr * 2 ? -1 : raw - (definition.IsValueType ? reg.Ptr * 2 : 0);
        }
        IMethodDefOrRef? Resolve(ulong va, MetadataUsage? marker)
        {
            if (marker is { Kind: MetadataUsageKind.MethodRef, Index: var spec }
                && (uint)spec < (uint)reg.MethodSpecs.Count && sym.Map.GetMethodSpecVa(spec) == va)
            {
                var index = reg.MethodSpecs[spec].MethodDefinitionIndex;
                return (uint)index < (uint)sym.Metadata.Methods.Length
                    ? stubs.MethodRefFor(module, index, spec) as IMethodDefOrRef : null;
            }
            // A null hidden argument cannot select among folded bodies.
            var target = marker switch
            {
                { Kind: MetadataUsageKind.MethodDef } m => m.Index,
                null when sym.Map.CandidatesAt(va) is [{ MethodSpecIndex: < 0 } only] => only.MethodIndex,
                _ => -1,
            };
            return (uint)target < (uint)sym.Metadata.Methods.Length && sym.Map.GetMethodVa(target) == va
                ? stubs.MethodRefFor(module, target) as IMethodDefOrRef : null;
        }
        var wrapper = reader.ReadCString(reader.ImageBase + clause.TypeDescriptorRva + 16, 64);
        return AsyncHandler.Plan(method, Offset, eh, wrapper, parent, funclet, reader.ImageBase,
            va => sym.TryGetUsage(va, out var u) ? u : null, index => stubs.ToSig(module, index),
            Resolve, va => _assignableTargets.Value.Contains(va),
            va => helpers?.KindOf(va) ?? Runtime.RuntimeHelperKind.Unknown, out plan,
            rva => disasm.Disassemble(reader.ImageBase + rva, maxBytes: 0x2000));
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

    /// <summary>
    /// Identifies <c>ref object</c> parameters proven by the whole native body to only ever receive
    /// allocations from <see cref="Runtime.RuntimeHelperKind.ArrayNew"/> and only ever be dereferenced
    /// at <paramref name="arrayLenOffset"/> (e.g. <c>EnsureArrayBacking&lt;T&gt;(ref object slot, int n)</c>).
    /// Never guesses on an arbitrary <c>ref object</c>.
    /// </summary>
    internal static HashSet<int>? FindProvenArrayBackingRefArgs(
        MethodDefinition method,
        IReadOnlyList<Instruction> instructions,
        Func<ulong, Runtime.RuntimeHelperKind> helperKind,
        int arrayLenOffset)
    {
        if (ArgumentLocations.Abi != NativeAbi.Win64 || instructions.Count == 0 || instructions.Count > 128)
            return null;
        if (!instructions.Any(ins => ins.FlowControl == FlowControl.Call
                && ins.Op0Kind is OpKind.NearBranch64 or OpKind.NearBranch32
                && helperKind(ins.NearBranchTarget) == Runtime.RuntimeHelperKind.ArrayNew))
            return null;

        HashSet<int>? proven = null;
        var firstPos = method.IsStatic ? 0 : 1;
        for (var p = 0; p < method.Parameters.Count; p++)
        {
            var pos = firstPos + p;
            if (pos >= 4) break;
            if (method.Parameters[p].ParameterType is not ByReferenceTypeSignature br
                || br.BaseType.FullName != "System.Object")
                continue;
            var entryReg = ArgumentLocations.IntRegister(pos);
            if (entryReg == Register.None) continue;
            if (!IsProvenArrayBackingSlot(instructions, entryReg, helperKind, arrayLenOffset)) continue;
            (proven ??= []).Add(method.Parameters[p].Index);
        }
        return proven;
    }

    internal static bool IsProvenArrayBackingSlot(
        IReadOnlyList<Instruction> instructions,
        Register entryReg,
        Func<ulong, Runtime.RuntimeHelperKind> helperKind,
        int arrayLenOffset)
    {
        var slotRegs = new HashSet<Register> { entryReg.GetFullRegister() };
        var loadedRegs = new HashSet<Register>();
        var freshArrRegs = new HashSet<Register>();
        var sawArrayNew = false;
        var sawArrayStore = false;
        var sawLenRead = false;
        var sawAnyCall = false;

        foreach (var ins in instructions)
        {
            if (ins.Mnemonic == Mnemonic.Int3) continue;

            // Check memory writes through slotRegs or loadedRegs.
            if (ins.OpCount > 0 && ins.Op0Kind == OpKind.Memory && ins.Mnemonic is not (Mnemonic.Cmp or Mnemonic.Test))
            {
                var mb = ins.MemoryBase.GetFullRegister();
                if (slotRegs.Contains(mb))
                {
                    if (ins.MemoryIndex != Register.None || ins.MemoryDisplacement64 != 0
                        || ins.Mnemonic != Mnemonic.Mov || ins.Op1Kind != OpKind.Register
                        || !freshArrRegs.Contains(ins.Op1Register.GetFullRegister()))
                        return false;
                    sawArrayStore = true;
                }
                else if (loadedRegs.Contains(mb))
                {
                    return false;
                }
            }

            // Check memory reads/compares through loadedRegs.
            if (ins.OpCount > 0 && ins.Op0Kind == OpKind.Memory && ins.Mnemonic is Mnemonic.Cmp or Mnemonic.Test)
            {
                var mb = ins.MemoryBase.GetFullRegister();
                if (loadedRegs.Contains(mb))
                {
                    if (ins.MemoryIndex != Register.None || ins.MemoryDisplacement64 != (ulong)arrayLenOffset
                        || ins.MemorySize != MemorySize.UInt32 || ins.Mnemonic != Mnemonic.Cmp)
                        return false;
                    sawLenRead = true;
                }
            }
            if (ins.OpCount > 1 && ins.Op1Kind == OpKind.Memory && ins.Mnemonic != Mnemonic.Lea)
            {
                var mb = ins.MemoryBase.GetFullRegister();
                if (loadedRegs.Contains(mb))
                {
                    if (ins.MemoryIndex != Register.None || ins.MemoryDisplacement64 != (ulong)arrayLenOffset
                        || ins.MemorySize != MemorySize.UInt32 || ins.Mnemonic is not (Mnemonic.Cmp or Mnemonic.Mov))
                        return false;
                    sawLenRead = true;
                }
            }

            if (ins.FlowControl == FlowControl.Call)
            {
                sawAnyCall = true;
                var kind = ins.Op0Kind is OpKind.NearBranch64 or OpKind.NearBranch32
                    ? helperKind(ins.NearBranchTarget)
                    : Runtime.RuntimeHelperKind.Unknown;
                slotRegs.RemoveWhere(IsVolatileWin64);
                loadedRegs.RemoveWhere(IsVolatileWin64);
                freshArrRegs.RemoveWhere(IsVolatileWin64);
                if (kind == Runtime.RuntimeHelperKind.ArrayNew)
                {
                    sawArrayNew = true;
                    freshArrRegs.Add(Register.RAX);
                }
                else if (kind is Runtime.RuntimeHelperKind.WriteBarrier
                         or Runtime.RuntimeHelperKind.MetadataInit
                         or Runtime.RuntimeHelperKind.RgctxClassInit
                         or Runtime.RuntimeHelperKind.ClassInit)
                {
                }
                else if (slotRegs.Count > 0 && !slotRegs.Any(IsVolatileWin64) && loadedRegs.Count == 0)
                {
                    // Safe: the ref-object slot lives exclusively in callee-saved registers and was not passed
                    // or loaded yet (e.g. il2cpp_codegen_initialize_runtime_method_rgctx(RuntimeMethod*)).
                }
                else
                {
                    return false;
                }
                continue;
            }
            if (ins.FlowControl == FlowControl.IndirectCall) return false;

            if (ins.OpCount > 0 && ins.Op0Kind == OpKind.Register
                && ins.Mnemonic is not (Mnemonic.Cmp or Mnemonic.Test))
            {
                var dst = ins.Op0Register.GetFullRegister();
                if (ins.Mnemonic == Mnemonic.Mov && ins.Op1Kind == OpKind.Register)
                {
                    var src = ins.Op1Register.GetFullRegister();
                    if (!sawAnyCall && slotRegs.Contains(src)) slotRegs.Add(dst);
                    else slotRegs.Remove(dst);
                    if (loadedRegs.Contains(src)) loadedRegs.Add(dst);
                    else loadedRegs.Remove(dst);
                    if (freshArrRegs.Contains(src)) freshArrRegs.Add(dst);
                    else freshArrRegs.Remove(dst);
                }
                else if (ins.Mnemonic == Mnemonic.Mov && ins.Op1Kind == OpKind.Memory
                         && ins.MemoryIndex == Register.None && ins.MemoryDisplacement64 == 0
                         && slotRegs.Contains(ins.MemoryBase.GetFullRegister()))
                {
                    slotRegs.Remove(dst);
                    loadedRegs.Add(dst);
                    freshArrRegs.Remove(dst);
                }
                else
                {
                    slotRegs.Remove(dst);
                    loadedRegs.Remove(dst);
                    freshArrRegs.Remove(dst);
                }
            }
        }
        return sawArrayNew && sawArrayStore && sawLenRead;

        static bool IsVolatileWin64(Register r) =>
            r is Register.RAX or Register.RCX or Register.RDX or >= Register.R8 and <= Register.R11;
    }
}
