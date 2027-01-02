using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Iced.Intel;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Core.Lifting;

/// <summary>Per-instruction dispatch inside one basic block; returns true when the block was terminated.</summary>
public sealed class BlockLifter(
    BlockGraph graph, RegisterTracker regs, InstructionTranslators arith, BranchTranslator branch,
    CallDispatcher calls, ReturnEmitter returns, Func<NativeBlock, bool> isInitPath,
    LoadMaterializer? loads = null, Func<ulong, Runtime.RuntimeHelperKind>? helperKind = null,
    IReadOnlySet<NativeBlock>? inlineJoinBlocks = null,
    Dictionary<NativeBlock, Register>? knownZeroOnEntry = null,
    Func<MetadataUsage, TypeSignature?>? resolveTypeSig = null)
{
    /// <summary>
    /// When a proven catch region will be emitted, block duplication is
    /// disabled: an inlined copy anchored inside the try region would make
    /// branches to the original block branch into the region.
    /// </summary>
    public bool DisableInlineDuplication { get; set; }

    private const RflagsBits IntegerFlags = RflagsBits.OF | RflagsBits.SF | RflagsBits.ZF | RflagsBits.AF | RflagsBits.CF | RflagsBits.PF;
    private NativeRegisterZeroProof? _zeroProof;
    private readonly Dictionary<int, Expr> _capturedTypeTestObjects = [];

    public int Unsupported { get; private set; }

    /// <summary>Native instruction indices with no translation rule, for the provenance ledger.</summary>
    public List<int> UnsupportedIndices { get; } = [];

    /// <summary>
    /// Native instruction indices the lifter actually processed (including ranges folded into a
    /// recovered pair). Anything outside this set and outside the elided/trap sets is booked as
    /// unaccounted in the provenance ledger rather than claimed as reconstructed.
    /// </summary>
    public HashSet<int> VisitedIndices { get; } = [];

    /// <summary>
    /// Elides the <c>mov [frame+8], rbx</c> / <c>mov rbx, [rsp+70h]</c> pair that saves and restores a callee-saved
    /// register around a method body. They are pure ABI plumbing: without elision the epilogue loads surface as
    /// <c>stack[...]</c> reads (and the saved register looks like a live stack value at every join, so those reads can
    /// never be resolved). The ARM64 lifter already elides the same prologue/epilogue pattern.
    /// </summary>
    private bool TryElideCalleeSave(in Instruction ins, NativeBlock block)
    {
        if (!CalleeSaveElision.TryMatch(ins, out var reg, out var isStore)) return false;
        var disp = unchecked((long)ins.MemoryDisplacement64);
        long? key = ins.MemoryBase is Register.RSP or Register.ESP ? regs.SlotKey(disp)
            : regs.Get(ins.MemoryBase) is StackAddrPlaceholder p ? p.Key + disp
            : null;
        if (key is not { } k || !CalleeSaveElision.IsSaveSlot(k)) return false;
        if (isStore)
        {
            if (regs.Get(reg) is not NativeExpr) return false;   // a genuine value spill, not a register save
            regs.NoteCalleeSave(k, reg);
            regs.NoteCalleeSaveValue(k, regs.Get(reg));
            regs.NoteStoreForm(k, "callee-save");
            return true;
        }
        return regs.IsCalleeSaveRestore(k, reg) && !block.LiveOut.Contains(reg);
    }

    /// <summary>Helper calls that cannot modify managed fields (no need to pin earlier loads).</summary>
    private bool IsPureHelperCall(in Instruction ins) =>
        ins.FlowControl == FlowControl.Call && helperKind is not null && ins.Op0Kind is OpKind.NearBranch64 or OpKind.NearBranch32
        && helperKind(ins.NearBranchTarget) is Runtime.RuntimeHelperKind.WriteBarrier or Runtime.RuntimeHelperKind.MetadataInit
            or Runtime.RuntimeHelperKind.ObjectNew or Runtime.RuntimeHelperKind.ArrayNew or Runtime.RuntimeHelperKind.Box or Runtime.RuntimeHelperKind.Cast
            or Runtime.RuntimeHelperKind.Unbox or Runtime.RuntimeHelperKind.InterfaceLookup or Runtime.RuntimeHelperKind.ScopeCleanup
            or Runtime.RuntimeHelperKind.Win64StackProbe or Runtime.RuntimeHelperKind.NullCheck;

    /// <summary>True when the call's result is null-tested right away (`test rax,rax`) — isinst rather than castclass.</summary>
    private bool NextTestsRax(NativeBlock block, int i)
    {
        for (var k = i + 1; k < Math.Min(graph.Instructions.Count, i + 4); k++)
        {
            var x = graph.Instructions[k];
            if (x.Mnemonic == Mnemonic.Test && x.Op0Kind == OpKind.Register && x.Op0Register.GetFullRegister() == Register.RAX) return true;
            if (x.Op0Kind == OpKind.Register && x.Op0Register.GetFullRegister() == Register.RAX) return false;   // rax overwritten
        }
        return false;
    }

    /// <summary>
    /// Proven <c>stelem.ref</c> covariance check: an IsInst helper call against
    /// <c>arr-&gt;klass-&gt;element_class</c> where (a) a null value skips the check
    /// straight to the store, or the value is proven non-null before the call
    /// (dereferenced, or null-tested to a throwing path, with no redefinition
    /// since), (b) a null result branches to a throwing path, and
    /// (c) the success path stores the same value into the same array (direct
    /// element store or the identified array-element-store helper). Only then may
    /// the check be elided: the reconstructed <c>stelem.ref</c> rechecks covariance
    /// against the array's runtime element type exactly. Any missing obligation
    /// declines, because the element type itself is not statically known.
    /// </summary>
    internal bool IsInstStelemProven(NativeBlock block, int i, in Instruction ins)
    {
        if (ArgumentLocations.Abi != NativeAbi.Win64 || helperKind is null
            || ins.Op0Kind is not (OpKind.NearBranch64 or OpKind.NearBranch32)
            || helperKind(ins.NearBranchTarget) != Runtime.RuntimeHelperKind.IsInst)
            return false;
        var value = ArgumentLocations.ReadHelperArg(regs, 0);
        if (value is not { Kind: ValueKind.Ref } || value is MarkerExpr) return false;
        if (ArgumentLocations.ReadHelperArg(regs, 1) is not MarkerExpr
            { Marker: MarkerKind.ElementClass, Base: { Type: SzArrayTypeSignature arrType } array }
            || Expr.KindOf(arrType.BaseType) != ValueKind.Ref)
            return false;

        bool Same(Expr? a, Expr? b) => a is not null && b is not null
            && (ReferenceEquals(a, b) || RegisterTracker.AreStructurallyEqual(a, b));

        // (b) test rax,rax; je <throwing path> immediately after the call.
        var testIndex = i + 1;
        while (testIndex < block.End && graph.Elided.Contains(testIndex)) testIndex++;
        if (testIndex + 1 >= block.End) return false;
        var test = graph.Instructions[testIndex];
        var branch = graph.Instructions[testIndex + 1];
        if (test is not { Mnemonic: Mnemonic.Test, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }
            || test.Op0Register.GetFullRegister() != Register.RAX
            || test.Op1Register.GetFullRegister() != Register.RAX
            || branch.Mnemonic != Mnemonic.Je)
            return false;
        var fail = graph.BlockAt(branch.NearBranchTarget);
        if (fail is null || !IsThrowingBlock(fail)) return false;
        var successIndex = testIndex + 2;
        if (successIndex >= graph.Instructions.Count) return false;
        var successVa = graph.Instructions[successIndex].IP;
        var successBlock = successIndex < block.End ? block : graph.BlockAt(successVa);
        if (successBlock is null) return false;

        // Setup register identity: mov rcx,<valueReg> and mov rdx,[<arrayReg>] before
        // mov rdx,[rdx+element_class]. Expression identity alone is not enough here:
        // the value may have been copied through a spill local between the null test
        // and the call, while the register chain is exact.
        var valueReg = Register.None;
        var arrayReg = Register.None;
        for (var k = i - 1; k >= Math.Max(0, i - 8); k--)
        {
            var x = graph.Instructions[k];
            if (valueReg == Register.None && x is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }
                && x.Op0Register.GetFullRegister() == Register.RCX)
                valueReg = x.Op1Register.GetFullRegister();
            if (arrayReg == Register.None && x is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory }
                && x.Op0Register.GetFullRegister() == Register.RDX
                && x.MemoryIndex == Register.None && x.MemoryDisplacement64 == 0
                && x.MemoryBase.GetFullRegister() != Register.RDX)
                arrayReg = x.MemoryBase.GetFullRegister();
        }
        if (valueReg == Register.None) return false;

        // Registers holding the same value before the call, through plain copies.
        // The null test usually sits in the predecessor block (its je ends that
        // block), so this scan crosses the block boundary in instruction order.
        var valueSourceRegs = new HashSet<Register> { valueReg };
        for (var k = i - 1; k >= Math.Max(0, i - 16); k--)
        {
            var x = graph.Instructions[k];
            if (x is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }
                && valueSourceRegs.Contains(x.Op0Register.GetFullRegister()))
                valueSourceRegs.Add(x.Op1Register.GetFullRegister());
        }

        // (a) null value skips the check to the store: test v,v; je success before setup.
        var nullSkip = false;
        for (var k = Math.Max(0, i - 16); k + 1 < i && !nullSkip; k++)
        {
            var t = graph.Instructions[k];
            var j = graph.Instructions[k + 1];
            if (j.Mnemonic != Mnemonic.Je || j.NearBranchTarget != successVa) continue;
            if (t is { Mnemonic: Mnemonic.Test, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }
                && valueSourceRegs.Contains(t.Op0Register.GetFullRegister())
                && t.Op1Register.GetFullRegister() == t.Op0Register.GetFullRegister())
                nullSkip = true;
            else if (t is { Mnemonic: Mnemonic.Cmp, Op0Kind: OpKind.Register }
                && valueSourceRegs.Contains(t.Op0Register.GetFullRegister())
                && t.Op1Kind is OpKind.Immediate8to32 or OpKind.Immediate32 && t.GetImmediate(1) == 0)
                nullSkip = true;
        }
        if (!nullSkip && !ValueProvenNonNull(i, valueReg)) return false;

        // (c) success path stores the same value into the same array. Track register
        // expressions from the call: rax is the checked value, nonvolatiles keep
        // their expressions, other volatiles are clobbered by the call.
        var regExpr = new Dictionary<Register, Expr?> { [Register.RAX] = value };
        var valueRegs = new HashSet<Register>(valueSourceRegs) { Register.RAX };
        var arrayRegs = new HashSet<Register>();
        if (arrayReg != Register.None) arrayRegs.Add(arrayReg);
        Expr? ExprOf(Register reg)
        {
            reg = reg.GetFullRegister();
            if (regExpr.TryGetValue(reg, out var known)) return known;
            var seeded = reg is Register.RBX or Register.RBP or Register.RSI or Register.RDI
                or >= Register.R12 and <= Register.R15 ? regs.Get(reg) : null;
            regExpr[reg] = seeded;
            return seeded;
        }

        var scanBlock = successBlock;
        var scanIndex = successIndex;
        var boundsIndexReg = Register.None;
        for (var hops = 0; hops <= 2; hops++)
        {
            var scanned = 0;
            for (var k = scanIndex; k < scanBlock.End && scanned < 40; k++, scanned++)
            {
                if (graph.Elided.Contains(k)) continue;
                var x = graph.Instructions[k];
                if (x.FlowControl is FlowControl.Call or FlowControl.IndirectCall)
return x.Op0Kind is OpKind.NearBranch64 or OpKind.NearBranch32
                        && helperKind(x.NearBranchTarget) == Runtime.RuntimeHelperKind.ArrayElementStore
                        && (Same(ExprOf(Register.RCX), array) || arrayRegs.Contains(Register.RCX))
                        && (Same(ExprOf(Register.R8), value) || valueRegs.Contains(Register.R8));
                if (x is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Memory, Op1Kind: OpKind.Register, MemorySize: MemorySize.UInt64 }
                    && x.SegmentPrefix == Register.None
                    && (x.MemoryIndex == Register.None || x.MemoryIndexScale == 8)
                    && x.MemoryDisplacement64 >= 0x20 && (x.MemoryDisplacement64 - 0x20) % 8 == 0
                    && (Same(ExprOf(x.MemoryBase), array) || arrayRegs.Contains(x.MemoryBase.GetFullRegister()))
                    && (Same(ExprOf(x.Op1Register), value) || valueRegs.Contains(x.Op1Register.GetFullRegister())))
                    return true;
                // Precomputed byte-offset store: mov [off + arr], value (or swapped)
                // where off is proven (idx + 4) * 8 by its definition chain and the
                // bounds guard on idx against arr was seen on the success path. The
                // store lifter normalizes this to a stelem.ref on the same array,
                // which rechecks covariance.
                if (x is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Memory, Op1Kind: OpKind.Register, MemorySize: MemorySize.UInt64 }
                    && x.SegmentPrefix == Register.None && x.MemoryIndexScale == 1 && x.MemoryDisplacement64 == 0
                    && (Same(ExprOf(x.Op1Register), value) || valueRegs.Contains(x.Op1Register.GetFullRegister()))
                    && ((arrayRegs.Contains(x.MemoryBase.GetFullRegister()) && x.MemoryIndex.IsGPR64())
                        || (arrayRegs.Contains(x.MemoryIndex.GetFullRegister()) && x.MemoryBase.IsGPR64())))
                {
                    var arrayIsBase = arrayRegs.Contains(x.MemoryBase.GetFullRegister());
                    var off = arrayIsBase ? x.MemoryIndex : x.MemoryBase;
                    var arrReg = arrayIsBase ? x.MemoryBase : x.MemoryIndex;
                    if (boundsIndexReg != Register.None
                        && InlineWriteBarrier.HasByteOffsetDefinition(graph.Instructions, k, off, boundsIndexReg, arrReg.GetFullRegister()))
                        return true;
                }
                if (x is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register })
                {
                    var dst = x.Op0Register.GetFullRegister();
                    var src = x.Op1Register.GetFullRegister();
                    regExpr[dst] = ExprOf(src);
                    if (valueRegs.Contains(src)) valueRegs.Add(dst); else valueRegs.Remove(dst);
                    if (arrayRegs.Contains(src)) arrayRegs.Add(dst); else arrayRegs.Remove(dst);
                    continue;
                }
                if (x is { Mnemonic: Mnemonic.Xor, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }
                    && x.Op0Register.GetFullRegister() == x.Op1Register.GetFullRegister())
                {
                    regExpr[x.Op0Register.GetFullRegister()] = new ConstExpr(0, ValueKind.I8);
                    valueRegs.Remove(x.Op0Register.GetFullRegister());
                    arrayRegs.Remove(x.Op0Register.GetFullRegister());
                    continue;
                }
                if (x.FlowControl == FlowControl.UnconditionalBranch
                    && x.Op0Kind is OpKind.NearBranch64 or OpKind.NearBranch32
                    && graph.BlockAt(x.NearBranchTarget) is { } target && target != scanBlock)
                {
                    scanBlock = target;
                    scanIndex = target.Start;
                    goto NextBlock;
                }
                // Bounds/null guards on the way to the store branch to a throwing
                // path; the fallthrough is the store path being proven.
                if (x is { Mnemonic: Mnemonic.Cmp, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory }
                    && x.MemoryIndex == Register.None && x.MemoryDisplacement64 == 0x18
                    && arrayRegs.Contains(x.MemoryBase.GetFullRegister())
                    && k + 1 < scanBlock.End && graph.Instructions[k + 1].Mnemonic == Mnemonic.Jae
                    && graph.BlockAt(graph.Instructions[k + 1].NearBranchTarget) is { } boundsTarget
                    && IsThrowingBlock(boundsTarget))
                    boundsIndexReg = x.Op0Register.GetFullRegister();
                if (x.FlowControl == FlowControl.ConditionalBranch
                    && graph.BlockAt(x.NearBranchTarget) is { } guardTarget && IsThrowingBlock(guardTarget))
                    continue;
                if (x.FlowControl != FlowControl.Next) return false;
                if (x.Op0Kind == OpKind.Register && x.Mnemonic is not (Mnemonic.Cmp or Mnemonic.Test))
                {
                    regExpr[x.Op0Register.GetFullRegister()] = null;
                    valueRegs.Remove(x.Op0Register.GetFullRegister());
                    arrayRegs.Remove(x.Op0Register.GetFullRegister());
                }
            }
            return false;
            NextBlock: ;
        }
        return false;
    }

    /// <summary>
    /// True when the value register is proven non-null on the path to the IsInst
    /// call at <paramref name="callIndex"/>: scanning backwards through plain
    /// copies, either a dereference through a register holding the value (field
    /// load/store at any displacement) or a null test branching to a throwing
    /// block is reached with no redefinition of the value since. Calls crossed
    /// backwards drop volatile copies (only nonvolatile holders survive); any
    /// other write to a holder drops that holder. Without this proof the null
    /// case is unaccounted for and the check must stay visible.
    /// </summary>
    private bool ValueProvenNonNull(int callIndex, Register valueReg)
    {
        var holders = new HashSet<Register> { valueReg };
        var factory = new InstructionInfoFactory();
        for (var k = callIndex - 1; k >= Math.Max(0, callIndex - 32) && holders.Count > 0; k--)
        {
            var x = graph.Instructions[k];
            // Null test to a throwing path: test v,v / cmp v,0; je <throw>.
            if (k + 1 < callIndex && graph.Instructions[k + 1].Mnemonic == Mnemonic.Je
                && graph.BlockAt(graph.Instructions[k + 1].NearBranchTarget) is { } nullTarget
                && IsThrowingBlock(nullTarget)
                && ((x is { Mnemonic: Mnemonic.Test, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }
                        && holders.Contains(x.Op0Register.GetFullRegister())
                        && x.Op1Register.GetFullRegister() == x.Op0Register.GetFullRegister())
                    || (x is { Mnemonic: Mnemonic.Cmp, Op0Kind: OpKind.Register }
                        && holders.Contains(x.Op0Register.GetFullRegister())
                        && x.Op1Kind is OpKind.Immediate8to32 or OpKind.Immediate32 && x.GetImmediate(1) == 0)))
                return true;
            // Dereference through a holder proves it non-null on this path.
            if (x.Op0Kind == OpKind.Memory && x.SegmentPrefix == Register.None
                && holders.Contains(x.MemoryBase.GetFullRegister()))
                return true;
            if (x.Op1Kind == OpKind.Memory && x.SegmentPrefix == Register.None
                && holders.Contains(x.MemoryBase.GetFullRegister())
                && x.Mnemonic != Mnemonic.Lea)
                return true;
            if (x.FlowControl is FlowControl.Call or FlowControl.IndirectCall)
            {
                holders.RemoveWhere(r => r is Register.RAX or Register.RCX or Register.RDX
                    or >= Register.R8 and <= Register.R11);
                continue;
            }
            if (x.FlowControl != FlowControl.Next && x.FlowControl != FlowControl.ConditionalBranch)
                return false;
            if (x is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }
                && holders.Contains(x.Op0Register.GetFullRegister()))
            {
                holders.Add(x.Op1Register.GetFullRegister());
                continue;
            }
            foreach (var use in factory.GetInfo(x).GetUsedRegisters())
            {
                if (use.Access is OpAccess.Write or OpAccess.ReadWrite or OpAccess.CondWrite or OpAccess.ReadCondWrite)
                    holders.Remove(use.Register.GetFullRegister());
            }
        }
        return false;
    }

    private bool IsThrowingBlock(NativeBlock block)
    {
        if (block.IsTrap) return true;
        for (var k = block.Start; k < Math.Min(block.End, block.Start + 6); k++)
        {
            var x = graph.Instructions[k];
            if (x.Mnemonic == Mnemonic.Int3) return true;
            if (x.FlowControl is FlowControl.Call or FlowControl.IndirectCall)
                return helperKind is not null && x.Op0Kind is OpKind.NearBranch64 or OpKind.NearBranch32
                    && helperKind(x.NearBranchTarget) is Runtime.RuntimeHelperKind.ThrowHelper
                        or Runtime.RuntimeHelperKind.Raise;
        }
        return false;
    }

    public bool Lift(EmitContext ctx, NativeBlock block, NativeBlock? next, int depth = 0)
    {
        // Proven interface dispatch entry: both arms of the join (fast stub
        // arithmetic and the slow lookup helper) produce the same vtable
        // entry, but the merge at the join drops that provenance. Restore
        // the marker so the entry loads and the tail transfer through it
        // resolve as the interface call they are. Declines when the receiver
        // expression is not a proven reference.
        if (graph.InterfaceEntryJoins.TryGetValue(block.Start, out var entryJoin) && entryJoin.InterfaceType >= 0
            && regs.Get(entryJoin.ReceiverRegister) is { Kind: ValueKind.Ref } receiver
            && receiver is not (MarkerExpr or NativeExpr or ConstExpr)
            && regs.Get(entryJoin.EntryRegister) is not MarkerExpr { Marker: MarkerKind.VTableEntry })
            regs.Set(entryJoin.EntryRegister, new MarkerExpr(MarkerKind.VTableEntry, entryJoin.InterfaceType,
                $"iface_vtable[{entryJoin.Slot}]", receiver,
                new MetadataUsage(0, MetadataUsageKind.MethodDef, entryJoin.Slot)));
        for (var i = block.Start; i < block.End; i++)
        {
            ctx.CheckBudget();
            if (EnvSwitches.IsOn(EnvSwitches.AllocTrace))
                ctx.LastInstructionForm = $"index{i}:depth{depth}:{graph.Instructions[i].Mnemonic}:{graph.Instructions[i].FlowControl}"
                    + $":alloc{(GC.GetAllocatedBytesForCurrentThread() - ctx.AllocatedAtStart) / (1024 * 1024)}MiB";
            VisitedIndices.Add(i);
            regs.CurrentInstructionIndex = i;
            arith.Writer.StoreContext = (graph, block, i);
            if (graph.Elided.Contains(i)) continue;
            var ins = graph.Instructions[i];
            if (graph.TypeTestCaptures.TryGetValue(i, out var capReg))
                _capturedTypeTestObjects[i] = regs.Get(capReg);
            if (TryElideCalleeSave(ins, block)) continue;
            if (branch.Observe(ins)) continue;
            if (loads is not null && LoadMaterializer.WritesMemory(ins) && !IsPureHelperCall(ins)) loads.BeforeMemoryWrite(ctx, block, i);

            if (graph.TypeTestCasts.TryGetValue(i, out var ttc)
                && resolveTypeSig?.Invoke(ttc.Target) is { } castSig)
            {
                var objExpr = ttc.CaptureIndex >= 0 && _capturedTypeTestObjects.TryGetValue(ttc.CaptureIndex, out var captured)
                    ? captured : regs.Get(ttc.Object);
                objExpr.Emit(ctx);
                ctx.IL.Add(CilOpCodes.Castclass, Expr.TypeToken(castSig));
                var castLocal = regs.NewLocal(castSig);
                ctx.IL.Add(CilOpCodes.Stloc, castLocal);
                regs.Set(ttc.Object, new LocalExpr(castLocal));
                regs.RecordNarrowedType(block, objExpr, castSig);
                continue;
            }

            switch (ins.FlowControl)
            {
                case FlowControl.Call or FlowControl.IndirectCall:
                {
                    if (calls.TryEmitDelegateAllocation(ctx, graph, block, i) is var delegateConstructor && delegateConstructor > i)
                    {
                        for (var k = i; k <= delegateConstructor; k++) VisitedIndices.Add(k);
                        i = delegateConstructor;
                        continue;
                    }
                    if (calls.TryEmitInterfaceInvokePair(ctx, graph, block, i) is var indirect && indirect > i)
                    {
                        for (var k = i; k <= indirect; k++) VisitedIndices.Add(k);
                        i = indirect;
                        continue;
                    }
                    if (calls.TryEmitInterfaceDelegate(ctx, graph, block, i) is var constructor && constructor > i)
                    {
                        for (var k = i; k <= constructor; k++) VisitedIndices.Add(k);
                        i = constructor;
                        continue;
                    }
                    var (retUsed, expRet) = InspectReturnUsage(block, i);
                    var expRetType = InspectExpectedReturnType(block, i);
                    calls.ForwardInstructions = graph.Instructions;
                    calls.ForwardIndex = i;
                    calls.ForwardBlockEnd = block.End;
                    calls.ForwardGraph = graph;
                    if (calls.Handle(ctx, ins, (r, _) => regs.Get(r), NextTestsRax(block, i), retUsed, expRet,
                        stelemProven: IsInstStelemProven(block, i, ins), expectedReturnType: expRetType)) return true;   // no-return helper emitted a throw
                    continue;
                }
                case FlowControl.Return:
                    returns.Emit(ctx);
                    return true;
                case FlowControl.ConditionalBranch:
                    if (graph.BlockAt(ins.NearBranchTarget) is { } t)
                    {
                        if (graph.TypeTestBranches.TryGetValue(i, out var ttb)
                            && resolveTypeSig?.Invoke(ttb.Target) is { } targetSig)
                        {
                            var objExpr = ttb.CaptureIndex >= 0 && _capturedTypeTestObjects.TryGetValue(ttb.CaptureIndex, out var captured)
                                ? captured : regs.Get(ttb.Object);
                            if (!t.IsTrap)
                            {
                                branch.BeforeSpill();
                                regs.SpillLiveOut(ctx, block);
                                branch.AfterSpill();
                            }
                            // The success edge proves the tested value's runtime
                            // type; record it so inlined field loads through the
                            // still-object-typed value resolve against the
                            // narrowed type's field map. Both the tested
                            // expression and its spill local (value identity)
                            // are recorded; the tracker drops the narrowing
                            // at joins and clears reload forms at calls.
                            var success = ttb.BranchOnSuccess ? t : graph.BlockAt(ins.NextIP);
                            regs.RecordNarrowedType(success, objExpr, targetSig);
                            if (regs.TryGet(ttb.Object, out var spilled) && spilled is LocalExpr)
                                regs.RecordNarrowedType(success, spilled, targetSig);
                            new IsInstExpr(objExpr, targetSig).Emit(ctx);
                            ctx.IL.Add(ttb.BranchOnSuccess ? CilOpCodes.Brtrue : CilOpCodes.Brfalse, t.Label);
                            continue;
                        }
                        var provenUntaken = !t.IsTrap && ins.ConditionCode == ConditionCode.ne
                            && i > block.Start && !graph.Elided.Contains(i - 1) && branch.HasUnwitnessedZeroTest
                            && graph.Instructions[i - 1] is { Mnemonic: Mnemonic.Test, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register } test
                            && test.Op0Register == test.Op1Register && test.Op0Register == branch.ZeroTestRegister
                            && (_zeroProof ??= new(graph)).IsZeroBefore(i - 1, test.Op0Register);
                        if (!t.IsTrap)
                        {
                            branch.BeforeSpill();
                            regs.SpillLiveOut(ctx, block);
                            branch.AfterSpill();
                        }
                        if (!provenUntaken) branch.EmitConditional(ctx, ins, t, next, isInitPath);
                        if (knownZeroOnEntry is not null && branch.ZeroTestRegister != Register.None && !t.IsTrap)
                        {
                            if (ins.Mnemonic == Mnemonic.Jne && next is { Predecessors.Count: 1 })
                                knownZeroOnEntry[next] = branch.ZeroTestRegister;
                            else if (ins.Mnemonic == Mnemonic.Je && t.Predecessors.Count == 1)
                                knownZeroOnEntry[t] = branch.ZeroTestRegister;
                        }
                    }
                    continue;
                case FlowControl.UnconditionalBranch:
                    if (graph.BlockAt(ins.NearBranchTarget) is null && !graph.TryIndexOf(ins.NearBranchTarget, out _))
                    {
                        // Tail call (jmp to another function): call it, then return its result.
                        // The caller's return address still occupies [rsp], so stack args sit one slot higher.
                        if (EmitTailCall(ctx, ins)) return true;
                        returns.Emit(ctx);
                        return true;
                    }
                    if (!DisableInlineDuplication && graph.BlockAt(ins.NearBranchTarget) is { } dup && !dup.IsTrap && depth < 2
                        && ((inlineJoinBlocks is not null && inlineJoinBlocks.Contains(dup))
                            || (dup.Predecessors.Count > 1 && dup.End - dup.Start <= 25
                                && !graph.HasIncomingStoresToSameScalarSlot(dup)
                                && dup.LiveIn.Any(r => r is not (Register.RSP or Register.RBP) && regs.TryGet(r, out var v) && !RegisterTracker.IsStorable(v)))))
                    {
                        var dupNext = graph.BlockAt(graph.Instructions[dup.End - 1].NextIP);
                        var dupFirst = ctx.IL.Count;
                        regs.EmitEntrySlotPhiStores(ctx, dup);
                        regs.NoteInlineEdge(block, dup);
                        if (!Lift(ctx, dup, dupNext, depth + 1) && dupNext is { IsTrap: false })
                            ctx.IL.Add(AsmResolver.PE.DotNet.Cil.CilOpCodes.Br, dupNext.Label);
                        AnchorInlinedLabel(ctx, dup, dupFirst);
                        return true;
                    }
                    regs.SpillLiveOut(ctx, block);
                    if (graph.BlockAt(ins.NearBranchTarget) is { } u && !u.IsTrap) ctx.IL.Add(AsmResolver.PE.DotNet.Cil.CilOpCodes.Br, u.Label);
                    return true;
                case FlowControl.IndirectBranch when graph.JumpTables.TryGetValue(i, out var jt):
                {
                    regs.SpillLiveOut(ctx, block);
                    Expr.EmitAs(ctx, regs.Get(jt.IndexRegister), ctx.Module.CorLibTypeFactory.Int32);
                    var labels = jt.Targets.Select(va => graph.BlockAt(va)!.Label).ToArray();
                    ctx.IL.Add(AsmResolver.PE.DotNet.Cil.CilOpCodes.Switch, labels);
                    var def = jt.DefaultTargetVa != 0 ? graph.BlockAt(jt.DefaultTargetVa) : null;
                    if (def is not null && !def.IsTrap)
                        ctx.IL.Add(AsmResolver.PE.DotNet.Cil.CilOpCodes.Br, def.Label);
                    else
                        ctx.IL.Add(AsmResolver.PE.DotNet.Cil.CilOpCodes.Br, labels[0]);
                    return true;
                }
                case FlowControl.IndirectBranch when WithTailFrame(() => calls.TryEmitInternalCallTail(ctx, ins, returns.ReturnType)):
                    returns.Emit(ctx);
                    return true;
                case FlowControl.IndirectBranch when ins.Op0Kind == OpKind.Memory
                    || ins.Op0Kind == OpKind.Register && regs.Get(ins.Op0Register) is MarkerExpr { Marker: MarkerKind.VTableEntry }:
                    // Tail call through a vtable / function pointer (jmp [rax+398h], or the folded
                    // jmp [rax+rdx*8+138h] whose index register holds a proven slot constant);
                    // recognised jump tables are handled above.
                    if (EmitTailCall(ctx, ins)) return true;
                    returns.Emit(ctx);
                    return true;
                case FlowControl.IndirectBranch when graph.IsRegisterTailCandidate(i) && regs.RspDelta == 0
                    && WithTailFrame(() => calls.TryEmitDelegateInvocation(ctx, ins, (r, _) => regs.Get(r), tailReturnType: returns.ReturnType)
                        || calls.TryEmitRgctxTailCall(ctx, ins, returns.ReturnType)
                        || calls.TryEmitInlinedPInvokeTail(ctx, ins, returns.ReturnType)):
                    returns.Emit(ctx);
                    return true;
                case FlowControl.Interrupt:
                    // An interrupt that ends the block's live code is a
                    // native trap: control never falls through to the next
                    // block, so the lifted form is a throw, exactly as a
                    // marked trap block emits. An interrupt with live code
                    // after it in the same block is padding between a
                    // noreturn call and its continuation and stays elided.
                    if (i == graph.LastLive(block))
                    {
                        ctx.IL.Add(CilOpCodes.Ldnull);
                        ctx.IL.Add(CilOpCodes.Throw);
                        return true;
                    }
                    continue;
            }

            var conditional = ins.ConditionCode != ConditionCode.None;
            if (conditional && ins.Mnemonic.ToString().StartsWith("Set", StringComparison.Ordinal)) { branch.EmitSet(ctx, ins); continue; }
            if (conditional && ins.Mnemonic.ToString().StartsWith("Cmov", StringComparison.Ordinal))
            {
                if (graph.TypeTestResults.TryGetValue(i, out var ttr)
                    && resolveTypeSig?.Invoke(ttr.Target) is { } cmovTargetSig)
                {
                    var objExpr = ttr.CaptureIndex >= 0 && _capturedTypeTestObjects.TryGetValue(ttr.CaptureIndex, out var captured)
                        ? captured : regs.Get(ttr.Object);
                    regs.Set(ttr.Destination, new IsInstExpr(objExpr, cmovTargetSig));
                    continue;
                }
                branch.EmitCmov(ctx, ins);
                branch.OnRegisterWritten(ins.Op0Register);
                continue;
            }
            if (ins.Mnemonic == Mnemonic.Sbb && branch.EmitSbb(ctx, ins)) continue;
            if (ins.Mnemonic == Mnemonic.Adc && branch.EmitAdc(ctx, ins, arith.Writer)) continue;
            if (graph.IsWin32DummySlotPush(i))
            {
                regs.RspDelta += ArgumentLocations.PointerSize;
                var dummyKey = regs.SlotKey(0);
                arith.Writer.ForgetSlot(dummyKey);
                regs.ClearSlot(dummyKey, "dummy-slot-push");
                continue;
            }
            if (arith.Writer.Win32ArrayCursors?.TryIntercept(ctx, ins) == true)
                continue;
            if (arith.Translate(ctx, ins))
            {
                if ((ins.RflagsModified & IntegerFlags) != 0) branch.NoteResult(ins.OpCount > 0 && ins.Op0Kind == OpKind.Register ? ins.Op0Register : Register.None);
                else if (ins.OpCount > 0 && ins.Op0Kind == OpKind.Register) branch.OnRegisterWritten(ins.Op0Register);
                continue;
            }
            if (ins.Mnemonic is Mnemonic.Nop or Mnemonic.Int3 or Mnemonic.Prefetchw or Mnemonic.Prefetcht0) continue;
            if (ins.FlowControl == FlowControl.IndirectBranch && ins.Op0Kind == OpKind.Register)
            {
                var target = regs.Get(ins.Op0Register);
                var marker = regs.ProvenanceMarker(target);
                var prev = i > 0 ? graph.Instructions[i - 1].Mnemonic.ToString() : "none";
                var prev2 = i > 1 ? graph.Instructions[i - 2].Mnemonic.ToString() : "none";
                Diagnostics.ShapeCounters.Hit(
                    $"jmp-reg-decline:expr={target?.GetType().Name ?? "null"}/{target?.Kind}:marker={(marker is null ? "none" : marker.Marker.ToString())}"
                    + $":marker-base={(marker?.Base is null ? "null" : marker.Base.GetType().Name)}:usage={(marker?.Usage is null ? "none" : marker.Usage.Value.Kind.ToString())}"
                    + $":tail-candidate={(graph.IsRegisterTailCandidate(i) ? 1 : 0)}:rsp-delta={regs.RspDelta}:prev={prev2},{prev}"
                    + $":field={(target is FieldExpr tf ? (tf.Field.Name == "method_code" || tf.Field.Name == "invoke_impl" || tf.Field.Name == "method" ? tf.Field.Name.ToString() : "other-field") : "none")}");
            }
            Unsupported++;
            UnsupportedIndices.Add(i);
            ConversionLog.Record(ctx, $"unsupported instruction at 0x{ins.IP:X}: {ins}");
            if (ins.FlowControl == FlowControl.IndirectBranch && ins.Op0Kind == OpKind.Register)
            {
                // Every tail dispatch declined. The transfer leaves the
                // method, so emit it as visible native residue and return
                // its result; falling through would silently drop the call
                // (only its guard/spill load would remain in the body).
                calls.EmitIndirectTailResidue(ctx, ins, returns.ScalarFloatKind);
                returns.Emit(ctx);
                return true;
            }
            if (ins.Op0Kind == OpKind.Register && ins.OpCount > 0) regs.Set(ins.Op0Register, new NativeExpr(ins.ToString()) { Producer = "unhandled-instruction" });
        }
        if (!DisableInlineDuplication && next is not null && !next.IsTrap && depth < 2
            && ((inlineJoinBlocks is not null && inlineJoinBlocks.Contains(next))
                || (next.Predecessors.Count > 1 && next.End - next.Start <= 25
                    && !graph.IsLoopHeader(next)
                    && !graph.HasIncomingStoresToSameScalarSlot(next)
                    && next.LiveIn.Any(r => r is not (Register.RSP or Register.RBP) && regs.TryGet(r, out var v) && v is MarkerExpr { Marker: MarkerKind.VTableEntry }))))
        {
            var afterNext = graph.BlockAt(graph.Instructions[next.End - 1].NextIP);
            var nextFirst = ctx.IL.Count;
            regs.EmitEntrySlotPhiStores(ctx, next);
            regs.NoteInlineEdge(block, next);
            if (!Lift(ctx, next, afterNext, depth + 1) && afterNext is { IsTrap: false })
                ctx.IL.Add(AsmResolver.PE.DotNet.Cil.CilOpCodes.Br, afterNext.Label);
            AnchorInlinedLabel(ctx, next, nextFirst);
            return true;
        }
        regs.SpillLiveOut(ctx, block);
        return false;
    }

    /// <summary>
    /// Points an inlined join block's label at the copy just emitted. The block is skipped in the main loop, so its
    /// label would otherwise dangle; edges from paths that did not inline it (e.g. a tail branch to the block after
    /// an inlined predecessor) then reach the same code instead of a terminal throw.
    /// </summary>
    private static void AnchorInlinedLabel(EmitContext ctx, NativeBlock block, int firstInstruction)
    {
        if (block.Label.Instruction is null && ctx.IL.Count > firstInstruction)
            block.Label.Instruction = ctx.IL[firstInstruction];
    }

    /// <summary>Inspects the next few instructions after a call to see whether its return register is consumed.</summary>
    private (bool? ReturnUsed, ValueKind? ExpectedKind) InspectReturnUsage(NativeBlock block, int i)
    {
        for (var k = i + 1; k < Math.Min(block.End, i + 8); k++)
        {
            var x = graph.Instructions[k];
            if (x.Op1Kind == OpKind.Register && x.Op1Register.GetFullRegister() == Register.ZMM0)
                return (true, ValueKind.R4);
            if (x.Op0Kind == OpKind.Register && x.Op0Register.GetFullRegister() == Register.ZMM0
                && x.Mnemonic is Mnemonic.Ucomiss or Mnemonic.Ucomisd or Mnemonic.Comiss or Mnemonic.Comisd
                    or Mnemonic.Addss or Mnemonic.Addsd or Mnemonic.Subss or Mnemonic.Subsd
                    or Mnemonic.Mulss or Mnemonic.Mulsd or Mnemonic.Divss or Mnemonic.Divsd)
                return (true, ValueKind.R4);

            var writesRax = x.Op0Kind == OpKind.Register && x.Op0Register.GetFullRegister() == Register.RAX;
            var overwritesRax = writesRax && (
                (x.Mnemonic == Mnemonic.Xor && x.Op1Kind == OpKind.Register && x.Op1Register.GetFullRegister() == Register.RAX)
                || (x.Mnemonic is Mnemonic.Mov or Mnemonic.Movzx or Mnemonic.Movsx or Mnemonic.Lea
                    && !(x.Op1Kind == OpKind.Register && x.Op1Register.GetFullRegister() == Register.RAX)
                    && !(x.Op1Kind == OpKind.Memory && (x.MemoryBase.GetFullRegister() == Register.RAX || x.MemoryIndex.GetFullRegister() == Register.RAX))));
            if (overwritesRax)
                return (false, null);

            if ((x.Op1Kind == OpKind.Register && x.Op1Register.GetFullRegister() == Register.RAX)
                || (x.Mnemonic == Mnemonic.Push && x.Op0Kind == OpKind.Register && x.Op0Register.GetFullRegister() == Register.RAX)
                || (x.Mnemonic is Mnemonic.Test or Mnemonic.Cmp && (
                    (x.Op0Kind == OpKind.Register && x.Op0Register.GetFullRegister() == Register.RAX)
                    || (x.Op1Kind == OpKind.Register && x.Op1Register.GetFullRegister() == Register.RAX))))
                return (true, ValueKind.I8);

            if (x.Mnemonic is Mnemonic.Call or Mnemonic.Jmp or Mnemonic.Ret or Mnemonic.Retf)
                break;
        }
        return (null, null);
    }

    private TypeSignature? InspectExpectedReturnType(NativeBlock block, int i)
    {
        if (regs.Mem is not { } mem) return null;
        long? spillDisp = null;
        Register spillBase = Register.None;
        Register eaxCopy = Register.RAX;
        Register thisAliasReg = Register.None;
        for (var k = i + 1; k < Math.Min(block.End, i + 6); k++)
        {
            if (graph.Elided.Contains(k)) continue;
            var x = graph.Instructions[k];
            if (x.Mnemonic == Mnemonic.Add && x.Op0Kind == OpKind.Register && x.Op0Register is Register.ESP or Register.RSP)
                continue;
            if (ArgumentLocations.Abi == NativeAbi.Win32
                && x.Mnemonic == Mnemonic.Mov && x.Op0Kind == OpKind.Register && x.Op1Kind == OpKind.Memory
                && x.MemoryBase == Register.EBP && x.MemoryIndex == Register.None
                && x.SegmentPrefix == Register.None && unchecked((int)x.MemoryDisplacement32) == 8)
            {
                thisAliasReg = x.Op0Register.GetFullRegister();
                continue;
            }
            if (x.Mnemonic == Mnemonic.Mov && x.Op0Kind == OpKind.Memory && x.Op1Kind == OpKind.Register
                && x.Op1Register.GetFullRegister() == eaxCopy
                && x.MemoryIndex == Register.None && x.SegmentPrefix == Register.None)
            {
                if (ArgumentLocations.Abi == NativeAbi.Win32
                    && thisAliasReg != Register.None && x.MemoryBase.GetFullRegister() == thisAliasReg)
                {
                    var thisDisp = unchecked((int)x.MemoryDisplacement32);
                    if (calls.FindCurrentInstanceFieldType(thisDisp) is { } thisFieldType)
                        return thisFieldType;
                }
                if (x.MemoryBase is not (Register.None or Register.RSP or Register.ESP or Register.RBP or Register.EBP)
                    && regs.TryGet(x.MemoryBase, out var baseExpr)
                    && baseExpr.Kind == ValueKind.Ref && baseExpr.Type is { } baseType
                    && mem.TypeDefOf(baseType) is var td and >= 0)
                {
                    var disp = unchecked((long)x.MemoryDisplacement64);
                    if (ArgumentLocations.PointerSize == 4 && disp > int.MaxValue) disp = unchecked((int)x.MemoryDisplacement32);
                    if (mem.FindInstanceFieldType(td, disp, baseType) is { } fieldType)
                        return fieldType;
                }
                else if (ArgumentLocations.Abi == NativeAbi.Win32 && spillDisp is null
                    && x.MemoryBase is Register.EBP or Register.ESP
                    && x.MemorySize == MemorySize.UInt32)
                {
                    spillBase = x.MemoryBase;
                    spillDisp = unchecked((int)x.MemoryDisplacement32);
                    break;
                }
            }
            if (x.Mnemonic == Mnemonic.Mov && x.Op0Kind == OpKind.Register && x.Op1Kind == OpKind.Register
                && x.Op1Register.GetFullRegister() == eaxCopy)
            {
                eaxCopy = x.Op0Register.GetFullRegister();
                continue;
            }
            if (x.FlowControl != FlowControl.Next) break;
            if (x.OpCount > 0 && x.Op0Kind == OpKind.Register && x.Op0Register.GetFullRegister() == eaxCopy)
                break;
        }
        if (ArgumentLocations.Abi == NativeAbi.Win32 && spillDisp is { } sd)
        {
            Register addrReg = Register.None;
            for (var k = i + 1; k < Math.Min(block.End, i + 20); k++)
            {
                if (graph.Elided.Contains(k)) continue;
                var x = graph.Instructions[k];
                if (x.Mnemonic == Mnemonic.Lea && x.Op0Kind == OpKind.Register && x.Op1Kind == OpKind.Memory
                    && x.MemoryBase == spillBase && x.MemoryIndex == Register.None
                    && x.SegmentPrefix == Register.None && unchecked((int)x.MemoryDisplacement32) == sd)
                {
                    addrReg = x.Op0Register.GetFullRegister();
                    continue;
                }
                if (x.FlowControl == FlowControl.Call && x.Op0Kind is OpKind.NearBranch32 or OpKind.NearBranch64)
                {
                    if (addrReg != Register.None && calls.UniqueDeclaringStructType(x.NearBranchTarget) is { } structType)
                        return structType;
                    break;
                }
                if (x.FlowControl != FlowControl.Next) break;
            }
        }
        return null;
    }

    /// <summary>
    /// Runs tail-call dispatch with the frame depth shifted by one pointer
    /// slot: a tail jump reuses the caller's frame, so the return address
    /// still occupies [rsp] and the target's stack arguments sit one slot
    /// higher than at a call instruction (Win64 position 4 at [rsp+0x28],
    /// not [rsp+0x20]; SysV stack position 0 at [rsp+8], not [rsp]).
    /// Shifting RspDelta makes every SlotKey-based argument read during
    /// dispatch resolve to the slot the target will actually read.
    /// </summary>
    private bool WithTailFrame(Func<bool> dispatch)
    {
        if (ArgumentLocations.Abi == NativeAbi.Wasm32
            || EnvSwitches.IsOn(EnvSwitches.NoTailFrame)) return dispatch();
        regs.RspDelta -= ArgumentLocations.PointerSize;
        try { return dispatch(); }
        finally { regs.RspDelta += ArgumentLocations.PointerSize; }
    }

    private bool EmitTailCall(EmitContext ctx, in Instruction ins)
    {
        var tail = ins;
        return WithTailFrame(() =>
        {
            if (tail.FlowControl == FlowControl.IndirectBranch
                && calls.TryEmitDelegateInvocation(ctx, tail, (r, _) => regs.Get(r), tailReturnType: returns.ReturnType))
                return false;
            calls.ForwardIndex = -1;   // a tail jump has no same-block later use
            return calls.Handle(ctx, tail, (r, _) => regs.Get(r), tailFloatKind: returns.ScalarFloatKind);
        });
    }
}
