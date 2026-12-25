using Iced.Intel;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Registration;
using Il2CppStudio.Core.Lifting.Runtime;

namespace Il2CppStudio.Core.Lifting;

/// <summary>
/// Catch-typing evidence recovered from handler-funclet dispatch code.
/// The native exception metadata names where a catch funclet lives and
/// where the wrapper object is stored, never the managed catch type:
/// that typing is the assignable-from test sequence inside the funclet
/// (a TypeInfo global tested against the exception object's klass, in
/// source order, rethrowing when no clause matches). This analyzer
/// proves that sequence or declines with a generic reason; it emits
/// nothing. Emission additionally needs the funclet body lifted with
/// parent-frame locals, the exception local, leave/continuation routing
/// and filter absence, so a proven dispatch alone never licenses a
/// catch clause (a typed catch that swallows what the native dispatch
/// rethrows would invent semantics, and filters must never flatten).
/// </summary>
public sealed record ExceptionDispatchEvidence(
    IReadOnlyList<MetadataUsage> CatchTypeUsages,
    int AssignableTestCalls,
    bool HierarchyTest,
    bool CatchSlotLoad,
    bool RethrowPath,
    bool ContinuationBranch,
    string DeclineReason)
{
    /// <summary>
    /// The narrowest dispatch proof: exactly one catch type, tested once,
    /// with the catch-object slot read and a rethrow path for non-matches.
    /// Anything wider (multiple clauses, filters, unproven test helper)
    /// declines until its own proof exists.
    /// </summary>
    public bool IsProvenSingleCatch =>
        DeclineReason == "none" && CatchTypeUsages.Count == 1 && AssignableTestCalls == 1
        && CatchSlotLoad && RethrowPath;
}

public static class ExceptionDispatchRecovery
{
    private const long TypeHierarchyDepthOffset = 0x130;
    private const long TypeHierarchyOffset = 0xC8;

    /// <summary>
    /// Scans one catch funclet's instructions for dispatch evidence.
    /// <paramref name="tryGetUsage"/> resolves a global address to its
    /// metadata usage; <paramref name="helperKind"/> classifies call
    /// targets. Generic shapes only leave this method (counter keys and
    /// decline reasons name no type, method or address).
    /// </summary>
    public static ExceptionDispatchEvidence Analyze(
        IReadOnlyList<Instruction> instructions,
        X64CatchClause clause,
        Func<ulong, MetadataUsage?> tryGetUsage,
        Func<ulong, RuntimeHelperKind> helperKind,
        ulong imageBase = 0)
    {
        var catchTypes = new List<MetadataUsage>();
        var testCalls = 0;
        var hierarchy = false;
        var catchSlot = false;
        var rethrow = false;
        var continuation = false;
        var dispatchBranchIndex = -1;
        var callKinds = new List<string>();

        for (var i = 0; i < instructions.Count; i++)
        {
            var ins = instructions[i];
            if (ins.IsIPRelativeMemoryOperand
                && tryGetUsage(ins.IPRelativeMemoryAddress) is { } anyUsage)
            {
                if (ShapeCounters.Enabled)
                {
                    ShapeCounters.Hit($"eh-dispatch-usage:{anyUsage.Kind}:{ins.Mnemonic}");
                    var context = string.Join("-", instructions.Skip(i).Take(7)
                        .Select(x => x.Mnemonic.ToString()));
                    ShapeCounters.Hit($"eh-dispatch-type-context:{context}");
                }
                if (anyUsage.Kind == MetadataUsageKind.TypeInfo
                    && ins.Mnemonic is Mnemonic.Mov or Mnemonic.Lea or Mnemonic.Cmp)
                    catchTypes.Add(anyUsage);
            }
            if (ins.Op0Kind == OpKind.Memory || ins.Op1Kind == OpKind.Memory)
            {
                var disp = (long)ins.MemoryDisplacement64;
                if (disp is TypeHierarchyDepthOffset or TypeHierarchyOffset) hierarchy = true;
                // The wrapper object lives in the parent frame at the
                // clause's catch-object displacement; a load through a
                // frame register at that displacement is the slot read.
                if (clause.CatchObjectDisplacement != 0
                    && disp == clause.CatchObjectDisplacement
                    && ins.MemoryBase is Register.RBP or Register.RSP or Register.RDX
                    && ins.Mnemonic == Mnemonic.Mov)
                    catchSlot = true;
            }
            if (ins.FlowControl == FlowControl.Call
                && ins.Op0Kind is OpKind.NearBranch64 or OpKind.NearBranch32)
            {
                var kind = helperKind(ins.NearBranchTarget);
                callKinds.Add(kind.ToString());
                // An assignable test is a boolean call whose result is
                // tested immediately; the helper family that performs it
                // is not otherwise identified, so the shape (call, test
                // of the result register, conditional branch) is the
                // evidence, crossed with a TypeInfo load before it.
                // The test result may be materialised (mov/setcc/cmov)
                // before the branch, so the proof window is call, then a
                // test of the result within three instructions and a
                // conditional branch within four after the test.
                for (var t = i + 1; t < instructions.Count && t <= i + 3; t++)
                {
                    if (instructions[t].Mnemonic != Mnemonic.Test) continue;
                    for (var b = t + 1; b < instructions.Count && b <= t + 4; b++)
                        if (instructions[b].FlowControl == FlowControl.ConditionalBranch)
                        {
                            testCalls++;
                            if (dispatchBranchIndex < 0) dispatchBranchIndex = b;
                            break;
                        }
                    break;
                }
                if (kind is RuntimeHelperKind.Raise or RuntimeHelperKind.ThrowHelper)
                    rethrow = true;
                // Rethrow shape, independent of helper classification: the
                // no-match path raises the exception local itself, so the
                // call is fed by a catch-object slot load and a lea (the
                // raise site's method argument), sits behind the dispatch
                // branch, and is followed only by funclet epilogue padding
                // (the call does not return into handler code). A call
                // raising some other object, or returning into a body,
                // does not match and keeps declining.
                if (!rethrow && dispatchBranchIndex >= 0 && i > dispatchBranchIndex
                    && clause.CatchObjectDisplacement != 0)
                {
                    var slotLoad = false;
                    var leaArg = false;
                    for (var j = Math.Max(0, i - 4); j < i; j++)
                    {
                        var x = instructions[j];
                        if (x.Mnemonic == Mnemonic.Mov
                            && (x.Op0Kind == OpKind.Memory || x.Op1Kind == OpKind.Memory)
                            && x.MemoryBase is Register.RBP or Register.RSP or Register.RDX
                            && ((long)x.MemoryDisplacement64 == clause.CatchObjectDisplacement
                                // The exception local store into the parent
                                // frame precedes the raise call; the catch
                                // slot itself was already read for dispatch.
                                || x.Op0Kind == OpKind.Memory))
                            slotLoad = true;
                        if (x.Mnemonic == Mnemonic.Lea && x.IsIPRelativeMemoryOperand)
                            leaArg = true;
                    }
                    var epilogue = i + 1 >= instructions.Count
                        || instructions[i + 1].Mnemonic is Mnemonic.Nop or Mnemonic.Int3
                        || instructions.Skip(i + 1).Take(3).All(x =>
                            x.Mnemonic is Mnemonic.Add or Mnemonic.Pop or Mnemonic.Ret
                            or Mnemonic.Mov or Mnemonic.Nop);
                    if (slotLoad && leaArg && epilogue)
                    {
                        rethrow = true;
                        ShapeCounters.Hit("eh-rethrow-shape:slot-lea-epilogue");
                    }
                    else if (ShapeCounters.Enabled)
                    {
                        var movForm = "none";
                        for (var j = Math.Max(0, i - 4); j < i; j++)
                        {
                            var x = instructions[j];
                            if (x.Mnemonic != Mnemonic.Mov
                                || x.Op0Kind != OpKind.Memory && x.Op1Kind != OpKind.Memory) continue;
                            var disp = (long)x.MemoryDisplacement64;
                            movForm = $"{(x.Op0Kind == OpKind.Memory ? "store" : "load")}"
                                + $":base{x.MemoryBase}:disp{(disp == clause.CatchObjectDisplacement ? "catchslot" : disp == 0 ? "0" : "other")}";
                        }
                        ShapeCounters.Hit(
                            $"eh-rethrow-decline:slot{(slotLoad ? "yes" : "no")}:lea{(leaArg ? "yes" : "no")}"
                            + $":epilogue{(epilogue ? "yes" : "no")}:mov={movForm}:kind={kind}");
                    }
                }
            }
            if (clause.ContinuationRvas is { Count: > 0 } continuations
                && ins.FlowControl is FlowControl.UnconditionalBranch or FlowControl.ConditionalBranch
                && ins.Op0Kind is OpKind.NearBranch64 or OpKind.NearBranch32
                && continuations.Any(c => ins.NearBranchTarget == imageBase + c))
                continuation = true;
        }

        var decline =
            instructions.Count == 0 ? "no-instructions"
            : catchTypes.Count == 0 ? "no-catch-type"
            : catchTypes.Count > 1 ? "multi-catch"
            : testCalls == 0 && !hierarchy ? "no-assignable-test"
            : testCalls > 1 ? "multi-test"
            : !catchSlot ? "no-catch-slot"
            : !rethrow ? "no-rethrow"
            : "none";
        var evidence = new ExceptionDispatchEvidence(
            catchTypes, testCalls, hierarchy, catchSlot, rethrow, continuation, decline);
        if (ShapeCounters.Enabled)
        {
            ShapeCounters.Hit(
                $"eh-dispatch:types{Math.Min(catchTypes.Count, 4)}:tests{Math.Min(testCalls, 4)}"
                + $":hierarchy{(hierarchy ? "yes" : "no")}:slot{(catchSlot ? "yes" : "no")}"
                + $":rethrow{(rethrow ? "yes" : "no")}:continuation{(continuation ? "yes" : "no")}"
                + $":decline={decline}");
            foreach (var kind in callKinds.Distinct(StringComparer.Ordinal))
                ShapeCounters.Hit($"eh-dispatch-call:{kind}");
            // Funclet-body shape for the lifting slice: call-site contexts,
            // branch-target classes and the tail form, generic only. This
            // sizes the rethrow-helper classification (a null/null throw
            // call is a different shape from a raise of the exception
            // local) and whether the handler body is inside the funclet,
            // behind a continuation, or both.
            for (var i = 0; i < instructions.Count; i++)
            {
                var ins = instructions[i];
                if (ins.FlowControl == FlowControl.Call
                    && ins.Op0Kind is OpKind.NearBranch64 or OpKind.NearBranch32)
                {
                    var before = string.Join("-", instructions.Skip(Math.Max(0, i - 4)).Take(Math.Min(4, i))
                        .Select(x => x.Mnemonic.ToString()));
                    var after = string.Join("-", instructions.Skip(i + 1).Take(3)
                        .Select(x => x.Mnemonic.ToString()));
                    ShapeCounters.Hit(
                        $"eh-funclet-call:{helperKind(ins.NearBranchTarget)}:before={before}:after={after}");
                }
                if (ins.FlowControl is FlowControl.UnconditionalBranch or FlowControl.ConditionalBranch
                    && ins.Op0Kind is OpKind.NearBranch64 or OpKind.NearBranch32)
                {
                    var target = ins.NearBranchTarget;
                    var cls = clause.ContinuationRvas?.Any(c => target == imageBase + c) == true
                        ? "continuation"
                        : instructions.Any(x => x.IP == target) ? "internal" : "external";
                    ShapeCounters.Hit($"eh-funclet-branch:{ins.FlowControl}:{cls}");
                }
            }
            if (catchTypes.Count == 1)
            {
                var seq = string.Join("-", instructions.Select(ins =>
                    ins.Mnemonic + (ins.Op0Kind == OpKind.Memory ? "[m]"
                        : ins.Op1Kind == OpKind.Memory ? "m" : "")));
                ShapeCounters.Hit($"eh-funclet-seq:{seq}");
            }
            var tail = string.Join("-", instructions.TakeLast(6).Select(ins => ins.Mnemonic.ToString()));
            ShapeCounters.Hit($"eh-funclet-tail:{tail}:insns{Math.Min(instructions.Count, 64)}");
            var head = string.Join("-", instructions.Take(8).Select(ins => ins.Mnemonic.ToString()));
            ShapeCounters.Hit(
                $"eh-dispatch-head:{head}:insns{(instructions.Count <= 8 ? "small" : instructions.Count <= 32 ? "mid" : "large")}");
        }
        return evidence;
    }
}
