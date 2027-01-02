using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Iced.Intel;
using Il2CppStudio.Core.Diagnostics;
using Region = Il2CppStudio.Core.Lifting.AsyncHandler.Region;

namespace Il2CppStudio.Core.Lifting;

public static partial class HandlerRegionEmitter
{
    private static void EmitCompletion(List<CilInstruction> handler, AsyncHandler completion, CilLocalVariable exception)
    {
        handler.Add(new CilInstruction(CilOpCodes.Stloc, exception));
        handler.Add(new CilInstruction(CilOpCodes.Ldarg_0));
        handler.Add(new CilInstruction(CilOpCodes.Ldc_I4, -2));
        handler.Add(new CilInstruction(CilOpCodes.Stfld, completion.State));
        handler.Add(new CilInstruction(CilOpCodes.Ldarg_0));
        handler.Add(new CilInstruction(CilOpCodes.Ldflda, completion.Builder));
        handler.Add(new CilInstruction(CilOpCodes.Ldloc, exception));
        handler.Add(new CilInstruction(CilOpCodes.Call, completion.SetException));
        // The native continuation overwrites EAX.
        if (completion.SetException.Name == "TrySetException") handler.Add(new CilInstruction(CilOpCodes.Pop));
    }

    // Preserve native layout. Build a separate instruction list without
    // touching existing labels, locals or EH until every region checks out.
    private static string? EmitTree(CilMethodBody body, BlockGraph graph, HandlerRegionInput input, ulong imageBase,
        IReadOnlyList<NativeBlock> order, Dictionary<NativeBlock, List<CilInstruction>> segments,
        IReadOnlyDictionary<NativeBlock, BlockEntrySnapshot> snapshots, IReadOnlySet<NativeBlock> inlined,
        TypeSignature? returnType)
    {
        var plan = input.Plan;
        var completion = plan.Async!;
        var regions = completion.Regions;
        if (body.ExceptionHandlers.Count != 0 || inlined.Count != 0 || graph.HasUnresolvedIndirectBranch
            || !graph.Blocks.Where(b => !b.IsPadding).SequenceEqual(order)) return "layout";
        if (plan.Ops.Count != 0 || returnType?.FullName != "System.Void"
            || !SignatureComparer.Default.Equals(input.CatchType, completion.SetException.Signature!.ParameterTypes[0]))
            return "identity";
        if (graph.BlockAt(imageBase + plan.ContinuationRva) is not { IsTrap: false } exit
            || !segments.TryGetValue(exit, out var tail) || !snapshots.ContainsKey(exit)
            || tail.Where(i => i.OpCode.Code != CilCode.Nop).ToArray() is not [{ OpCode.Code: CilCode.Ret }])
            return "exit";

        var targets = new Dictionary<CilInstruction, NativeBlock>(ReferenceEqualityComparer.Instance);
        foreach (var b in order)
        {
            if (segments[b] is not [{ OpCode.Code: CilCode.Nop } first, ..]
                || !ReferenceEquals(first, b.Label.Instruction) || !targets.TryAdd(first, b)) return "anchor";
        }
        var entries = new Dictionary<Region, CilInstructionLabel>();
        var starts = new Dictionary<Region, CilInstructionLabel>();
        var cleanupBodies = new Dictionary<NativeBlock, CilInstruction[]>();
        foreach (var r in regions)
        {
            if (graph.BlockAt(imageBase + r.Start) is not { } start || !segments.ContainsKey(start)
                || !snapshots.ContainsKey(start) || graph.BlockAt(imageBase + r.End) is not { } end || !segments.ContainsKey(end))
                return "boundary";
            entries[r] = new CilInstructionLabel(new CilInstruction(CilOpCodes.Nop));
            starts[r] = new CilInstructionLabel(new CilInstruction(CilOpCodes.Nop));
            if (r.Finally is not { } cleanup) continue;
            // Move the normal copy into the finally. The original block
            // label remains the continuation, now just an empty landing pad.
            if (graph.Instructions[end.End - 1].NextIP != imageBase + cleanup.Resume
                || end.LiveOut.Contains(Register.RAX)
                || segments[end].Where(i => i.OpCode.Code != CilCode.Nop).ToArray()
                    is not [{ OpCode.Code: CilCode.Ldarg_0 } load, var value, { OpCode.Code: CilCode.Stfld } store]
                || !value.IsLdcI4() || value.GetLdcI4Constant() != cleanup.Value
                || !ReferenceEquals(store.Operand, cleanup.Field)) return "finally-copy";
            cleanupBodies[end] = [load, value, store, new CilInstruction(CilOpCodes.Endfinally)];
        }

        bool Contains(Region r, NativeBlock block) => block.Va >= imageBase + r.Start && block.Va < imageBase + r.End;
        // A leave may exit several scopes. A new scope can be entered only
        // by falling through its own nop, never directly into a protected PC.
        string? Edge(NativeBlock from, NativeBlock to, out bool leave, out CilInstructionLabel label)
        {
            leave = false;
            label = to.Label;
            foreach (var r in regions)
            {
                var sourceInside = Contains(r, from);
                var targetInside = Contains(r, to);
                if (r.Finally is not null && to.Va == imageBase + r.End && !sourceInside) return "finally-entry";
                if (sourceInside && !targetInside)
                {
                    if (r.Finally is not null && to.Va != imageBase + r.End) return "finally-bypass";
                    leave = true;
                }
                if (!sourceInside && targetInside)
                {
                    if (to.Va != imageBase + r.Start) return "entry";
                    if (ReferenceEquals(label, to.Label)) label = entries[r];
                }
            }
            if (leave && !from.Successors.Contains(to)) return "leave-target";
            return null;
        }

        var rebuilt = new List<CilInstruction>();
        var handlers = new List<(CilExceptionHandler Handler, int End)>();
        var locals = new List<CilLocalVariable>();
        var catches = new List<CilInstruction>();
        var cleanups = new List<CilInstruction>();
        for (var index = 0; index < order.Count; index++)
        {
            var block = order[index];
            var rva = block.Va - imageBase;
            // Reverse preorder closes children before parents, including
            // when several protected ranges end at exactly the same IP.
            foreach (var region in regions.Reverse().Where(r => r.End == rva))
            {
                var at = rebuilt.Count;
                if (region.Finally is not null)
                {
                    rebuilt.AddRange(cleanupBodies[block]);
                    cleanups.Add(rebuilt[at]);
                }
                else
                {
                    var local = new CilLocalVariable(input.CatchType);
                    locals.Add(local);
                    EmitCompletion(rebuilt, completion, local);
                    rebuilt.Add(new CilInstruction(CilOpCodes.Leave, exit.Label));
                    catches.Add(rebuilt[at]);
                }
                var handlerStart = rebuilt[at].CreateLabel();
                handlers.Add((new CilExceptionHandler
                {
                    HandlerType = region.Finally is null ? CilExceptionHandlerType.Exception : CilExceptionHandlerType.Finally,
                    ExceptionType = region.Finally is null ? input.CatchType.ToTypeDefOrRef() : null,
                    TryStart = starts[region], TryEnd = handlerStart, HandlerStart = handlerStart,
                }, rebuilt.Count));
            }
            foreach (var r in regions.Where(r => r.Start == rva))
            {
                rebuilt.Add(entries[r].Instruction!);
                rebuilt.Add(starts[r].Instruction!);
            }
            if (cleanupBodies.ContainsKey(block)) rebuilt.Add(segments[block][0]);
            else foreach (var ins in segments[block])
            {
                if (ins.OpCode.Code is CilCode.Switch or CilCode.Leave or CilCode.Leave_S or CilCode.Rethrow or CilCode.Endfinally)
                    return "transfer";
                if (ins.OpCode.Code == CilCode.Ret && Contains(regions[0], block)) return "ret-in-try";
                if (ins.OpCode.FlowControl is not (CilFlowControl.Branch or CilFlowControl.ConditionalBranch))
                {
                    rebuilt.Add(ins);
                    continue;
                }
                if (ins.Operand is not CilInstructionLabel { Instruction: { } target }
                    || !targets.TryGetValue(target, out var dest)) return "branch-target";
                if (Edge(block, dest, out var leave, out var label) is { } error) return error;
                if (!leave) rebuilt.Add(new CilInstruction(ins.OpCode, label));
                else if (ins.OpCode.Code == CilCode.Br) rebuilt.Add(new CilInstruction(CilOpCodes.Leave, label));
                else if (ins.OpCode.Code is CilCode.Brtrue or CilCode.Brfalse)
                {
                    var skip = new CilInstruction(CilOpCodes.Nop);
                    rebuilt.Add(new CilInstruction(ins.OpCode.Code == CilCode.Brtrue ? CilOpCodes.Brfalse : CilOpCodes.Brtrue,
                        skip.CreateLabel()));
                    rebuilt.Add(new CilInstruction(CilOpCodes.Leave, label));
                    rebuilt.Add(skip);
                }
                else return "conditional-exit";
            }
            if (rebuilt[^1].OpCode.Code is CilCode.Br or CilCode.Leave or CilCode.Throw or CilCode.Ret) continue;
            if (index + 1 >= order.Count) return "fallthrough";
            if (Edge(block, order[index + 1], out var exits, out var next) is { } reason) return reason;
            if (exits) rebuilt.Add(new CilInstruction(CilOpCodes.Leave, next));
        }
        var analysis = AnalyzeStack(rebuilt, catches, starts.Values.Select(l => l.Instruction!).ToArray(), returnType, cleanups);
        if (analysis.Leaves.Any(l => l.Depth != 0)) return "stack-nonempty-leave";
        if (!analysis.Ok) return "stack-" + analysis.Detail.Split(':')[0];
        if (analysis.Depth.Any(d => d < 0)) return "unreachable";
        foreach (var (handler, end) in handlers) handler.HandlerEnd = rebuilt[end].CreateLabel();
        body.Instructions.Clear();
        foreach (var ins in rebuilt) body.Instructions.Add(ins);
        foreach (var local in locals) body.LocalVariables.Add(local);
        foreach (var (handler, _) in handlers) body.ExceptionHandlers.Add(handler);
        ShapeCounters.Hit("async:eh:emitted:setexception");
        ShapeCounters.Hit(cleanups.Count == 0 ? "async:eh:emitted:nested-catch" : "async:eh:emitted:nested-finally");
        return null;
    }
}
