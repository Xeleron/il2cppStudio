using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Iced.Intel;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Disassembly;
using Il2CppStudio.Core.Lifting.Runtime;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Core.Lifting;

internal sealed partial record AsyncHandler
{
    // Preorder. All catches have independently proven the same typed call
    // and terminal PC. They must still be emitted separately: the parent
    // also protects calls made by its child handler.
    internal sealed record Region(uint Start, uint End, Region? Parent, Cleanup? Finally = null);
    internal sealed record Cleanup(uint Resume, FieldDefinition Field, int Value);

    internal static bool RequiresTree(X64ExceptionInfo eh)
    {
        if (eh.UnwindActions.Any(a => a.ActionRva != 0)) return true;
        var high = -1;
        foreach (var block in eh.TryBlocks.OrderBy(t => t.TryLow))
        {
            if (block.TryLow <= high) return true;
            high = block.CatchHigh;
        }
        return false;
    }

    private static string? PlanTree(MethodDefinition method, Func<FieldDefinition, int> offset,
        X64ExceptionInfo eh, string? wrapper, DisassembledFunction parent, DisassembledFunction funclet, ulong imageBase,
        Func<ulong, MetadataUsage?> usage, Func<int, TypeSignature> typeOf,
        Func<ulong, MetadataUsage?, IMethodDefOrRef?> resolve, Func<ulong, bool> assignableFrom,
        Func<ulong, RuntimeHelperKind> helper, out HandlerEmissionPlan? plan, Func<uint, DisassembledFunction>? decode)
    {
        plan = null;
        const string prefix = "regions:nested:";
        if (eh.TryBlocks.Count is 0 or > 32) return prefix + "size";
        if (eh.TryBlocks.Any(b => b.Catches is not [{ HandlerRva: > 0 }])) return prefix + "clauses";
        var first = eh.TryBlocks[0].Catches[0];
        var actions = eh.UnwindActions;
        if (actions.Where((a, i) => a.ToState < -1 || a.ToState >= i).Any()) return prefix + "unwind-chain";
        if (actions.Any(a => a.ActionRva != 0 && !a.IsFrameHandler)) return prefix + "finally-abi";
        if (actions.Count > 0 && actions.Count != eh.MaxState + 1) return prefix + "unwind-count";
        var blocks = eh.TryBlocks.OrderBy(b => b.TryLow).ToArray();
        var stack = new Stack<X64TryBlock>();
        var nodes = new Dictionary<X64TryBlock, Region>();
        var ips = eh.IpStates;
        var boundaries = parent.Instructions.Select(i => i.IP).ToHashSet();
        if (ips.Count < 2 || ips[^1].State != -1
            || ips.Any(ip => ip.State < -1 || ip.State > eh.MaxState || !boundaries.Contains(imageBase + ip.IpRva))
            || ips.Zip(ips.Skip(1)).Any(p => p.First.IpRva >= p.Second.IpRva))
            return prefix + "ip-map";
        foreach (var b in blocks)
        {
            if (b.TryLow < 0 || b.TryHigh < b.TryLow || b.CatchHigh <= b.TryHigh || b.CatchHigh > eh.MaxState)
                return prefix + "state-bounds";
            while (stack.TryPeek(out var previous) && previous.CatchHigh < b.TryLow) stack.Pop();
            if (stack.TryPeek(out var enclosing))
            {
                if (b.TryLow == enclosing.TryLow) return prefix + "ambiguous-state";
                if (b.TryLow > enclosing.TryHigh) return prefix + "catch-state";
                if (b.CatchHigh > enclosing.TryHigh) return prefix + "crossing-state";
                if (actions.Count > 0 && (actions[b.TryLow].ToState < enclosing.TryLow
                    || actions[b.TryHigh + 1].ToState != actions[b.TryLow].ToState))
                    return prefix + "unwind-parent";
            }
            else if (nodes.Count != 0) return prefix + "multiple-roots";
            if (ips.Any(ip => ip.State > b.TryHigh && ip.State <= b.CatchHigh)) return prefix + "handler-in-parent";
            if (eh.ProtectedRanges(b) is not [var range] || range.StartRva >= range.EndRva)
                return prefix + "split-range";
            var outer = enclosing is null ? null : nodes[enclosing];
            if (outer is not null && (range.StartRva < outer.Start || range.EndRva > outer.End))
                return prefix + "range-containment";
            nodes.Add(b, new Region(range.StartRva, range.EndRva, outer));
            stack.Push(b);
        }

        var regions = blocks.Select(b => nodes[b]).ToList();
        var cleanups = Enumerable.Range(0, actions.Count).Where(i => actions[i].ActionRva != 0).ToArray();
        if (cleanups.Length > 1) return prefix + "finally-count";
        ulong? cleanupLoad = null;
        if (cleanups is [var state])
        {
            var action = actions[state];
            // Only a leaf unwind state. A predecessor unwinding through it
            // would extend the cleanup to another state (possibly a catch).
            var owner = blocks.LastOrDefault(b => b.TryLow <= state && state <= b.TryHigh);
            if (owner is null || action.ToState < owner.TryLow || actions.Any(a => a.ToState == state)
                || blocks.Any(b => b.TryHigh < state && state <= b.CatchHigh))
                return prefix + "finally-state";
            if (eh.ProtectedRanges(new X64TryBlock(state, state, state, [])) is not [var range]
                || !ips.Any(ip => ip.IpRva == range.EndRva && ip.State == action.ToState))
                return prefix + "finally-range";
            var cleanup = decode?.Invoke(action.ActionRva);
            if (cleanup is null || cleanup.Truncated || cleanup.StartVa != imageBase + action.ActionRva || !Contiguous(cleanup)
                || cleanup.StartVa < parent.EndVa && parent.StartVa < cleanup.EndVa)
                return prefix + "finally-decode";
            if (ProveCleanup(method, offset, parent, cleanup, imageBase, range.EndRva, out var store) is { } error)
                return prefix + error;
            var outer = nodes[owner];
            if (store!.Resume > outer.End || regions.Any(r => r.Parent == outer
                && r.Start < store.Resume && range.StartRva < r.End)) return prefix + "finally-overlap";
            regions.Add(new Region(range.StartRva, range.EndRva, outer, store));
            cleanupLoad = imageBase + range.EndRva;
        }

        HandlerEmissionPlan? root = null;
        foreach (var b in blocks)
        {
            var clause = b.Catches[0];
            if (clause.TypeDescriptorRva != first.TypeDescriptorRva) return prefix + "descriptor";
            if (clause.ContinuationRvas is not [var target]) return prefix + "continuation-count";
            if (target < nodes[blocks[0]].End || root is not null && root.ContinuationRva != target)
                return prefix + "leave-target";
            var code = clause.HandlerRva == first.HandlerRva ? funclet : decode?.Invoke(clause.HandlerRva);
            if (code is null || code.StartVa < parent.EndVa && parent.StartVa < code.EndVa) return prefix + "funclet";
            if (PlanCatch(method, offset, eh with { TryBlocks = [b] }, wrapper, parent, code, imageBase,
                usage, typeOf, resolve, assignableFrom, helper, out var part, cleanupLoad) is { } error)
                return prefix + (root is null ? "outer:" : "inner:") + error;
            root ??= part!;
            if (root.CatchTypeUsage?.Index != part!.CatchTypeUsage?.Index
                || root.Async!.State != part.Async!.State || root.Async.Builder != part.Async.Builder
                || !SignatureComparer.Default.Equals(root.Async.SetException, part.Async.SetException))
                return prefix + "handler-identity";
        }

        // Check native branches independently of the later CIL proof. In
        // particular a removed guard must not conceal a cleanup bypass.
        foreach (var i in parent.Instructions.Where(i => i.FlowControl is FlowControl.UnconditionalBranch or FlowControl.ConditionalBranch))
        {
            var from = i.IP - imageBase;
            var to = i.NearBranchTarget - imageBase;
            foreach (var r in regions)
            {
                var inside = from >= r.Start && from < r.End;
                if (!inside && to > r.Start && to < r.End) return prefix + "entry";
                if (r.Finally is not { } f) continue;
                if (inside && (to < r.Start || to > r.End)) return prefix + "finally-bypass";
                if (to >= r.End && to < f.Resume && (!inside || to != r.End)) return prefix + "finally-entry";
            }
        }
        plan = root! with { Async = root.Async! with { Regions = regions } };
        ShapeCounters.Hit(cleanupLoad is null ? "async:eh:variant:nested-catch" : "async:eh:variant:nested-finally");
        return null;
    }

    // A frame unwind entry alone could be fault-only. Require its entire
    // effect to be repeated on normal exit, using the same saved this and
    // a uniquely identified Int32 field. ParentFrame verifies the home.
    private static string? ProveCleanup(MethodDefinition method, Func<FieldDefinition, int> offset,
        DisassembledFunction parent, DisassembledFunction cleanup, ulong imageBase, uint end, out Cleanup? result)
    {
        result = null;
        if (cleanup.Instructions is not [var load, var store, { Code: Code.Retnq }]
            || !Memory(load, Register.RAX, Register.RDX, (long)load.MemoryDisplacement64)
            || store.Code != Code.Mov_rm32_imm32 || store.Op0Kind != OpKind.Memory
            || !Address(store, Register.RAX, (long)store.MemoryDisplacement64)) return "finally-body";
        if (parent.Instructions.SkipWhile(i => i.IP != imageBase + end).Take(2).ToArray() is not [var normal, var copy]
            || !Memory(normal, Register.RAX, Register.RSP, (long)load.MemoryDisplacement64)
            || copy.Code != store.Code || copy.Op0Kind != OpKind.Memory || copy.Immediate32 != store.Immediate32
            || !Address(copy, Register.RAX, (long)store.MemoryDisplacement64)
            || cleanup.Instructions.Append(normal).Append(copy).Any(i => i.SegmentPrefix != Register.None || i.HasLockPrefix))
            return "finally-normal";
        if (store.MemoryDisplacement64 > int.MaxValue
            || method.DeclaringType is not { IsValueType: true, IsExplicitLayout: false } owner
            || owner.Fields.Where(f => !f.IsStatic && offset(f) == (long)store.MemoryDisplacement64).ToArray()
                is not [{ IsInitOnly: false, Signature.FieldType.FullName: "System.Int32" } field])
            return "finally-field";
        result = new Cleanup((uint)(copy.NextIP - imageBase), field, (int)copy.Immediate32);
        return null;
    }
}
