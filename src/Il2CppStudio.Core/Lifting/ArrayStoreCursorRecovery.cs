using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Iced.Intel;

namespace Il2CppStudio.Core.Lifting;

internal sealed class ArrayStoreCursorRecovery(BlockGraph graph, RegisterTracker regs, MemoryResolver mem)
{
    private const int MaxPreheaderTail = 8;
    private const int MaxLoopInstructions = 96;
    private sealed record Cursor(LocalExpr Array, LocalExpr Index);
    private readonly Dictionary<ulong, Cursor> _stores = [];
    private readonly Dictionary<ulong, Cursor> _increments = [];

    internal bool TryWrite(EmitContext ctx, in Instruction ins, Expr value)
    {
        if (_stores.TryGetValue(ins.IP, out var store))
            return mem.Store(ctx, store.Array, store.Index, 4, mem.ArrayDataOffset, 4, value);

        if (_increments.TryGetValue(ins.IP, out var increment))
        {
            increment.Index.Emit(ctx);
            ctx.IL.Add(CilOpCodes.Ldc_I4_1);
            ctx.IL.Add(CilOpCodes.Add);
            ctx.IL.Add(CilOpCodes.Stloc, increment.Index.Local);
            regs.Clobber(ins.Op0Register);
            return true;
        }

        if (ins.Mnemonic != Mnemonic.Lea || ins.Op1Kind != OpKind.Memory || !ins.MemoryBase.IsGPR64()
            || ins.MemoryIndex != Register.None || ins.SegmentPrefix != Register.None
            || ins.Op0Register is not (Register.RBX or Register.RSI or Register.RDI or >= Register.R12 and <= Register.R15)
            || value is not BinaryExpr { Op.Code: CilCode.Add, Left: (LocalExpr or ArgExpr) and var array, Right: ConstExpr offset }
            || array.Type is not SzArrayTypeSignature { BaseType: CorLibTypeSignature { ElementType: ElementType.I4 or ElementType.U4 } } arrayType
            || offset.Value != mem.ArrayDataOffset || ins.MemoryDisplacement64 != (ulong)mem.ArrayDataOffset
            || mem.PointerSize != 8 || ProveLoop(ins) is not { } loop)
            return false;

        if (!_stores.TryGetValue(loop.Store, out var cursor))
        {
            cursor = new Cursor(new LocalExpr(regs.NewLocal(arrayType)), new LocalExpr(regs.NewLocal(ctx.Module.CorLibTypeFactory.Int32)));
            _stores.Add(loop.Store, cursor);
            _increments.Add(loop.Increment, cursor);
        }
        array.Emit(ctx);
        ctx.IL.Add(CilOpCodes.Stloc, cursor.Array.Local);
        ctx.IL.Add(CilOpCodes.Ldc_I4_0);
        ctx.IL.Add(CilOpCodes.Stloc, cursor.Index.Local);
        regs.Clobber(ins.Op0Register);
        return true;
    }

    private (ulong Store, ulong Increment)? ProveLoop(in Instruction seed)
    {
        if (graph.HasUnresolvedIndirectBranch || !graph.TryIndexOf(seed.IP, out var seedIndex)) return null;
        var instructions = graph.Instructions;
        var headerIndex = seedIndex + 1;
        for (; headerIndex < instructions.Count && headerIndex - seedIndex <= MaxPreheaderTail; headerIndex++)
            if (graph.BlockAt(instructions[headerIndex].IP) is not null) break;
        if (headerIndex >= instructions.Count || headerIndex - seedIndex > MaxPreheaderTail
            || graph.BlockAt(instructions[headerIndex].IP) is not { Predecessors.Count: 2 } header)
            return null;

        var preheader = header.Predecessors.SingleOrDefault(block => block.Start <= seedIndex && block.End == headerIndex);
        if (preheader is not { Predecessors.Count: <= 1, Successors.Count: 1 }) return null;
        var latch = header.Predecessors[0] == preheader ? header.Predecessors[1] : header.Predecessors[0];
        if (latch.Start < headerIndex || latch.End - headerIndex > MaxLoopInstructions) return null;

        var branchIndex = latch.End - 1;
        if (branchIndex - latch.Start < 3 || instructions[branchIndex].FlowControl != FlowControl.ConditionalBranch
            || instructions[branchIndex].NearBranchTarget != header.Va || instructions[branchIndex - 1].Mnemonic != Mnemonic.Cmp
            || graph.Elided.Contains(branchIndex) || graph.Elided.Contains(branchIndex - 1))
            return null;
        var incrementIndex = branchIndex - 2;
        if (instructions[incrementIndex].Mnemonic == Mnemonic.Inc) incrementIndex--;
        if (incrementIndex > latch.Start && IsFrameSpill(instructions[incrementIndex])) incrementIndex--;
        var increment = instructions[incrementIndex];
        var register = seed.Op0Register;
        if (increment.Mnemonic != Mnemonic.Add || increment.Op0Kind != OpKind.Register || increment.Op0Register != register
            || increment.Op1Kind is not (OpKind.Immediate8to64 or OpKind.Immediate32to64) || increment.GetImmediate(1) != 4
            || graph.Elided.Contains(incrementIndex))
            return null;

        for (var start = headerIndex; start < latch.End;)
        {
            if (graph.BlockAt(instructions[start].IP) is not { } block || block.End > latch.End) return null;
            if (block.Predecessors.Any(pred => (pred.Start < headerIndex || pred.Start >= start)
                    && !(block == header && (pred == preheader || pred == latch)))
                || block.Successors.Any(next => (next.Start < headerIndex || next.Start >= latch.End) && next.LiveIn.Contains(register)))
                return null;
            start = block.End;
        }

        var info = new InstructionInfoFactory();
        var storeIndex = -1;
        for (var index = seedIndex + 1; index < latch.End; index++)
        {
            var instruction = instructions[index];
            var elided = graph.Elided.Contains(index);
            if (!elided && (instruction.FlowControl is FlowControl.IndirectBranch or FlowControl.Return
                || instruction.FlowControl is FlowControl.ConditionalBranch or FlowControl.UnconditionalBranch
                    && graph.BlockAt(instruction.NearBranchTarget) is null))
                return null;
            if (index == incrementIndex || !UsesRegister(info, instruction, register)) continue;
            if (index < latch.Start || index >= incrementIndex || storeIndex >= 0 || elided
                || instruction.Mnemonic != Mnemonic.Mov || instruction.Op0Kind != OpKind.Memory || instruction.Op1Kind != OpKind.Register
                || instruction.MemoryBase != register || instruction.MemoryIndex != Register.None
                || BlockGraph.Normalize(instruction.Op1Register) == register
                || instruction.MemoryDisplacement64 != 0 || instruction.SegmentPrefix != Register.None
                || instruction.MemorySize.GetSize() != 4)
                return null;
            storeIndex = index;
        }

        return storeIndex < 0 ? null : (instructions[storeIndex].IP, increment.IP);
    }

    private static bool UsesRegister(InstructionInfoFactory factory, in Instruction instruction, Register register)
    {
        foreach (var use in factory.GetInfo(instruction).GetUsedRegisters())
            if (BlockGraph.Normalize(use.Register) == register) return true;
        return false;
    }

    private static bool IsFrameSpill(in Instruction instruction) =>
        instruction is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Memory, Op1Kind: OpKind.Register,
            MemoryBase: Register.RSP, MemoryIndex: Register.None, SegmentPrefix: Register.None }
        && instruction.Op1Register.IsGPR64() && instruction.MemoryDisplacement64 <= int.MaxValue;
}
