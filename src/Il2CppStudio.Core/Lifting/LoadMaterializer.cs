using AsmResolver.PE.DotNet.Cil;
using Iced.Intel;

namespace Il2CppStudio.Core.Lifting;

/// <summary>
/// Gives memory loads load-time semantics. Expressions are built lazily (a register holds "this.field", evaluated
/// where it is used), which is wrong if memory changes in between. Before any instruction that can write memory —
/// a store or a call — every live register value that reads memory is evaluated into a local, so it keeps the value
/// it had at the point of the native load. Dead values are left alone (no spurious locals in the output).
/// </summary>
public sealed class LoadMaterializer(BlockGraph graph, RegisterTracker regs, BranchTranslator? branch = null)
{
    public int Materialized { get; private set; }

    public void BeforeMemoryWrite(EmitContext ctx, NativeBlock block, int index)
    {
        foreach (var (r, e) in regs.Registers)
        {
            if (e is StructChunkExpr || !ReadsMemory(e) || !graph.IsLiveAfter(block, index, r)) continue;   // chunks are copied field-wise later
            if (e is PackedFloatsExpr pf)
            {
                var single = pf.Type!;
                var l0 = MaterializeScalar(ctx, pf.Lane0, single);
                var l1 = MaterializeScalar(ctx, pf.Lane1, single);
                var matPair = new PackedFloatsExpr(l0, l1, single, pf.WholeSource) { UpperZero = pf.UpperZero };
                regs.ReplaceAll(e, matPair);
                branch?.ReplaceExpr(e, matPair);
                continue;
            }
            if (e is PackedFloat4Expr pf4)
            {
                var single = pf4.Type!;
                var mat4 = new PackedFloat4Expr(
                    MaterializeScalar(ctx, pf4.Lane0, single),
                    MaterializeScalar(ctx, pf4.Lane1, single),
                    MaterializeScalar(ctx, pf4.Lane2, single),
                    MaterializeScalar(ctx, pf4.Lane3, single),
                    single,
                    pf4.WholeSource);
                regs.ReplaceAll(e, mat4);
                branch?.ReplaceExpr(e, mat4);
                continue;
            }
            if (e is PackedIntsExpr pi)
            {
                var i32 = regs.TypeFor(new ConstExpr(0, ValueKind.I4));
                var lo = MaterializeScalar(ctx, pi.Lo, pi.Lo.Type ?? i32);
                var hi = MaterializeScalar(ctx, pi.Hi, pi.Hi.Type ?? i32);
                var matInts = new PackedIntsExpr(lo, hi);
                regs.ReplaceAll(e, matInts);
                branch?.ReplaceExpr(e, matInts);
                continue;
            }
            if (e is PackedLanesExpr pl)
            {
                var matParts = new PackedLane[pl.Parts.Count];
                for (var i = 0; i < pl.Parts.Count; i++)
                {
                    var part = pl.Parts[i];
                    var matVal = RegisterTracker.IsStorable(part.Value)
                        ? MaterializeScalar(ctx, part.Value, regs.TypeFor(part.Value))
                        : part.Value;
                    matParts[i] = new PackedLane(part.Offset, part.Width, matVal);
                }
                var matLanes = new PackedLanesExpr(matParts, pl.TotalSize);
                regs.ReplaceAll(e, matLanes);
                branch?.ReplaceExpr(e, matLanes);
                continue;
            }
            var local = regs.NewLocal(regs.TypeFor(e));
            Expr.EmitAs(ctx, e, local.VariableType);
            ctx.IL.Add(CilOpCodes.Stloc, local);
            var materialized = new LocalExpr(local);
            regs.ReplaceStructurallyEqual(e, materialized);   // same tree held by other registers / slots
            branch?.ReplaceStructurallyEqual(e, materialized);
            Materialized++;
        }

        if (branch is not null && FlagsLiveAfter(block, index))
        {
            branch.MaterializeMemoryReads(ReadsMemory, expr =>
            {
                var local = regs.NewLocal(regs.TypeFor(expr));
                Expr.EmitAs(ctx, expr, local.VariableType);
                ctx.IL.Add(CilOpCodes.Stloc, local);
                var materialized = new LocalExpr(local);
                regs.ReplaceStructurallyEqual(expr, materialized);
                Materialized++;
                return materialized;
            });
        }
    }

    private bool FlagsLiveAfter(NativeBlock block, int index)
    {
        for (var k = index + 1; k < block.End; k++)
        {
            if (graph.Elided.Contains(k)) continue;
            var x = graph.Instructions[k];
            if (x.FlowControl == FlowControl.ConditionalBranch
                || x.Mnemonic is Mnemonic.Sbb or Mnemonic.Lahf or Mnemonic.Fstsw or Mnemonic.Fnstsw
                || (x.ConditionCode != ConditionCode.None && (x.Mnemonic.ToString().StartsWith("Set", StringComparison.Ordinal)
                    || x.Mnemonic.ToString().StartsWith("Cmov", StringComparison.Ordinal))))
                return true;

            if (x.FlowControl is FlowControl.Call or FlowControl.IndirectCall or FlowControl.Return or FlowControl.UnconditionalBranch
                || x.Mnemonic is Mnemonic.Cmp or Mnemonic.Test or Mnemonic.Comiss or Mnemonic.Ucomiss or Mnemonic.Comisd or Mnemonic.Ucomisd
                    or Mnemonic.Fcomi or Mnemonic.Fcomip or Mnemonic.Fucomi or Mnemonic.Fucomip
                    or Mnemonic.Add or Mnemonic.Sub or Mnemonic.Inc or Mnemonic.Dec or Mnemonic.Neg or Mnemonic.And or Mnemonic.Or or Mnemonic.Xor
                    or Mnemonic.Shl or Mnemonic.Sar or Mnemonic.Shr or Mnemonic.Imul or Mnemonic.Mul)
                return false;
        }
        return false;
    }

    private Expr MaterializeScalar(EmitContext ctx, Expr expr, AsmResolver.DotNet.Signatures.TypeSignature targetType)
    {
        if (!ReadsMemory(expr)) return expr;
        var local = regs.NewLocal(expr.Type ?? targetType);
        Expr.EmitAs(ctx, expr, local.VariableType);
        ctx.IL.Add(CilOpCodes.Stloc, local);
        Materialized++;
        return new LocalExpr(local);
    }

    /// <summary>True when evaluating the expression reads mutable memory (fields, statics, array elements).</summary>
    public static bool ReadsMemory(Expr e) => e switch
    {
        // Fields of struct-typed locals / arguments are not memory that a store or call can change (each struct value
        // written to the stack gets its own fresh local); fields of objects, statics and array elements are.
        FieldExpr { Instance: LocalExpr { Kind: ValueKind.Struct } or ArgExpr { Kind: ValueKind.Struct } } => false,
        FieldExpr { Instance: { Kind: ValueKind.Struct } inner } => ReadsMemory(inner),
        FieldExpr or StaticFieldExpr or ArrayElementExpr or ThisStructExpr => true,
        StructChunkExpr c => ReadsMemory(c.Source),
        PackedFloatsExpr pf => ReadsMemory(pf.Lane0) || ReadsMemory(pf.Lane1),
        PackedFloat4Expr pf4 => ReadsMemory(pf4.Lane0) || ReadsMemory(pf4.Lane1) || ReadsMemory(pf4.Lane2) || ReadsMemory(pf4.Lane3),
        PackedIntsExpr pi => ReadsMemory(pi.Lo) || ReadsMemory(pi.Hi),
        PackedLanesExpr pl => pl.Parts.Any(p => ReadsMemory(p.Value)),
        BinaryExpr b => ReadsMemory(b.Left) || ReadsMemory(b.Right),
        UnaryExpr u => ReadsMemory(u.Operand),
        ConvExpr c => ReadsMemory(c.Operand),
        CompareExpr c => ReadsMemory(c.Left) || ReadsMemory(c.Right),
        ArrayLengthExpr a => ReadsMemory(a.Array),     // length itself is immutable
        StringLengthExpr s => ReadsMemory(s.String),
        StringCharExpr s => ReadsMemory(s.String) || ReadsMemory(s.Index),
        _ => false,
    };

    /// <summary>True for instructions that may write managed memory.</summary>
    public static bool WritesMemory(in Instruction ins) =>
        ins.FlowControl is FlowControl.Call or FlowControl.IndirectCall
        || ins.OpCount > 0 && ins.Op0Kind == OpKind.Memory && ins.MemoryBase != Register.RSP
           && ins.Mnemonic is not (Mnemonic.Cmp or Mnemonic.Test or Mnemonic.Lea or Mnemonic.Push or Mnemonic.Prefetchw);
}
