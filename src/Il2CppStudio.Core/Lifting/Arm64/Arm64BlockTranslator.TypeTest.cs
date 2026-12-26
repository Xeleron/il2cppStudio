using AsmArm64;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Il2CppStudio.Core.Diagnostics;

namespace Il2CppStudio.Core.Lifting.Arm64;

internal sealed partial class Arm64BlockTranslator
{
    // Hierarchy type tests matched before translation, by header
    // branch instruction index; second-stage instructions of a proven
    // test are skipped.
    private readonly Dictionary<int, Arm64HierarchyTypeTest> _typeTestsByHeaderBranch = [];
    private readonly HashSet<int> _provenTypeTestSkip = [];
    private readonly Dictionary<int, (int HierReg, Expr Target)> _provenTypeTestSuccess = [];

    private MarkerExpr? ProvenanceMarkerOf(Expr expr) =>
        expr as MarkerExpr
        ?? (expr is LocalExpr local
            ? _gotLocalValues.GetValueOrDefault(local.Local)
            : null);

    /// <summary>
    /// Emits a proven inlined hierarchy type test at its header
    /// branch. The native shape was matched before translation; object
    /// and target identity are re-proved here from the register
    /// expressions — the descriptor register must still hold the
    /// object register's descriptor, the object must be a proven
    /// reference, and the target must resolve to one named class.
    /// When the fail block is emitted code the test is one
    /// <c>isinst</c> branch to it; when the fail path is a pruned
    /// trap (the throwing form) it is a <c>castclass</c> whose result
    /// is discarded. Any identity failure declines to the native
    /// shape, residue visible.
    /// </summary>
    private bool TryEmitHierarchyTypeTest(
        EmitContext ctx, Arm64Block block, Arm64HierarchyTypeTest test,
        bool isLast, Arm64Block? nextInEmit, HashSet<Arm64Block> emitted)
    {
        var obj = GetRegRaw(test.ObjReg);
        var klass = GetRegRaw(test.KlassReg);
        var targetExpr = GetRegRaw(test.TargetReg);
        if (obj is MarkerExpr or NativeExpr || obj.Kind != ValueKind.Ref
            || klass is not MarkerExpr { Marker: MarkerKind.Klass, Base: { } klassBase }
            || !SameValue(klassBase, obj))
        {
            ShapeCounters.Hit(
                $"arm64-type-test-decline:object-identity:obj{obj.GetType().Name}/{obj.Kind}"
                + $":klass{klass.GetType().Name}");
            return false;
        }
        if (!_mem.TryResolveHierarchyTypeTestTarget(targetExpr, ProvenanceMarkerOf, out var target))
        {
            ShapeCounters.Hit("arm64-type-test-decline:target");
            return false;
        }
        if (test.SuccessBlock is { } successBlock && !emitted.Contains(successBlock))
        {
            ShapeCounters.Hit("arm64-type-test-decline:success-unemitted");
            return false;
        }
        if (test.FailBlock is { IsTrap: false } unemitted && !emitted.Contains(unemitted))
        {
            ShapeCounters.Hit("arm64-type-test-decline:fail-unemitted");
            return false;
        }
        for (var i = test.SecondStartIdx; i < test.SecondStartIdx + 5; i++)
            _provenTypeTestSkip.Add(i);
        // On the success path the hierarchy register holds exactly the
        // target descriptor; restore that value for successors.
        _provenTypeTestSuccess[test.SecondStartIdx] = (test.HierReg, targetExpr);
        _regs[test.HierReg] = targetExpr;
        Elided += 5; // second-stage hierarchy walk, replaced by the test
        if (test.FailBlock is { } fail && emitted.Contains(fail))
        {
            if (isLast) SpillLiveOut(ctx, block);
            ShapeCounters.Hit("arm64-type-test:emitted-isinst");
            new IsInstExpr(obj, target).Emit(ctx);
            ctx.IL.Add(CilOpCodes.Brfalse, fail.Label);
            if (test.SuccessBlock is { } success)
                ctx.IL.Add(CilOpCodes.Br, success.Label);
            else if (isLast)
            {
                var fallthrough = block.Successors.FirstOrDefault(s => s.Va == insnsVa(test.SecondStartIdx));
                if (fallthrough is not null && fallthrough != nextInEmit)
                    ctx.IL.Add(CilOpCodes.Br, fallthrough.Label);
            }
        }
        else
        {
            if (isLast) SpillLiveOut(ctx, block);
            ShapeCounters.Hit("arm64-type-test:emitted-castclass");
            Expr.EmitAs(ctx, obj, _f.Object);
            ctx.IL.Add(CilOpCodes.Castclass, Expr.TypeToken(target));
            ctx.IL.Add(CilOpCodes.Pop);
            if (isLast)
            {
                var fallthrough = block.Successors.FirstOrDefault(s => s.Va == insnsVa(test.SecondStartIdx));
                if (fallthrough is not null && fallthrough != nextInEmit)
                    ctx.IL.Add(CilOpCodes.Br, fallthrough.Label);
            }
        }
        return true;

        ulong insnsVa(int idx) => _curInsns is { } list && idx < list.Count
            ? list[idx].Address : 0;
    }

    /// <summary>
    /// Exact descriptor equality against a sealed type is
    /// <c>isinst</c>; resolves the current flag compare to that form
    /// when both sides prove it, for branch, cset and csel consumers.
    /// </summary>
    private bool TryResolveExactKlassFlagCompare(
        Arm64ConditionalKind cond, out Expr obj, out TypeSignature target, out bool equal)
    {
        obj = null!;
        target = null!;
        equal = false;
        if (cond is not (Arm64ConditionalKind.EQ or Arm64ConditionalKind.NE))
            return false;
        if (BuildFlagCompare(cond) is not CompareExpr compare)
            return false;
        if (!_mem.TryResolveExactKlassCast(compare, ProvenanceMarkerOf,
                out obj, out target, out equal))
            return false;
        ShapeCounters.Hit("arm64-exact-klass-cast:emitted");
        return true;
    }
}
