using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Registration;
using E = AsmResolver.PE.DotNet.Metadata.Tables.ElementType;

namespace Il2CppStudio.Core.Lifting.AsmJs;

public sealed partial class AsmJsLifter
{
    private sealed partial class MethodEmitter
    {
        private static int ViewShift(HeapViewKind view) => view switch
        {
            HeapViewKind.Int8 or HeapViewKind.Uint8 => 0,
            HeapViewKind.Int16 or HeapViewKind.Uint16 => 1,
            HeapViewKind.Int32 or HeapViewKind.Uint32 or HeapViewKind.Float32 => 2,
            HeapViewKind.Float64 => 3,
            _ => 2,
        };

        private static ValueKind KindOfView(HeapViewKind view) => view switch
        {
            HeapViewKind.Float32 => ValueKind.R4,
            HeapViewKind.Float64 => ValueKind.R8,
            _ => ValueKind.I4,
        };

        private TypeSignature TypeOfView(HeapViewKind view) => view switch
        {
            HeapViewKind.Float32 => _f.Single,
            HeapViewKind.Float64 => _f.Double,
            _ => _f.Int32,
        };

        private BreakTarget? FindBreakTarget(string? label)
        {
            if (label is not null)
                return _labeledTargets.GetValueOrDefault(label);
            return _breakStack.Count > 0 ? _breakStack[^1] : null;
        }

        private BreakTarget? FindContinueTarget(string? label)
        {
            if (label is not null)
                return _labeledTargets.TryGetValue(label, out var t) && t.ContinueLabel is not null ? t : null;
            for (var i = _breakStack.Count - 1; i >= 0; i--)
                if (_breakStack[i].ContinueLabel is not null) return _breakStack[i];
            return null;
        }

        private static AsmJsExpr StripIntCoercion(AsmJsExpr e) =>
            e is BinaryExpr { Op: "|", Left: var inner, Right: IntLitExpr { Value: 0 } } ? inner : e;

        private static AsmJsExpr UnwrapMask(AsmJsExpr e) =>
            e is BinaryExpr { Op: "&", Left: var inner, Right: IntLitExpr } ? inner : e;

        private static bool IsUnsignedExpr(AsmJsExpr left, AsmJsExpr right) =>
            left is BinaryExpr { Op: ">>>" } || right is BinaryExpr { Op: ">>>" };

        private static Condition NegateCondition(CompareExpr ce)
        {
            // Negating an ordered float comparison includes the unordered (NaN) outcome:
            // !(a < b) is a >= b or unordered, !(a >= b) is a < b or unordered, and so on.
            var floating = ce.Left.Kind is ValueKind.R4 or ValueKind.R8 || ce.Right.Kind is ValueKind.R4 or ValueKind.R8;
            return ce.Condition switch
            {
                Condition.Eq => Condition.Ne,
                Condition.Ne => Condition.Eq,
                Condition.Lt => floating ? Condition.GeOrUnordered : Condition.Ge,
                Condition.Ge => floating ? Condition.LtUn : Condition.Lt,
                Condition.Gt => floating ? Condition.LeOrUnordered : Condition.Le,
                Condition.Le => floating ? Condition.GtUn : Condition.Gt,
                Condition.LtUn => Condition.GeUn,
                Condition.GeUn => Condition.LtUn,
                Condition.GtUn => Condition.LeUn,
                Condition.LeUn => Condition.GtUn,
                _ => Condition.Eq,
            };
        }

        private static bool TryEvalConstInt(AsmJsExpr e, out long value)
        {
            switch (e)
            {
                case IntLitExpr il:
                    value = il.Value;
                    return true;
                case UnaryExpr { Op: "-", Operand: var op } when TryEvalConstInt(op, out var v):
                    value = -v;
                    return true;
                case UnaryExpr { Op: "+", Operand: var op } when TryEvalConstInt(op, out var v):
                    value = v;
                    return true;
                case UnaryExpr { Op: "~", Operand: var op } when TryEvalConstInt(op, out var v):
                    value = ~unchecked((int)v);
                    return true;
                case BinaryExpr { Op: "|", Left: var l, Right: IntLitExpr { Value: 0 } } when TryEvalConstInt(l, out var v):
                    value = unchecked((int)v);
                    return true;
                case BinaryExpr { Op: "+", Left: var l, Right: var r } when TryEvalConstInt(l, out var lv) && TryEvalConstInt(r, out var rv):
                    value = unchecked((int)lv + (int)rv);
                    return true;
                case BinaryExpr { Op: "-", Left: var l, Right: var r } when TryEvalConstInt(l, out var lv) && TryEvalConstInt(r, out var rv):
                    value = unchecked((int)lv - (int)rv);
                    return true;
                case BinaryExpr { Op: "<<", Left: var l, Right: var r } when TryEvalConstInt(l, out var lv) && TryEvalConstInt(r, out var rv):
                    value = unchecked((int)lv << ((int)rv & 31));
                    return true;
                case BinaryExpr { Op: ">>", Left: var l, Right: var r } when TryEvalConstInt(l, out var lv) && TryEvalConstInt(r, out var rv):
                    value = unchecked((int)lv >> ((int)rv & 31));
                    return true;
                case BinaryExpr { Op: "&", Left: var l, Right: var r } when TryEvalConstInt(l, out var lv) && TryEvalConstInt(r, out var rv):
                    value = unchecked((int)lv & (int)rv);
                    return true;
                default:
                    value = 0;
                    return false;
            }
        }

        private static bool SameJsVal(JsVal a, JsVal b) =>
            a.Disp == b.Disp && a.Kind == b.Kind &&
            (ReferenceEquals(a.Expr, b.Expr)
             || (a.Expr is FrameAddrExpr fa && b.Expr is FrameAddrExpr fb && fa.Offset == fb.Offset)
             || (a.Expr is ConstExpr ca && b.Expr is ConstExpr cb && ca.Value == cb.Value)
             || (a.Expr is LocalExpr la && b.Expr is LocalExpr lb && la.Local == lb.Local)
             || (a.Expr is ArgExpr aa && b.Expr is ArgExpr ab && aa.Parameter == ab.Parameter));

        private static void ReplaceVars(Dictionary<string, JsVal> dst, Dictionary<string, JsVal> src)
        {
            dst.Clear();
            foreach (var (k, v) in src) dst[k] = v;
        }

        private static void CollectVarWrites(AsmJsStmt stmt, HashSet<string> writes)
        {
            switch (stmt)
            {
                case BlockStmt b: foreach (var s in b.Statements) CollectVarWrites(s, writes); break;
                case ExprStmt e: CollectExprVarWrites(e.Expr, writes); break;
                case IfStmt ifs:
                    CollectExprVarWrites(ifs.Condition, writes);
                    CollectVarWrites(ifs.Then, writes);
                    if (ifs.Else is not null) CollectVarWrites(ifs.Else, writes);
                    break;
                case WhileStmt ws: CollectExprVarWrites(ws.Condition, writes); CollectVarWrites(ws.Body, writes); break;
                case DoWhileStmt dws: CollectVarWrites(dws.Body, writes); CollectExprVarWrites(dws.Condition, writes); break;
                case ForStmt fs:
                    if (fs.Init is not null) CollectExprVarWrites(fs.Init, writes);
                    if (fs.Condition is not null) CollectExprVarWrites(fs.Condition, writes);
                    if (fs.Step is not null) CollectExprVarWrites(fs.Step, writes);
                    CollectVarWrites(fs.Body, writes);
                    break;
                case SwitchStmt sw:
                    CollectExprVarWrites(sw.Discriminant, writes);
                    foreach (var c in sw.Cases) foreach (var s in c.Body) CollectVarWrites(s, writes);
                    break;
                case LabeledStmt ls: CollectVarWrites(ls.Statement, writes); break;
                case ReturnStmt { Value: { } rv }: CollectExprVarWrites(rv, writes); break;
            }
        }

        private static void CollectExprVarWrites(AsmJsExpr expr, HashSet<string> writes)
        {
            switch (expr)
            {
                case AssignExpr a:
                    if (a.Target is VarExpr v) writes.Add(v.Name);
                    else CollectExprVarWrites(a.Target, writes);
                    CollectExprVarWrites(a.Value, writes);
                    break;
                case UnaryExpr u: CollectExprVarWrites(u.Operand, writes); break;
                case BinaryExpr b: CollectExprVarWrites(b.Left, writes); CollectExprVarWrites(b.Right, writes); break;
                case CondExpr c: CollectExprVarWrites(c.Condition, writes); CollectExprVarWrites(c.Then, writes); CollectExprVarWrites(c.Else, writes); break;
                case IndexExpr ix: CollectExprVarWrites(ix.Target, writes); CollectExprVarWrites(ix.Index, writes); break;
                case CallExpr call:
                    CollectExprVarWrites(call.Callee, writes);
                    foreach (var arg in call.Args) CollectExprVarWrites(arg, writes);
                    break;
            }
        }

        private static HashSet<string> CollectVarReads(IEnumerable<AsmJsStmt> stmts)
        {
            var reads = new HashSet<string>(StringComparer.Ordinal);
            foreach (var s in stmts) CollectStmtReads(s, reads);
            return reads;
        }

        private static void CollectStmtReads(AsmJsStmt stmt, HashSet<string> reads)
        {
            switch (stmt)
            {
                case BlockStmt b: foreach (var s in b.Statements) CollectStmtReads(s, reads); break;
                case ExprStmt e: CollectExprReads(e.Expr, reads); break;
                case IfStmt ifs:
                    CollectExprReads(ifs.Condition, reads);
                    CollectStmtReads(ifs.Then, reads);
                    if (ifs.Else is not null) CollectStmtReads(ifs.Else, reads);
                    break;
                case WhileStmt ws: CollectExprReads(ws.Condition, reads); CollectStmtReads(ws.Body, reads); break;
                case DoWhileStmt dws: CollectStmtReads(dws.Body, reads); CollectExprReads(dws.Condition, reads); break;
                case ForStmt fs:
                    if (fs.Init is not null) CollectExprReads(fs.Init, reads);
                    if (fs.Condition is not null) CollectExprReads(fs.Condition, reads);
                    if (fs.Step is not null) CollectExprReads(fs.Step, reads);
                    CollectStmtReads(fs.Body, reads);
                    break;
                case SwitchStmt sw:
                    CollectExprReads(sw.Discriminant, reads);
                    foreach (var c in sw.Cases) foreach (var s in c.Body) CollectStmtReads(s, reads);
                    break;
                case LabeledStmt ls: CollectStmtReads(ls.Statement, reads); break;
                case ReturnStmt { Value: { } rv }: CollectExprReads(rv, reads); break;
            }
        }

        private static void CollectExprReads(AsmJsExpr expr, HashSet<string> reads)
        {
            switch (expr)
            {
                case VarExpr v: reads.Add(v.Name); break;
                case AssignExpr a:
                    if (a.Target is IndexExpr assignIx) { CollectExprReads(assignIx.Target, reads); CollectExprReads(assignIx.Index, reads); }
                    CollectExprReads(a.Value, reads);
                    break;
                case UnaryExpr u: CollectExprReads(u.Operand, reads); break;
                case BinaryExpr b: CollectExprReads(b.Left, reads); CollectExprReads(b.Right, reads); break;
                case CondExpr c: CollectExprReads(c.Condition, reads); CollectExprReads(c.Then, reads); CollectExprReads(c.Else, reads); break;
                case IndexExpr ix: CollectExprReads(ix.Target, reads); CollectExprReads(ix.Index, reads); break;
                case CallExpr call:
                    CollectExprReads(call.Callee, reads);
                    foreach (var arg in call.Args) CollectExprReads(arg, reads);
                    break;
            }
        }

    }
}
