using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>
/// Rebuilds vector arithmetic that IL2CPP/C++ inlined component-wise:
/// <c>new Vector3(a.x * s * 0.1f + b.x, a.y * s * 0.1f + b.y, a.z * s * 0.1f + b.z)</c> → <c>a * s * 0.1f + b</c>.
/// The y/z components must equal the x component with every <c>.x</c> member access on a vector operand replaced
/// by <c>.y</c>/<c>.z</c>, and the stripped expression must be well-typed for Unity's operators (vector ± vector,
/// vector × scalar, scalar × vector, vector / scalar). Single-use vector temps declared right before are inlined
/// (they were evaluated in the same left-to-right order).
/// </summary>
public static class VectorOperatorRecognizer
{
    private static readonly string[][] Lanes = [["x", "y"], ["x", "y", "z"]];

    public static void Apply(SyntaxTree tree) => Apply(tree, AstWalk.ScanFlags(tree));

    internal static void Apply(SyntaxTree tree, in TreeFlags flags)
    {
        if (flags.HasVectorOps)
        {
            foreach (var create in AstWalk.Collect<ObjectCreateExpression>(tree, static c => GetVectorTypeName(c.Type) is not null))
            {
                var vecName = GetVectorTypeName(create.Type);
                if (vecName is null) continue;
                var lanes = vecName switch
                {
                    "Vector2" => Lanes[0],
                    "Vector3" => Lanes[1],
                    _ => ["x", "y", "z", "w"],
                };
                var args = create.Arguments.Select(a => NormalizeDoubled(SimplifyZeroTerms(a.Clone()), vecName)).ToList();
                if (args.Count != lanes.Length) continue;
                var template = args[0];
                var ok = true;
                for (var i = 1; i < lanes.Length && ok; i++)
                    ok = MatchesSwapped(template, args[i], lanes[i], vecName);
                if (!ok || Strip(template.Clone(), vecName) is not { } vectorExpr || Kind(vectorExpr, vecName) != OperandKind.Vector) continue;
                if (!AstWalk.HasAny(template, n => n is MemberReferenceExpression m && m.MemberName == "x" && IsVector(m.Target, vecName))) continue;
                NormalizeScalarVectorMultiply(vectorExpr, vecName);
                foreach (var n in vectorExpr.DescendantsAndSelf)
                    if (n is BinaryOperatorExpression or UnaryOperatorExpression or ParenthesizedExpression)
                        n.RemoveAnnotations<ResolveResult>();
                if (create.Annotation<ResolveResult>() is { } createRes)
                    vectorExpr.AddAnnotation(createRes);
                create.ReplaceWith(vectorExpr);
            }
        }
        InlineVectorTemps(tree);
    }

    private static Expression NormalizeDoubled(Expression expr, string vectorType)
    {
        foreach (var add in expr.DescendantsAndSelf.OfType<BinaryOperatorExpression>().Where(b => b.Operator == BinaryOperatorType.Add).Reverse().ToList())
        {
            if (add.Parent is null && add != expr) continue;
            if (add.Left is MemberReferenceExpression l && add.Right is MemberReferenceExpression r
                && l.MemberName == r.MemberName && IsVector(l.Target, vectorType) && l.Target.ToString() == r.Target.ToString())
            {
                var mult = new BinaryOperatorExpression(l.Detach(), BinaryOperatorType.Multiply, new PrimitiveExpression(2f));
                if (add == expr) expr = mult; else add.ReplaceWith(mult);
            }
            else if (add.Left is BinaryOperatorExpression { Operator: BinaryOperatorType.Add } inner
                && inner.Right is MemberReferenceExpression il && add.Right is MemberReferenceExpression rr
                && il.MemberName == rr.MemberName && IsVector(il.Target, vectorType) && il.Target.ToString() == rr.Target.ToString())
            {
                il.ReplaceWith(new BinaryOperatorExpression(il.Clone(), BinaryOperatorType.Multiply, new PrimitiveExpression(2f)));
                var det = inner.Detach();
                if (add == expr) expr = det; else add.ReplaceWith(det);
            }
        }
        return expr;
    }

    private enum OperandKind { Scalar, Vector, Invalid }

    private static string? GetVectorTypeName(AstType type) => type switch
    {
        SimpleType { Identifier: "Vector2" or "Vector3" or "Vector4" } st => st.Identifier,
        MemberType { MemberName: "Vector2" or "Vector3" or "Vector4" } mt => mt.MemberName,
        _ => null,
    };

    private static Expression SimplifyZeroTerms(Expression expr)
    {
        while (expr is ParenthesizedExpression p)
            expr = p.Expression.Detach();
        if (expr is UnaryOperatorExpression u)
        {
            var inner = SimplifyZeroTerms(u.Expression.Detach());
            return new UnaryOperatorExpression(u.Operator, NeedsParen(inner) ? new ParenthesizedExpression(inner) : inner);
        }
        if (expr is BinaryOperatorExpression b)
        {
            var left = SimplifyZeroTerms(b.Left.Detach());
            var right = SimplifyZeroTerms(b.Right.Detach());
            if (b.Operator == BinaryOperatorType.Add)
            {
                if (IsZeroLiteral(left)) return right;
                if (IsZeroLiteral(right)) return left;
            }
            else if (b.Operator == BinaryOperatorType.Subtract)
            {
                if (IsZeroLiteral(right)) return left;
                if (IsZeroLiteral(left))
                    return new UnaryOperatorExpression(UnaryOperatorType.Minus, NeedsParen(right) ? new ParenthesizedExpression(right) : right);
            }
            return new BinaryOperatorExpression(left, b.Operator, right);
        }
        return expr;
    }

    private static bool NeedsParen(Expression e) => e is BinaryOperatorExpression or UnaryOperatorExpression or ConditionalExpression or AssignmentExpression;

    private static bool IsZeroLiteral(Expression e)
    {
        while (e is ParenthesizedExpression p) e = p.Expression;
        return e is PrimitiveExpression { Value: 0f or 0d or 0 or 0L };
    }

    private static bool MatchesSwapped(Expression template, Expression actual, string targetLane, string vectorType)
    {
        while (template is ParenthesizedExpression tp) template = tp.Expression;
        while (actual is ParenthesizedExpression ap) actual = ap.Expression;

        if (template is BinaryOperatorExpression tb && actual is BinaryOperatorExpression ab && tb.Operator == ab.Operator)
        {
            if (MatchesSwapped(tb.Left, ab.Left, targetLane, vectorType) && MatchesSwapped(tb.Right, ab.Right, targetLane, vectorType))
                return true;
            if (tb.Operator is BinaryOperatorType.Add or BinaryOperatorType.Multiply
                && MatchesSwapped(tb.Left, ab.Right, targetLane, vectorType)
                && MatchesSwapped(tb.Right, ab.Left, targetLane, vectorType))
                return true;
            return false;
        }
        if (template is UnaryOperatorExpression tu && actual is UnaryOperatorExpression au && tu.Operator == au.Operator)
            return MatchesSwapped(tu.Expression, au.Expression, targetLane, vectorType);

        if (template is MemberReferenceExpression tm && actual is MemberReferenceExpression am)
        {
            if (tm.MemberName == "x" && IsVector(tm.Target, vectorType))
                return am.MemberName == targetLane && MatchesSwapped(tm.Target, am.Target, targetLane, vectorType);
            return tm.MemberName == am.MemberName && MatchesSwapped(tm.Target, am.Target, targetLane, vectorType);
        }
        return Swap(template.Clone(), "x", targetLane).ToString() == actual.ToString();
    }

    private static Expression Swap(Expression e, string from, string to)
    {
        foreach (var m in e.DescendantsAndSelf.OfType<MemberReferenceExpression>().Where(m => m.MemberName == from).ToList()) m.MemberName = to;
        return e;
    }

    /// <summary>Removes <c>.x</c> from vector operands; returns null if a non-vector <c>.x</c> would be stripped.</summary>
    private static Expression? Strip(Expression e, string vectorType)
    {
        foreach (var m in e.DescendantsAndSelf.OfType<MemberReferenceExpression>().Where(m => m.MemberName == "x").ToList())
        {
            if (!IsVector(m.Target, vectorType)) return null;
            var target = m.Target.Detach();
            if (m == e) return target;
            m.ReplaceWith(target);
        }
        return e;
    }

    private static OperandKind Kind(Expression e, string vectorType) => e switch
    {
        ParenthesizedExpression p => Kind(p.Expression, vectorType),
        BinaryOperatorExpression b => (b.Operator, Kind(b.Left, vectorType), Kind(b.Right, vectorType)) switch
        {
            (_, OperandKind.Invalid, _) or (_, _, OperandKind.Invalid) => OperandKind.Invalid,
            (BinaryOperatorType.Add or BinaryOperatorType.Subtract, var l, var r) => l == r ? l : OperandKind.Invalid,
            (BinaryOperatorType.Multiply, OperandKind.Vector, OperandKind.Vector) => OperandKind.Invalid,
            (BinaryOperatorType.Multiply, var l, var r) => l == OperandKind.Vector || r == OperandKind.Vector ? OperandKind.Vector : OperandKind.Scalar,
            (BinaryOperatorType.Divide, var l, OperandKind.Scalar) => l,
            _ => OperandKind.Invalid,
        },
        UnaryOperatorExpression { Operator: UnaryOperatorType.Minus } u => Kind(u.Expression, vectorType),
        InvocationExpression inv => IsVector(inv, vectorType) ? OperandKind.Vector
            : inv.Arguments.Any(a => Kind(a, vectorType) == OperandKind.Vector) ? OperandKind.Invalid
            : inv.Target is MemberReferenceExpression { Target: var recv } && Kind(recv, vectorType) == OperandKind.Vector ? OperandKind.Invalid
            : OperandKind.Scalar,
        _ => IsVector(e, vectorType) ? OperandKind.Vector : OperandKind.Scalar,
    };

    private static bool IsVector(Expression e, string vectorType) =>
        e.Annotation<ResolveResult>()?.Type is { } t && t.FullName == "UnityEngine." + vectorType;

    // Older Unity versions (e.g. 2018) only define operator *(Vector2, float) and not *(float, Vector2).
    // Swap pure `scalar * vector` multiplies to `vector * scalar` so the emitted expression compiles everywhere.
    private static void NormalizeScalarVectorMultiply(Expression expr, string vectorType)
    {
        foreach (var bin in expr.DescendantsAndSelf.OfType<BinaryOperatorExpression>().Reverse().ToList())
        {
            if (bin.Operator != BinaryOperatorType.Multiply) continue;
            if (Kind(bin.Left, vectorType) != OperandKind.Scalar || Kind(bin.Right, vectorType) != OperandKind.Vector) continue;
            if (!IsSideEffectFreeForSwap(bin.Right)) continue;
            var left = bin.Left.Detach();
            var right = bin.Right.Detach();
            bin.Left = right;
            bin.Right = left;
        }
    }

    private static bool IsSideEffectFreeForSwap(Expression expr) => expr switch
    {
        ParenthesizedExpression p => IsSideEffectFreeForSwap(p.Expression),
        IdentifierExpression or ThisReferenceExpression or BaseReferenceExpression or PrimitiveExpression => true,
        MemberReferenceExpression m => IsSideEffectFreeForSwap(m.Target),
        UnaryOperatorExpression { Operator: UnaryOperatorType.Minus or UnaryOperatorType.Plus } u => IsSideEffectFreeForSwap(u.Expression),
        BinaryOperatorExpression b when b.Operator is BinaryOperatorType.Add or BinaryOperatorType.Subtract or BinaryOperatorType.Multiply or BinaryOperatorType.Divide
            => IsSideEffectFreeForSwap(b.Left) && IsSideEffectFreeForSwap(b.Right),
        _ => false,
    };

    /// <summary><c>Vector3 a = E;</c> immediately preceding a statement that is its only use → inline <c>E</c>.</summary>
    private static void InlineVectorTemps(SyntaxTree tree)
    {
        var blocks = new HashSet<BlockStatement>();
        AstWalk.Visit<VariableDeclarationStatement>(tree, decl =>
        {
            if (decl.Variables.Count == 1 && IsInlineableVectorOrScalarTemp(decl.Type)
                && decl.Parent is BlockStatement bs)
                blocks.Add(bs);
        });
        foreach (var block in blocks)
        {
            var changed = true;
            while (changed)
            {
                changed = false;
                Dictionary<string, List<IdentifierExpression>>? byName = null;
                foreach (var stmt in block.Statements.ToList())
                {
                    if (stmt is not VariableDeclarationStatement { Variables.Count: 1 } decl || !IsInlineableVectorOrScalarTemp(decl.Type)) continue;
                    var v = decl.Variables.Single();
                    if (v.Initializer is null) continue;
                    // Uses must all be in the run of declarations + the first non-declaration statement after it.
                    var next = decl.NextSibling as Statement;
                    while (next is VariableDeclarationStatement) next = next.NextSibling as Statement;
                    if (next is not (ExpressionStatement or VariableDeclarationStatement or ReturnStatement)) continue;
                    if (byName is null)
                    {
                        byName = new Dictionary<string, List<IdentifierExpression>>(StringComparer.Ordinal);
                        AstWalk.Visit<IdentifierExpression>(block, i =>
                        {
                            if (!byName.TryGetValue(i.Identifier, out var list))
                                byName[i.Identifier] = list = new List<IdentifierExpression>();
                            list.Add(i);
                        });
                    }
                    if (!byName.TryGetValue(v.Name, out var uses) || uses.Count != 1) continue;
                    var isInNext = false;
                    for (AstNode? a = uses[0].Parent; a is not null && a != block; a = a.Parent)
                    {
                        if (a is DirectionExpression or UnaryOperatorExpression { Operator: UnaryOperatorType.AddressOf }) break;
                        if (a == next) { isInNext = true; break; }
                    }
                    if (!isInNext) continue;
                    if (!Ordered(block, decl, next, v.Name)) continue;
                    var rep = v.Initializer.Detach();
                    if (rep is BinaryOperatorExpression && uses[0].Parent is BinaryOperatorExpression or UnaryOperatorExpression or MemberReferenceExpression)
                        rep = new ParenthesizedExpression(rep);
                    uses[0].ReplaceWith(rep);
                    decl.Remove();
                    changed = true;
                    break;
                }
            }
        }
    }

    private static bool IsInlineableVectorOrScalarTemp(AstType type) => type switch
    {
        PrimitiveType { Keyword: "float" } => true,
        SimpleType { Identifier: "Vector3" or "Vector2" or "Vector4" or "Quaternion" or "Color" or "Color32" } => true,
        MemberType { MemberName: "Vector3" or "Vector2" or "Vector4" or "Quaternion" or "Color" or "Color32" } => true,
        _ => false,
    };

    /// <summary>Temps between decl and the use statement are inlined in declaration order; the use must come after earlier temps' uses.</summary>
    private static bool Ordered(BlockStatement block, VariableDeclarationStatement decl, Statement use, string name)
    {
        // Every declaration between decl and use must itself be used (later) in `use`, and in source order after name.
        var names = new List<string>();
        for (var s = decl.NextSibling; s != use; s = s!.NextSibling)
            if (s is VariableDeclarationStatement d) names.Add(d.Variables.First().Name);
        if (names.Count == 0) return AstWalk.HasAny(use, n => n is IdentifierExpression id && id.Identifier == name);
        var ids = AstWalk.Collect<IdentifierExpression>(use).ConvertAll(i => i.Identifier);
        var at = ids.IndexOf(name);
        return at >= 0 && names.All(n => ids.IndexOf(n) > at);
    }
}
