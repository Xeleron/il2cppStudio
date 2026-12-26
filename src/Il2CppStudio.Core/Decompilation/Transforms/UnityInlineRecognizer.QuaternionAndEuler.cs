using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.CSharp.Syntax.PatternMatching;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;

namespace Il2CppStudio.Core.Decompilation.Transforms;

public static partial class UnityInlineRecognizer
{
    private static void TryQuaternionInternal(InvocationExpression inv)
    {
        if (inv.Parent is null || inv.Arguments.Count != 1
            || inv.Target is not MemberReferenceExpression { Target: TypeReferenceExpression or MemberReferenceExpression { MemberName: "Quaternion" } or IdentifierExpression { Identifier: "Quaternion" } } t)
            return;
        if (t.MemberName == "Internal_MakePositive")
        {
            inv.ReplaceWith(inv.Arguments.Single().Detach());
            return;
        }
        if (t.MemberName == "Internal_ToEulerRad")
        {
            var rawArg = inv.Arguments.Single();
            var q = (rawArg is DirectionExpression dir ? dir.Expression : rawArg).Detach();
            inv.ReplaceWith(new BinaryOperatorExpression(
                new MemberReferenceExpression(q, "eulerAngles"),
                BinaryOperatorType.Multiply,
                new PrimitiveExpression(0.017453292f)));
            return;
        }
        if (t.MemberName == "Euler")
        {
            TrySimplifyEulerRad2Deg(inv, t);
            return;
        }
        TryEuler(inv);
    }

    private static void TrySimplifyEulerRad2Deg(InvocationExpression inv, MemberReferenceExpression t)
    {
        if (Unparen(inv.Arguments.Single()) is not BinaryOperatorExpression { Operator: BinaryOperatorType.Multiply } mult
            || !IsRad2Deg(mult.Right))
            return;
        var arg = Unparen(mult.Left);
        VariableDeclarationStatement? tempDecl = null;
        if (arg is IdentifierExpression id && FindSingleUseTemp(inv, id.Identifier) is { } d)
        {
            tempDecl = d;
            arg = Unparen(d.Variables.Single().Initializer);
        }
        Expression? euler = null;
        if (arg is ObjectCreateExpression { Type: SimpleType { Identifier: "Vector3" } or MemberType { MemberName: "Vector3" } } create && create.Arguments.Count == 3)
        {
            var stripped = create.Arguments.Select(StripDeg2Rad).ToList();
            if (!stripped.Any(s => s is null))
                euler = new InvocationExpression(new MemberReferenceExpression(t.Target.Clone(), "Euler"), stripped.Select(s => s!.Clone()));
        }
        else if (StripDeg2Rad(arg) is { } directDeg)
        {
            euler = new InvocationExpression(new MemberReferenceExpression(t.Target.Clone(), "Euler"), directDeg.Clone());
        }
        if (euler is null) return;
        inv.ReplaceWith(euler);
        tempDecl?.Remove();
    }

    private static void SimplifyDegRadRoundtrips(SyntaxTree tree)
    {
        foreach (var bin in AstWalk.Collect<BinaryOperatorExpression>(tree, static b => b.Operator == BinaryOperatorType.Multiply))
        {
            if (bin.Parent is null) continue;
            if (Unparen(bin.Left) is BinaryOperatorExpression { Operator: BinaryOperatorType.Multiply } inner
                && ((IsDeg2Rad(inner.Right) && IsRad2Deg(bin.Right)) || (IsRad2Deg(inner.Right) && IsDeg2Rad(bin.Right))))
            {
                bin.ReplaceWith(inner.Left.Detach());
            }
        }
    }

    private static bool IsRad2Deg(Expression e)
    {
        var u = Unparen(e);
        if (u is PrimitiveExpression { Value: float f } && MathF.Abs(f - 57.29578f) < 1e-4f)
            return true;
        var s = u.ToString().Replace(" ", "");
        return s is "Mathf.Rad2Deg" or "57.29578f" or "57.295776f" or "(180f/(float)Math.PI)" or "180f/(float)Math.PI";
    }

    private static void TryEuler(InvocationExpression inv)
    {
        if (inv.Target is not MemberReferenceExpression { MemberName: "Internal_FromEulerRad", Target: TypeReferenceExpression or IdentifierExpression { Identifier: "Quaternion" } } t
            || inv.Arguments.Count != 1) return;
        var origArg = inv.Arguments.Single();
        var arg = origArg;
        VariableDeclarationStatement? tempDecl = null;
        ExpressionStatement? prevAssign = null;
        if (arg is IdentifierExpression id)
        {
            if (FindSingleUseTemp(inv, id.Identifier) is { } d)
            {
                tempDecl = d;
                arg = d.Variables.Single().Initializer;
            }
            else if (FindEnclosingStatement(inv) is { } enclosingStmt
                && enclosingStmt.PrevSibling is ExpressionStatement
                {
                    Expression: AssignmentExpression
                    {
                        Operator: AssignmentOperatorType.Assign,
                        Left: IdentifierExpression lhs,
                        Right: ObjectCreateExpression { Type: SimpleType { Identifier: "Vector3" } } prevVec
                    }
                } prevEs
                && lhs.Identifier == id.Identifier)
            {
                arg = prevVec;
                if (!IsReadAfter(enclosingStmt, id.Identifier))
                    prevAssign = prevEs;
            }
        }
        Expression? euler = null;
        if (arg is ObjectCreateExpression { Type: SimpleType { Identifier: "Vector3" } or MemberType { MemberName: "Vector3" } } create && create.Arguments.Count == 3)
        {
            var stripped = create.Arguments.Select(StripDeg2Rad).ToList();
            if (!stripped.Any(s => s is null))
                euler = new InvocationExpression(new MemberReferenceExpression(t.Target.Clone(), "Euler"), stripped.Select(s => s!.Clone()));
        }
        else if (StripDeg2Rad(arg) is { } directDeg)
        {
            euler = new InvocationExpression(new MemberReferenceExpression(t.Target.Clone(), "Euler"), directDeg.Clone());
        }
        if (euler is null)
        {
            euler = new InvocationExpression(
                new MemberReferenceExpression(t.Target.Clone(), "Euler"),
                new BinaryOperatorExpression(origArg.Detach(), BinaryOperatorType.Multiply, new PrimitiveExpression(57.29578f)));
            tempDecl = null;
            prevAssign = null;
        }
        if (inv.Parent is ExpressionStatement es
            && es.NextSibling is ExpressionStatement { Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: MemberReferenceExpression { MemberName: "rotation" } rotLhs, Right: DefaultValueExpression } } nextRot)
        {
            nextRot.Expression = new AssignmentExpression(rotLhs.Detach(), euler);
            es.Remove();
        }
        else
            inv.ReplaceWith(euler);
        tempDecl?.Remove();
        prevAssign?.Remove();
    }

    private static Statement? FindEnclosingStatement(AstNode node)
    {
        for (AstNode? a = node.Parent; a is not null; a = a.Parent)
            if (a is Statement s && s.Parent is BlockStatement)
                return s;
        return null;
    }

    private static bool IsReadAfter(Statement stmt, string name)
    {
        for (var s = stmt.NextSibling; s is not null; s = s.NextSibling)
            if (AstWalk.Collect<IdentifierExpression>(s, i => i.Identifier == name).Count > 0)
                return true;
        return false;
    }

    /// <summary><c>a * ((float)Math.PI / 180f)</c> → <c>a</c>.</summary>
    private static Expression? StripDeg2Rad(Expression? e)
    {
        e = Unparen(e);
        if (e is PrimitiveExpression { Value: 0f or 0 }) return e;
        if (e is BinaryOperatorExpression { Operator: BinaryOperatorType.Multiply } m)
        {
            if (IsDeg2Rad(m.Right)) return Unparen(m.Left);
            if (IsDeg2Rad(m.Left)) return Unparen(m.Right);
        }
        return null;
    }

    private static bool IsDeg2Rad(Expression e)
    {
        e = Unparen(e);
        if (e is PrimitiveExpression { Value: float f } && MathF.Abs(f - 0.0174532924f) < 1e-6f)
            return true;
        if (e is BinaryOperatorExpression { Operator: BinaryOperatorType.Divide, Left: var l, Right: var r })
        {
            var ls = Unparen(l).ToString().Replace(" ", "");
            var rs = Unparen(r).ToString().Replace(" ", "");
            if ((ls.EndsWith(".PI", StringComparison.Ordinal) || ls == "PI") && rs is "180f" or "180" or "180.0")
                return true;
        }
        var s = e.ToString().Replace(" ", "");
        return s is "((float)Math.PI/180f)" or "(float)Math.PI/180f" or "(MathF.PI/180f)" or "MathF.PI/180f" or "Mathf.Deg2Rad" or "0.0174532924f" or "0.017453292f";
    }

    private static void FoldQuaternionMultiply(SyntaxTree tree)
    {
        foreach (var oce in AstWalk.Collect<ObjectCreateExpression>(tree, static c =>
            c.Arguments.Count == 4 && c.Type is SimpleType { Identifier: "Quaternion" } or MemberType { MemberName: "Quaternion" }))
        {
            if (oce.Parent is null) continue;
            var args = oce.Arguments.ToList();
            if (!TryParseQuatSum(args[0], out var xTerms) || !TryParseQuatSum(args[1], out var yTerms)
                || !TryParseQuatSum(args[2], out var zTerms) || !TryParseQuatSum(args[3], out var wTerms))
                continue;

            var ww = wTerms.FirstOrDefault(t => t.Sign == 1 && t.L.MemberName == "w" && t.R.MemberName == "w");
            if (ww.L is null || ww.R is null) continue;
            var lhs = ww.L.Target;
            var rhs = ww.R.Target;
            if (!IsPureVectorSource(lhs) || !IsPureVectorSource(rhs)) continue;

            var wExpected = new (string Ca, string Cb, int Sign)[]
                { ("w", "w", 1), ("x", "x", -1), ("y", "y", -1), ("z", "z", -1) };
            if (!MatchesQuatTerms(wTerms, lhs, rhs, wExpected)) continue;

            var xExpected = new (string Ca, string Cb, int Sign)[]
                { ("w", "x", 1), ("x", "w", 1), ("y", "z", 1), ("z", "y", -1) };
            var yExpected = new (string Ca, string Cb, int Sign)[]
                { ("w", "y", 1), ("y", "w", 1), ("z", "x", 1), ("x", "z", -1) };
            var zExpected = new (string Ca, string Cb, int Sign)[]
                { ("w", "z", 1), ("z", "w", 1), ("x", "y", 1), ("y", "x", -1) };

            Expression? a = null, b = null;
            if (MatchesQuatTerms(xTerms, lhs, rhs, xExpected)
                && MatchesQuatTerms(yTerms, lhs, rhs, yExpected)
                && MatchesQuatTerms(zTerms, lhs, rhs, zExpected))
            {
                a = lhs;
                b = rhs;
            }
            else if (MatchesQuatTerms(xTerms, rhs, lhs, xExpected)
                && MatchesQuatTerms(yTerms, rhs, lhs, yExpected)
                && MatchesQuatTerms(zTerms, rhs, lhs, zExpected))
            {
                a = rhs;
                b = lhs;
            }
            if (a is null || b is null) continue;

            var parentBlock = oce.GetParent<BlockStatement>();
            var mul = new BinaryOperatorExpression(a.Clone(), BinaryOperatorType.Multiply, b.Clone());
            oce.ReplaceWith(mul);
            InlineAdjacentQuaternionTemps(parentBlock);
        }
    }

    private static bool TryParseQuatSum(Expression expr, out List<(int Sign, MemberReferenceExpression L, MemberReferenceExpression R)> terms)
    {
        var parsed = new List<(int Sign, MemberReferenceExpression L, MemberReferenceExpression R)>(4);
        var ok = true;
        void Walk(Expression e, int sign)
        {
            if (!ok) return;
            e = Unparen(e);
            switch (e)
            {
                case UnaryOperatorExpression { Operator: UnaryOperatorType.Minus } u:
                    Walk(u.Expression, -sign);
                    return;
                case UnaryOperatorExpression { Operator: UnaryOperatorType.Plus } u:
                    Walk(u.Expression, sign);
                    return;
                case BinaryOperatorExpression { Operator: BinaryOperatorType.Add } add:
                    Walk(add.Left, sign);
                    Walk(add.Right, sign);
                    return;
                case BinaryOperatorExpression { Operator: BinaryOperatorType.Subtract } sub:
                    Walk(sub.Left, sign);
                    Walk(sub.Right, -sign);
                    return;
                case BinaryOperatorExpression { Operator: BinaryOperatorType.Multiply } mul
                    when Unparen(mul.Left) is MemberReferenceExpression { MemberName: "x" or "y" or "z" or "w" } ml
                    && Unparen(mul.Right) is MemberReferenceExpression { MemberName: "x" or "y" or "z" or "w" } mr:
                    parsed.Add((sign, ml, mr));
                    return;
                default:
                    ok = false;
                    return;
            }
        }
        Walk(expr, 1);
        terms = parsed;
        return ok && parsed.Count == 4;
    }

    private static bool MatchesQuatTerms(
        List<(int Sign, MemberReferenceExpression L, MemberReferenceExpression R)> terms,
        Expression a,
        Expression b,
        (string Ca, string Cb, int Sign)[] expected)
    {
        var used = new bool[4];
        foreach (var (ca, cb, sign) in expected)
        {
            var matched = false;
            for (var i = 0; i < 4; i++)
            {
                if (used[i] || terms[i].Sign != sign) continue;
                var (l, r) = (terms[i].L, terms[i].R);
                if ((l.MemberName == ca && l.Target.IsMatch(a) && r.MemberName == cb && r.Target.IsMatch(b))
                    || (l.MemberName == cb && l.Target.IsMatch(b) && r.MemberName == ca && r.Target.IsMatch(a)))
                {
                    used[i] = true;
                    matched = true;
                    break;
                }
            }
            if (!matched) return false;
        }
        return true;
    }

    private static void InlineAdjacentQuaternionTemps(BlockStatement? block)
    {
        if (block is null) return;
        bool changed;
        do
        {
            changed = false;
            var stmts = block.Statements.ToList();
            for (var i = 0; i + 1 < stmts.Count; i++)
            {
                if (stmts[i] is not VariableDeclarationStatement { Variables.Count: 1 } decl) continue;
                var v = decl.Variables.Single();
                if (decl.Type is not (SimpleType { Identifier: "Quaternion" } or MemberType { MemberName: "Quaternion" })
                    || v.Initializer is null)
                    continue;
                if (stmts[i + 1] is not (VariableDeclarationStatement or ExpressionStatement)) continue;
                if (AstWalk.Collect<IdentifierExpression>(block, id => id.Identifier == v.Name) is not [var use]) continue;
                if (!IsDescendantOf(use, stmts[i + 1])) continue;
                if (use.Parent is AssignmentExpression a && a.Left == use) continue;
                if (use.Parent is DirectionExpression) continue;
                var replacement = v.Initializer.Detach();
                if (replacement is BinaryOperatorExpression && use.Parent is BinaryOperatorExpression or MemberReferenceExpression)
                    replacement = new ParenthesizedExpression(replacement);
                use.ReplaceWith(replacement);
                decl.Remove();
                changed = true;
                break;
            }
        } while (changed);
    }

    private static VariableDeclarationStatement? FindSingleUseTemp(AstNode use, string name)
    {
        Statement? stmt = null;
        for (AstNode? a = use.Parent; a is not null; a = a.Parent)
            if (a is Statement s && s.Parent is BlockStatement) { stmt = s; break; }
        if (stmt?.Parent is not BlockStatement block) return null;
        var decl = block.Statements.OfType<VariableDeclarationStatement>().FirstOrDefault(d => d.Variables.Count == 1 && d.Variables.Single().Name == name);
        if (decl is null) return null;
        var count = 0;
        AstWalk.Visit<IdentifierExpression>(block, i => { if (i.Identifier == name) count++; });
        return count == 1 ? decl : null;
    }

    private static void InlinePureComponentTemps(SyntaxTree tree)
    {
        var blocks = new Dictionary<BlockStatement, List<(VariableDeclarationStatement Decl, VariableInitializer Var)>>();
        AstWalk.Visit<VariableDeclarationStatement>(tree, decl =>
        {
            if (decl.Variables.Count != 1 || decl.Parent is not BlockStatement block) return;
            var v = decl.Variables.Single();
            if (v.Initializer is MemberReferenceExpression { MemberName: "x" or "y" or "z" or "w", Target: MemberReferenceExpression { Target: TypeReferenceExpression or IdentifierExpression { Identifier: "Vector3" or "Vector2" or "Quaternion" } } inner }
                && inner.MemberName is ("zero" or "one" or "up" or "down" or "left" or "right" or "forward" or "back" or "identity"))
            {
                if (!blocks.TryGetValue(block, out var list))
                    blocks[block] = list = new List<(VariableDeclarationStatement, VariableInitializer)>();
                list.Add((decl, v));
            }
        });
        foreach (var (block, list) in blocks)
        {
            var byName = new Dictionary<string, List<IdentifierExpression>>(StringComparer.Ordinal);
            AstWalk.Visit<IdentifierExpression>(block, id =>
            {
                if (!byName.TryGetValue(id.Identifier, out var uses))
                    byName[id.Identifier] = uses = new List<IdentifierExpression>();
                uses.Add(id);
            });
            foreach (var (decl, v) in list)
            {
                if (!AstWalk.IsAttachedTo(decl, block)) continue;
                var attachedUses = byName.TryGetValue(v.Name, out var rawUses)
                    ? rawUses.Where(u => AstWalk.IsAttachedTo(u, block)).ToList()
                    : null;
                if (attachedUses is null || attachedUses.Count != 1) continue;
                attachedUses[0].ReplaceWith(v.Initializer.Detach());   // constant static property: reordering the read is unobservable
                decl.Remove();
            }
        }
    }

    private static void CollapseIdentityVectorCreate(SyntaxTree tree)
    {
        var creates = AstWalk.Collect<ObjectCreateExpression>(tree, static c => TryGetVectorStructInfo(c.Type, out _));
        foreach (var create in creates)
        {
            if (create.Parent is null || !TryGetVectorStructInfo(create.Type, out var info)) continue;
            if (create.Arguments.Count != info.Components.Length) continue;
            var args = create.Arguments.ToList();
            if (args[0] is not MemberReferenceExpression firstMember || firstMember.MemberName != info.Components[0]) continue;
            var src = firstMember.Target;
            if (!IsPureVectorSource(src)) continue;
            var srcStr = src.ToString();
            var match = true;
            for (var k = 1; k < info.Components.Length; k++)
            {
                if (args[k] is not MemberReferenceExpression mk || mk.MemberName != info.Components[k] || mk.Target.ToString() != srcStr)
                {
                    match = false;
                    break;
                }
            }
            if (!match) continue;
            var expectedType = create.Annotation<ResolveResult>()?.Type
                ?? create.Type.Annotation<TypeResolveResult>()?.Type;
            var srcType = src.Annotation<ResolveResult>()?.Type
                ?? firstMember.Annotation<MemberResolveResult>()?.Member.DeclaringType;
            if (expectedType is not null && srcType is not null && !expectedType.Equals(srcType))
                continue;
            create.ReplaceWith(src.Detach());
        }
    }

    private static bool TryGetVectorStructInfo(AstType typeNode, out (string ShortName, string[] Components) info)
    {
        var shortName = typeNode switch
        {
            SimpleType st => st.Identifier,
            MemberType mt => mt.MemberName,
            _ => null,
        };
        info = shortName switch
        {
            "Vector2" => ("Vector2", ["x", "y"]),
            "Vector3" => ("Vector3", ["x", "y", "z"]),
            "Vector4" => ("Vector4", ["x", "y", "z", "w"]),
            "Quaternion" => ("Quaternion", ["x", "y", "z", "w"]),
            "Color" => ("Color", ["r", "g", "b", "a"]),
            "Color32" => ("Color32", ["r", "g", "b", "a"]),
            _ => default,
        };
        return info.Components is not null;
    }

}
