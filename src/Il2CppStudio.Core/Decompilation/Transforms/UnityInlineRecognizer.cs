using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.CSharp.Syntax.PatternMatching;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>
/// Unity call shapes the C++ compiler inlined, restored to their source form:
/// <list type="bullet">
/// <item><c>Quaternion.Internal_FromEulerRad(new Vector3(a * k, b * k, c * k))</c> with <c>k = π/180</c> → <c>Quaternion.Euler(a, b, c)</c>
/// (Quaternion.Euler(x, y, z) is exactly <c>Internal_FromEulerRad(new Vector3(x, y, z) * Mathf.Deg2Rad)</c>).</item>
/// <item>A float temp <c>float z = V.z;</c> (pure static vector property, single later use) is inlined, so
/// <c>new Vector3(V.x, V.y, z)</c> can collapse to <c>V</c>.</item>
/// <item><c>T x = default(T); x = default(T);</c> → the first declaration only.</item>
/// </list>
/// </summary>
public static class UnityInlineRecognizer
{
    public static void Apply(SyntaxTree tree) => Apply(tree, AstWalk.ScanFlags(tree));

    internal static void Apply(SyntaxTree tree, in TreeFlags flags)
    {
        if (flags.HasVectorOps)
        {
            InlinePureComponentTemps(tree);
            InlineScalarComponentTemps(tree);
            CollapseIdentityVectorCreate(tree);
            CollapseLocalCopyChains(tree);
        }
        if (flags.HasTruncate)
            CollapseBankersRound(tree);
        else if (flags.HasRound)
            CollapseSimpleMathRound(tree);
        RemoveRepeatedDefault(tree);
        if (flags.HasVectorOps)
        {
            SimplifyDegRadRoundtrips(tree);
            foreach (var inv in AstWalk.Collect<InvocationExpression>(tree, static i =>
                i.Arguments.Count == 1 && i.Target is MemberReferenceExpression { MemberName: "Internal_FromEulerRad" or "Internal_ToEulerRad" or "Internal_MakePositive" or "Euler" }))
                TryQuaternionInternal(inv);
            FoldQuaternionMultiply(tree);
        }
    }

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
    private static Expression? StripDeg2Rad(Expression e)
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

    private static void InlineScalarComponentTemps(SyntaxTree tree)
    {
        foreach (var block in AstWalk.Collect<BlockStatement>(tree))
        {
            if (block.Parent is null) continue;
            var enclosingEntity = block.Ancestors.FirstOrDefault(static a => a is MethodDeclaration or ConstructorDeclaration or Accessor);
            HashSet<string>? localDeclNames = null;
            var changed = true;
            while (changed)
            {
                changed = false;
                var stmts = block.Statements.ToList();
                for (var i = 0; i < stmts.Count; i++)
                {
                    if (!TryGetScalarTempDef(stmts[i], out var name, out var rhs, out var isDecl)) continue;
                    if (!IsPureScalarComponentExpr(rhs)) continue;

                    if (!isDecl)
                    {
                        localDeclNames ??= CollectLocalDeclNames(enclosingEntity);
                        if (!localDeclNames.Contains(name)) continue;
                    }

                    var rhsDeps = CollectReferencedNames(rhs);
                    var useStmtIdx = -1;
                    var unsafeIntervening = false;
                    for (var j = i + 1; j < stmts.Count; j++)
                    {
                        if (stmts[j] is LabelStatement or GotoStatement or IfElseStatement or WhileStatement or DoWhileStatement or ForStatement or ForeachStatement or SwitchStatement or TryCatchStatement or ThrowStatement or ReturnStatement or YieldReturnStatement or YieldBreakStatement or BreakStatement or ContinueStatement)
                        {
                            unsafeIntervening = true;
                            break;
                        }
                        if (AstWalk.HasAny(stmts[j], n => n is IdentifierExpression id && id.Identifier == name))
                        {
                            useStmtIdx = j;
                            break;
                        }
                        if (stmts[j] is not (VariableDeclarationStatement or ExpressionStatement) || StatementHasCallOrMutates(stmts[j], rhsDeps))
                        {
                            unsafeIntervening = true;
                            break;
                        }
                    }
                    if (unsafeIntervening || useStmtIdx < 0) continue;

                    var useStmt = stmts[useStmtIdx];
                    var usesInStmt = AstWalk.Collect<IdentifierExpression>(useStmt, id => id.Identifier == name);
                    if (usesInStmt.Count != 1) continue;
                    var soleUse = usesInStmt[0];
                    if (soleUse.Parent is DirectionExpression
                        || (soleUse.Parent is AssignmentExpression ae && ae.Left == soleUse)
                        || soleUse.Parent is UnaryOperatorExpression { Operator: UnaryOperatorType.Increment or UnaryOperatorType.Decrement or UnaryOperatorType.PostIncrement or UnaryOperatorType.PostDecrement })
                        continue;

                    var insideVectorTarget = soleUse.Ancestors.Any(a =>
                        a is ObjectCreateExpression oce && TryGetVectorStructInfo(oce.Type, out _)
                        || a is AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: MemberReferenceExpression { MemberName: "x" or "y" or "z" or "w" or "r" or "g" or "b" or "a" } });
                    if (!insideVectorTarget) continue;

                    // Verify no other statement before any safe overwrite depends on this value.
                    if (isDecl)
                    {
                        var totalCount = 0;
                        AstWalk.Visit<IdentifierExpression>(block, id => { if (id.Identifier == name) totalCount++; });
                        if (totalCount != 1) continue;
                    }
                    else
                    {
                        var safeAfter = false;
                        var sawAnyAfterRef = false;
                        var sawJumpAfter = false;
                        for (var k = useStmtIdx + 1; k < stmts.Count; k++)
                        {
                            if (stmts[k] is LabelStatement or GotoStatement or ReturnStatement or BreakStatement or ContinueStatement or YieldReturnStatement or YieldBreakStatement or ThrowStatement
                                or IfElseStatement or WhileStatement or DoWhileStatement or ForStatement or ForeachStatement or SwitchStatement or TryCatchStatement)
                            {
                                sawJumpAfter = stmts.Skip(k).Any(static s => AstWalk.HasAny(s, static n => n is LabelStatement or GotoStatement));
                                for (var m = k; m < stmts.Count; m++)
                                {
                                    if (AstWalk.HasAny(stmts[m], n => n is IdentifierExpression id && id.Identifier == name))
                                    {
                                        sawAnyAfterRef = true;
                                        break;
                                    }
                                }
                                break;
                            }
                            if (stmts[k] is ExpressionStatement { Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: IdentifierExpression lid, Right: var rr } }
                                && lid.Identifier == name && !AstWalk.HasAny(rr, n => n is IdentifierExpression rId && rId.Identifier == name))
                            {
                                safeAfter = true; // cleanly overwritten unconditionally before any read or control flow
                                break;
                            }
                            if (AstWalk.HasAny(stmts[k], n => n is IdentifierExpression id && id.Identifier == name))
                            {
                                sawAnyAfterRef = true;
                                break;
                            }
                        }
                        if (!safeAfter)
                        {
                            // Without an unconditional overwrite later in the same block, only safe if this block IS the method/accessor body
                            // and `name` is never referenced or jumped past afterwards.
                            safeAfter = block.Parent is MethodDeclaration or ConstructorDeclaration or Accessor
                                && !sawAnyAfterRef && !sawJumpAfter;
                        }
                        if (!safeAfter) continue;
                    }

                    var replacement = rhs.Detach();
                    if (replacement is BinaryOperatorExpression && soleUse.Parent is BinaryOperatorExpression or UnaryOperatorExpression or MemberReferenceExpression)
                        replacement = new ParenthesizedExpression(replacement);
                    soleUse.ReplaceWith(replacement);
                    stmts[i].Remove();
                    changed = true;
                    break;
                }
            }
        }
    }

    private static HashSet<string> CollectLocalDeclNames(AstNode? root)
    {
        var set = new HashSet<string>(StringComparer.Ordinal);
        if (root is null) return set;
        AstWalk.Visit<VariableInitializer>(root, vi => set.Add(vi.Name));
        return set;
    }

    private static bool TryGetScalarTempDef(Statement stmt, out string name, out Expression rhs, out bool isDecl)
    {
        name = "";
        rhs = null!;
        isDecl = false;
        if (stmt is VariableDeclarationStatement { Variables.Count: 1, Type: PrimitiveType { Keyword: "float" or "double" or "byte" } } decl
            && decl.Variables.Single() is { Initializer: {} init } v
            && init is not DefaultValueExpression)
        {
            name = v.Name;
            rhs = init;
            isDecl = true;
            return true;
        }
        if (stmt is ExpressionStatement
            {
                Expression: AssignmentExpression
                {
                    Operator: AssignmentOperatorType.Assign,
                    Left: IdentifierExpression lhs,
                    Right: {} r
                }
            }
            && r is not DefaultValueExpression
            && IsPureScalarComponentExpr(r)
            && !AstWalk.HasAny(r, n => n is IdentifierExpression id && id.Identifier == lhs.Identifier))
        {
            name = lhs.Identifier;
            rhs = r;
            isDecl = false;
            return true;
        }
        return false;
    }

    private static bool IsPureScalarComponentExpr(Expression e) => Unparen(e) switch
    {
        PrimitiveExpression => true,
        IdentifierExpression or ThisReferenceExpression or TypeReferenceExpression => true,
        MemberReferenceExpression { MemberName: "x" or "y" or "z" or "w" or "r" or "g" or "b" or "a" or "position" or "localPosition" or "rotation" or "localRotation" or "forward" or "right" or "up" or "down" or "left" or "back" or "zero" or "one" or "identity" or "deltaTime" } m => IsPureVectorSource(m.Target),
        MemberReferenceExpression m => EmptyIfRemover.IsPure(m) && HasLocalOrThisRootOrType(m),
        UnaryOperatorExpression { Operator: UnaryOperatorType.Minus or UnaryOperatorType.Plus } u => IsPureScalarComponentExpr(u.Expression),
        BinaryOperatorExpression { Operator: BinaryOperatorType.Add or BinaryOperatorType.Subtract or BinaryOperatorType.Multiply or BinaryOperatorType.Divide } b =>
            IsPureScalarComponentExpr(b.Left) && IsPureScalarComponentExpr(b.Right),
        _ => false,
    };

    private static bool HasLocalOrThisRootOrType(Expression e) => e switch
    {
        IdentifierExpression or ThisReferenceExpression or TypeReferenceExpression => true,
        MemberReferenceExpression m => HasLocalOrThisRootOrType(m.Target),
        _ => false,
    };

    private static HashSet<string> CollectReferencedNames(Expression e)
    {
        var names = new HashSet<string>(StringComparer.Ordinal);
        AstWalk.Visit<IdentifierExpression>(e, id => names.Add(id.Identifier));
        AstWalk.Visit<MemberReferenceExpression>(e, mr => names.Add(mr.MemberName));
        return names;
    }

    private static bool StatementHasCallOrMutates(Statement s, HashSet<string> deps)
    {
        if (AstWalk.HasAny(s, n => n is InvocationExpression or ObjectCreateExpression or DirectionExpression
            or YieldReturnStatement or YieldBreakStatement or LabelStatement or GotoStatement))
            return true;
        if (AstWalk.HasAny(s, n => n is UnaryOperatorExpression
            {
                Operator: UnaryOperatorType.Increment or UnaryOperatorType.Decrement
                    or UnaryOperatorType.PostIncrement or UnaryOperatorType.PostDecrement
            } u && HasNameOrMember(u.Expression, deps)))
            return true;
        if (AstWalk.HasAny(s, n => n is AssignmentExpression ae && HasNameOrMember(ae.Left, deps)))
            return true;
        return false;
    }

    private static bool HasNameOrMember(AstNode root, HashSet<string> deps) =>
        (root is IdentifierExpression rid && deps.Contains(rid.Identifier))
        || (root is MemberReferenceExpression rmr && deps.Contains(rmr.MemberName))
        || AstWalk.HasAny(root, x => (x is IdentifierExpression id && deps.Contains(id.Identifier))
            || (x is MemberReferenceExpression mr && deps.Contains(mr.MemberName)));

    private static void CollapseLocalCopyChains(SyntaxTree tree)
    {
        foreach (var block in AstWalk.Collect<BlockStatement>(tree))
        {
            if (block.Parent is null) continue;
            var enclosing = block.Ancestors.FirstOrDefault(static a => a is MethodDeclaration or ConstructorDeclaration or Accessor);
            HashSet<string>? localAndParamNames = null;
            var changed = true;
            while (changed)
            {
                changed = false;
                var stmts = block.Statements.ToList();
                for (var i = 0; i < stmts.Count; i++)
                {
                    if (stmts[i] is not VariableDeclarationStatement { Variables.Count: 1 } decl) continue;
                    var v = decl.Variables.Single();
                    if (decl.Type is ComposedType { HasRefSpecifier: true } || v.Initializer is not IdentifierExpression srcId)
                        continue;

                    var copyName = v.Name;
                    var srcName = srcId.Identifier;
                    if (copyName == srcName) continue;

                    localAndParamNames ??= CollectLocalAndParamNames(enclosing);
                    var srcIsNonLocal = !localAndParamNames.Contains(srcName);

                    var uses = AstWalk.Collect<IdentifierExpression>(block, id => id.Identifier == copyName);
                    if (uses.Count != 1) continue;
                    var soleUse = uses[0];
                    if (soleUse.Parent is DirectionExpression
                        || (soleUse.Parent is AssignmentExpression ae && ae.Left == soleUse)
                        || soleUse.Parent is UnaryOperatorExpression { Operator: UnaryOperatorType.Increment or UnaryOperatorType.Decrement or UnaryOperatorType.PostIncrement or UnaryOperatorType.PostDecrement })
                        continue;

                    // Verify `srcName` is not reassigned, field-mutated, or passed by ref/out between decl and soleUse,
                    // and no LabelStatement sits in between.
                    var safe = true;
                    Statement? useStmt = null;
                    for (AstNode? a = soleUse.Parent; a is not null; a = a.Parent)
                        if (a is Statement st && st.Parent == block) { useStmt = st; break; }
                    if (useStmt is null) continue;

                    for (var j = i + 1; j < stmts.Count; j++)
                    {
                        var cur = stmts[j];
                        if (cur == useStmt)
                        {
                            // Ensure srcName is not mutated (or called across if non-local) within useStmt before soleUse.
                            var stack = new Stack<AstNode>(16);
                            stack.Push(cur);
                            while (stack.Count > 0)
                            {
                                var n = stack.Pop();
                                if (n == soleUse) break;
                                if (IsNodeMutationOrNonLocalHazard(n, srcName, srcIsNonLocal, soleUse)) { safe = false; break; }
                                var ch = n.LastChild;
                                while (ch is not null) { stack.Push(ch); ch = ch.PrevSibling; }
                            }
                            break;
                        }
                        if (cur is LabelStatement or GotoStatement) { safe = false; break; }
                        if (AstWalk.HasAny(cur, n => IsNodeMutationOrNonLocalHazard(n, srcName, srcIsNonLocal, ignoreAncestorsOf: null)))
                        {
                            safe = false;
                            break;
                        }
                    }
                    if (!safe) continue;

                    // Preserve exact ResolveResult on srcId / copy if available.
                    var replacement = srcId.Detach();
                    soleUse.ReplaceWith(replacement);
                    decl.Remove();
                    changed = true;
                    break;
                }
            }
        }
    }

    private static HashSet<string> CollectLocalAndParamNames(AstNode? entity)
    {
        var set = new HashSet<string>(StringComparer.Ordinal);
        if (entity is null) return set;
        AstWalk.Visit<VariableInitializer>(entity, vi => set.Add(vi.Name));
        if (entity is MethodDeclaration md)
            foreach (var p in md.Parameters) set.Add(p.Name);
        else if (entity is ConstructorDeclaration cd)
            foreach (var p in cd.Parameters) set.Add(p.Name);
        else if (entity is Accessor)
            set.Add("value");
        return set;
    }

    private static bool IsNodeMutationOrNonLocalHazard(AstNode n, string srcName, bool srcIsNonLocal, AstNode? ignoreAncestorsOf)
    {
        if (srcIsNonLocal && n is InvocationExpression or ObjectCreateExpression or YieldReturnStatement or YieldBreakStatement)
            return ignoreAncestorsOf is null || !IsDescendantOf(ignoreAncestorsOf, n);
        if (n is DirectionExpression d && MatchesNameOrMemberOrDescendant(d.Expression, srcName))
            return true;
        if (n is AssignmentExpression a && MatchesNameOrMemberOrDescendant(a.Left, srcName))
            return true;
        if (n is UnaryOperatorExpression { Operator: UnaryOperatorType.Increment or UnaryOperatorType.Decrement or UnaryOperatorType.PostIncrement or UnaryOperatorType.PostDecrement } u
            && MatchesNameOrMemberOrDescendant(u.Expression, srcName))
            return true;
        return false;
    }

    private static bool MatchesNameOrMemberOrDescendant(AstNode root, string name) =>
        MatchesNameOrMember(root, name) || AstWalk.HasAny(root, x => MatchesNameOrMember(x, name));

    private static bool MatchesNameOrMember(AstNode x, string name) =>
        (x is IdentifierExpression xi && xi.Identifier == name)
        || (x is MemberReferenceExpression xm && xm.MemberName == name);

    private static bool IsPureVectorSource(Expression e) => e switch
    {
        IdentifierExpression => true,
        MemberReferenceExpression { Target: TypeReferenceExpression or ThisReferenceExpression or IdentifierExpression { Identifier: "Vector3" or "Vector2" or "Quaternion" } } => true,
        _ => EmptyIfRemover.IsPure(e),
    };

    private static void RemoveRepeatedDefault(SyntaxTree tree)
    {
        foreach (var decl in AstWalk.Collect<VariableDeclarationStatement>(tree, static d => d.Variables.Count == 1 && d.Parent is BlockStatement))
        {
            if (!AstWalk.IsAttachedTo(decl, tree)) continue;
            var v = decl.Variables.Single();
            if (v.Initializer is not DefaultValueExpression) continue;
            if (decl.NextSibling is ExpressionStatement { Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: IdentifierExpression l, Right: DefaultValueExpression } } next
                && l.Identifier == v.Name && AstWalk.IsAttachedTo(next, tree))
                next.Remove();
        }
    }

    // ------------------------------------------------------------------ inlined IEEE banker's rounding (Mathf.RoundToInt / Math.Round)

    private static void CollapseBankersRound(SyntaxTree tree)
    {
        var useMathf = HasUnityEngineContext(tree);
        foreach (var entity in AstWalk.Collect<EntityDeclaration>(tree))
        {
            var methodBody = entity switch
            {
                MethodDeclaration m => m.Body,
                ConstructorDeclaration c => c.Body,
                Accessor a => a.Body,
                _ => null,
            };
            if (methodBody is null) continue;

            var progress = true;
            while (progress)
            {
                progress = false;
                var blocks = new List<BlockStatement> { methodBody };
                AstWalk.CollectInto(methodBody, blocks);
                foreach (var block in blocks)
                {
                    if (!ReferenceEquals(block, methodBody) && !AstWalk.IsAttachedTo(block, methodBody)) continue;
                    if (TryCollapseBlockBankersRound(methodBody, block, useMathf))
                    {
                        progress = true;
                        break;
                    }
                }
            }

            if (useMathf)
                CollapseSimpleMathRound(entity, methodBody);
        }
    }

    private static bool HasUnityEngineContext(SyntaxTree tree)
    {
        foreach (var u in tree.Children.OfType<UsingDeclaration>())
            if (u.Namespace == "UnityEngine") return true;
        return AstWalk.HasAny(tree, static n =>
            n is IdentifierExpression { Identifier: "UnityEngine" or "Mathf" }
            || n is SimpleType { Identifier: "UnityEngine" or "Mathf" });
    }

    private static bool TryCollapseBlockBankersRound(BlockStatement methodBody, BlockStatement block, bool useMathf)
    {
        var stmts = block.Statements.ToList();
        for (var i = 0; i + 2 < stmts.Count; i++)
        {
            if (!TryMatchAssignOrDecl(stmts[i], out var truncVar, out var truncRhs)
                || !TryMatchMathCall(truncRhs, "Truncate", out var srcExpr)
                || StripDoubleCast(srcExpr) is not IdentifierExpression srcId)
                continue;

            var skippedDecls = new HashSet<string>(StringComparer.Ordinal);
            var idx = i + 1;
            SkipEmptyDecls(stmts, ref idx, skippedDecls);
            if (idx >= stmts.Count
                || !TryMatchAssignOrDecl(stmts[idx], out var diffVar, out var diffRhs)
                || !IsDiffSub(diffRhs, srcId.Identifier, truncVar))
                continue;
            var diffStmt = stmts[idx];
            var diffDeclaredRes = diffStmt is VariableDeclarationStatement;

            idx++;
            SkipEmptyDecls(stmts, ref idx, skippedDecls);
            Statement? copyStmt = null;
            string? copyVar = null;
            var copyRefName = srcId.Identifier;
            if (idx < stmts.Count
                && TryMatchAssignOrDecl(stmts[idx], out var cVar, out var cRhs)
                && StripDoubleCast(cRhs) is IdentifierExpression cId && cId.Identifier == srcId.Identifier)
            {
                copyStmt = stmts[idx];
                copyVar = cVar;
                copyRefName = cVar;
                idx++;
                SkipEmptyDecls(stmts, ref idx, skippedDecls);
            }

            if (idx >= stmts.Count || stmts[idx] is not IfElseStatement ifs)
                continue;
            if (!TryMatchBankersBranch(ifs, diffVar, truncVar, copyRefName, out var resVar, out var tieLabel))
                continue;
            diffDeclaredRes &= resVar == diffVar;

            LabelStatement? tieLabelStmt = null;
            ExpressionStatement? tieAssignStmt = null;
            GotoStatement? tieGotoStmt = null;
            string? joinLabel = null;
            if (tieLabel is not null)
            {
                tieLabelStmt = AstWalk.Collect<LabelStatement>(methodBody, ls => ls.Label == tieLabel).FirstOrDefault();
                if (tieLabelStmt is null || !TryMatchTieLabelBlock(tieLabelStmt, resVar, out tieAssignStmt, out tieGotoStmt, out joinLabel))
                    continue;
            }

            var deadCandidates = new HashSet<string>(skippedDecls, StringComparer.Ordinal) { truncVar, diffVar };
            if (copyVar is not null) deadCandidates.Add(copyVar);
            CollectAssignedLocals(ifs, deadCandidates);
            if (tieAssignStmt is not null) CollectAssignedLocals(tieAssignStmt, deadCandidates);

            var postIfGoto = ifs.NextSibling as GotoStatement;
            if (postIfGoto is not null && joinLabel is not null && postIfGoto.Label != joinLabel)
                postIfGoto = null;

            // Inline preceding `srcVar = <rhs>;` if srcVar is overwritten or never read again before overwrite.
            var removedDecls = new Dictionary<string, AstType>(StringComparer.Ordinal);
            Expression argExpr = srcId.Clone();
            Statement? prevSrcAssign = null;
            var inLoop = IsLoopBody(block);
            if (i > 0 && TryMatchPureSrcAssign(stmts[i - 1], srcId.Identifier, out var prevRhs)
                && IsVarDeadAfter(stmts[idx], methodBody, srcId.Identifier, joinLabel)
                && (!inLoop || !ContainsIdentifierBefore(block, i - 1, srcId.Identifier)))
            {
                prevSrcAssign = stmts[i - 1];
                argExpr = prevRhs.Clone();
                deadCandidates.Add(srcId.Identifier);
            }
            // One-step unwrap for `int t = Random.Range(...); float src = t;`
            if (Unparen(argExpr) is IdentifierExpression innerSrc
                && prevSrcAssign?.PrevSibling is Statement innerPrev
                && TryMatchPureSrcAssign(innerPrev, innerSrc.Identifier, out var innerRhs)
                && IsVarDeadAfter(stmts[idx], methodBody, innerSrc.Identifier, joinLabel)
                && (!inLoop || !ContainsIdentifierBefore(block, i - 2, innerSrc.Identifier)))
            {
                RecordRemovedDecls(innerPrev, removedDecls);
                innerPrev.Remove();
                argExpr = innerRhs.Clone();
                deadCandidates.Add(innerSrc.Identifier);
            }

            var srcIsDouble = IsDeclaredAsDouble(methodBody, srcId.Identifier)
                || (Unparen(argExpr) is IdentifierExpression argIdCheck && IsDeclaredAsDouble(methodBody, argIdCheck.Identifier));

            var anchorNext = ifs.NextSibling;
            var insertAnchor = stmts[i];

            // Record declarations before removing statements so any surviving reference elsewhere gets hoisted safely.
            RecordRemovedDecls(prevSrcAssign, removedDecls);
            RecordRemovedDecls(insertAnchor, removedDecls);
            RecordRemovedDecls(diffStmt, removedDecls);
            RecordRemovedDecls(copyStmt, removedDecls);
            RecordRemovedDecls(ifs, removedDecls);

            // Remove the inlined rounding block.
            prevSrcAssign?.Remove();
            diffStmt.Remove();
            copyStmt?.Remove();
            ifs.Remove();

            // Remove tieLabel + parity check + trailing goto if no other goto jumps to tieLabel.
            if (tieLabel is not null && tieLabelStmt is not null && !HasGotoTarget(methodBody, tieLabel))
            {
                RecordRemovedDecls(tieAssignStmt, removedDecls);
                tieAssignStmt?.Remove();
                tieGotoStmt?.Remove();
                tieLabelStmt.Remove();
            }

            // If postIfGoto falls directly through to joinLabel, drop the goto and check the label.
            var fellThroughJoin = false;
            if (postIfGoto is not null && joinLabel is not null
                && postIfGoto.NextSibling is LabelStatement nextLbl && nextLbl.Label == joinLabel)
            {
                anchorNext = nextLbl.NextSibling as Statement;
                postIfGoto.Remove();
                postIfGoto = null;
                fellThroughJoin = true;
            }
            else if (postIfGoto is null && anchorNext is LabelStatement adjLbl && adjLbl.Label == joinLabel)
            {
                anchorNext = adjLbl.NextSibling as Statement;
                fellThroughJoin = true;
            }

            LabelStatement? joinLabelStmt = joinLabel is not null
                ? AstWalk.Collect<LabelStatement>(methodBody, ls => ls.Label == joinLabel).FirstOrDefault()
                : null;
            if (joinLabelStmt is not null && !HasGotoTarget(methodBody, joinLabel!))
            {
                if (ReferenceEquals(anchorNext, joinLabelStmt))
                    anchorNext = joinLabelStmt.NextSibling as Statement;
                joinLabelStmt.Remove();
                joinLabelStmt = null;
            }

            // Decide whether we can fold directly into the immediately following consumer statement
            // (ignoring any trailing uninitialized temp declarations), or emit `resVar = Mathf.RoundToInt(argExpr);` / `Math.Round(argExpr);`.
            var anchorStmt = anchorNext as Statement;
            while (anchorStmt is not null && IsEmptyDecl(anchorStmt))
                anchorStmt = anchorStmt.NextSibling as Statement;
            var nextNonEmpty = insertAnchor.NextSibling as Statement;
            while (nextNonEmpty is not null && IsEmptyDecl(nextNonEmpty))
                nextNonEmpty = nextNonEmpty.NextSibling as Statement;

            var wantMathfInt = useMathf && !srcIsDouble && HasIntConsumer(block, anchorStmt, joinLabelStmt, resVar);
            Expression roundCall = wantMathfInt
                ? new InvocationExpression(new MemberReferenceExpression(new TypeReferenceExpression(new SimpleType("Mathf")), "RoundToInt"), argExpr)
                : new InvocationExpression(new MemberReferenceExpression(new TypeReferenceExpression(new SimpleType("Math")), "Round"), argExpr);

            var canInlineConsumer = wantMathfInt
                && postIfGoto is null
                && nextNonEmpty is not null
                && ReferenceEquals(nextNonEmpty, anchorStmt)
                && IsSoleIntConsumer(nextNonEmpty, resVar, methodBody, block);

            if (canInlineConsumer && (FoldOverflowGuardsInNode(anchorStmt!, resVar, roundCall)
                || TryReplaceDirectIntCast(anchorStmt!, resVar, roundCall)))
            {
                deadCandidates.Add(resVar);
                insertAnchor.Remove();
            }
            else
            {
                var trailingResDecl = false;
                if (!diffDeclaredRes)
                {
                    for (var s = insertAnchor.NextSibling as Statement; s is not null && IsEmptyDecl(s); s = s.NextSibling as Statement)
                    {
                        if (s is VariableDeclarationStatement vd && vd.Variables.Count == 1 && vd.Variables.Single().Name == resVar)
                        {
                            RecordRemovedDecls(vd, removedDecls);
                            vd.Remove();
                            trailingResDecl = true;
                            break;
                        }
                    }
                }
                var declareLocally = (diffDeclaredRes || trailingResDecl) && !HasRefOutside(methodBody, block, resVar);
                if (!declareLocally && (diffDeclaredRes || trailingResDecl))
                    removedDecls.TryAdd(resVar, new PrimitiveType("double"));
                Statement replacement = declareLocally
                    ? new VariableDeclarationStatement(new PrimitiveType("double"), resVar, roundCall)
                    : new ExpressionStatement(new AssignmentExpression(new IdentifierExpression(resVar), roundCall));
                block.Statements.InsertBefore(insertAnchor, replacement);
                insertAnchor.Remove();

                // Fold overflow guards on resVar in the remaining statements of this block and at joinLabel.
                for (var s = replacement.NextSibling as Statement; s is not null; s = s.NextSibling as Statement)
                {
                    FoldOverflowGuardsInNode(s, resVar, null);
                    if (ContainsUnconditionalAssign(s, resVar) || s is ReturnStatement or ThrowStatement) break;
                }
                if (!fellThroughJoin && joinLabelStmt is not null)
                {
                    for (var s = joinLabelStmt.NextSibling as Statement; s is not null && s is not LabelStatement; s = s.NextSibling as Statement)
                    {
                        FoldOverflowGuardsInNode(s, resVar, null);
                        if (ContainsUnconditionalAssign(s, resVar) || s is ReturnStatement or ThrowStatement or GotoStatement) break;
                    }
                }
            }

            PruneDeadLocalsAndLabels(methodBody, deadCandidates);
            EnsureReferencedDeclsPresent(methodBody, removedDecls);
            return true;
        }
        return false;
    }

    private static void CollapseSimpleMathRound(SyntaxTree tree)
    {
        if (!HasUnityEngineContext(tree)) return;
        foreach (var entity in AstWalk.Collect<EntityDeclaration>(tree))
        {
            var methodBody = entity switch
            {
                MethodDeclaration m => m.Body,
                ConstructorDeclaration c => c.Body,
                Accessor a => a.Body,
                _ => null,
            };
            if (methodBody is not null)
                CollapseSimpleMathRound(entity, methodBody);
        }
    }

    private static void CollapseSimpleMathRound(EntityDeclaration entity, BlockStatement methodBody)
    {
        var floatNames = CollectFloatLocalAndParamNames(entity, methodBody);

        // 1. Direct (int)Math.Round(floatExpr) -> Mathf.RoundToInt(floatExpr)
        foreach (var cast in AstWalk.Collect<CastExpression>(methodBody))
        {
            if (cast.Parent is null || !IsInt32Type(cast.Type)) continue;
            if (!TryMatchMathCall(cast.Expression, "Round", out var roundArg)) continue;
            var floatExpr = StripDoubleCast(roundArg);
            if (!IsSingleTyped(floatExpr, floatNames)) continue;
            cast.ReplaceWith(MakeRoundToInt(floatExpr.Detach()));
        }

        // 2. Single-use local: double tmp = Math.Round(floatExpr); ... (int)tmp ...
        var deadVars = new HashSet<string>(StringComparer.Ordinal);
        foreach (var block in new[] { methodBody }.Concat(AstWalk.Collect<BlockStatement>(methodBody)).ToList())
        {
            if (!ReferenceEquals(block, methodBody) && !AstWalk.IsAttachedTo(block, methodBody)) continue;
            var stmts = block.Statements.ToList();
            for (var i = 0; i < stmts.Count; i++)
            {
                if (stmts[i].Parent is null) continue;
                if (!TryMatchAssignOrDecl(stmts[i], out var roundVar, out var roundRhs)
                    || !TryMatchMathCall(roundRhs, "Round", out var roundArg))
                    continue;
                var floatExpr = StripDoubleCast(roundArg);
                if (!IsSingleTyped(floatExpr, floatNames)) continue;

                var isDecl = stmts[i] is VariableDeclarationStatement;
                var refs = AstWalk.Collect<IdentifierExpression>(methodBody, id => id.Identifier == roundVar);
                var writes = 0;
                IdentifierExpression? soleRead = null;
                foreach (var r in refs)
                {
                    if (IsIdentifierWrite(r))
                        writes++;
                    else
                        soleRead = soleRead is null ? r : null;
                }
                if (writes != (isDecl ? 0 : 1) || refs.Count != (isDecl ? 1 : 2) || soleRead is null) continue;

                AstNode castNode = soleRead.Parent is ParenthesizedExpression ? soleRead.Parent : soleRead;
                while (castNode.Parent is ParenthesizedExpression p) castNode = p;
                if (castNode.Parent is not CastExpression cast || !IsInt32Type(cast.Type)) continue;

                Statement? useStmt = null;
                for (AstNode? a = cast.Parent; a is not null; a = a.Parent)
                    if (a is Statement st && st.Parent == block) { useStmt = st; break; }
                if (useStmt is null) continue;

                var argIsPureOrLocal = floatExpr is IdentifierExpression or PrimitiveExpression
                    || (floatExpr is InvocationExpression && ReferenceEquals(stmts[i].GetNextSibling(n => n is Statement), useStmt));
                if (!argIsPureOrLocal) continue;

                var safe = true;
                var floatUsesCall = AstWalk.HasAny(floatExpr, static n => n is InvocationExpression or MemberReferenceExpression);
                for (var j = i + 1; j < stmts.Count && !ReferenceEquals(stmts[j], useStmt); j++)
                {
                    var cur = stmts[j];
                    if (cur is LabelStatement or GotoStatement) { safe = false; break; }
                    if (floatUsesCall && !IsEmptyDecl(cur)) { safe = false; break; }
                }
                if (!safe) continue;

                cast.ReplaceWith(MakeRoundToInt(floatExpr.Detach()));
                stmts[i].Remove();
                deadVars.Add(roundVar);
            }
        }

        if (deadVars.Count > 0)
            PruneDeadLocalsAndLabels(methodBody, deadVars);
    }

    private static InvocationExpression MakeRoundToInt(Expression arg) =>
        new(new MemberReferenceExpression(new TypeReferenceExpression(new SimpleType("Mathf")), "RoundToInt"), arg);

    private static bool IsInt32Type(AstType type) =>
        type is PrimitiveType { Keyword: "int" } or SimpleType { Identifier: "Int32" };

    private static bool IsSingleTyped(Expression expr, HashSet<string> floatNames)
    {
        var unwrapped = Unparen(expr);
        if (unwrapped.Annotation<ResolveResult>()?.Type is { } t)
            return t.IsKnownType(KnownTypeCode.Single);
        return unwrapped switch
        {
            IdentifierExpression id => floatNames.Contains(id.Identifier),
            PrimitiveExpression { Value: float } => true,
            InvocationExpression { Target: MemberReferenceExpression { MemberName: "Range", Target: IdentifierExpression { Identifier: "Random" } or MemberReferenceExpression { MemberName: "Random" } } } inv
                => inv.Arguments.Any(a => a is PrimitiveExpression { Value: float } || (a.Annotation<ResolveResult>()?.Type?.IsKnownType(KnownTypeCode.Single) == true)),
            _ => false,
        };
    }

    private static HashSet<string> CollectFloatLocalAndParamNames(EntityDeclaration entity, BlockStatement methodBody)
    {
        var set = new HashSet<string>(StringComparer.Ordinal);
        if (entity is MethodDeclaration md)
            foreach (var p in md.Parameters)
                if (p.Type is PrimitiveType { Keyword: "float" } || p.Type?.Annotation<TypeResolveResult>()?.Type?.IsKnownType(KnownTypeCode.Single) == true)
                    set.Add(p.Name);
        foreach (var vd in AstWalk.Collect<VariableDeclarationStatement>(methodBody))
            if (vd.Type is PrimitiveType { Keyword: "float" } || vd.Type.Annotation<TypeResolveResult>()?.Type?.IsKnownType(KnownTypeCode.Single) == true)
                foreach (var v in vd.Variables)
                    set.Add(v.Name);
        return set;
    }

    private static bool IsIdentifierWrite(IdentifierExpression id) => id.Parent switch
    {
        VariableInitializer => true,
        AssignmentExpression a => ReferenceEquals(a.Left, id),
        DirectionExpression d => d.FieldDirection is FieldDirection.Out or FieldDirection.Ref,
        UnaryOperatorExpression u => u.Operator is UnaryOperatorType.Increment or UnaryOperatorType.Decrement or UnaryOperatorType.PostIncrement or UnaryOperatorType.PostDecrement,
        _ => false,
    };

    private static Expression Unparen(Expression e)
    {
        while (e is ParenthesizedExpression p) e = p.Expression;
        return e;
    }

    private static bool IsEmptyDecl(Statement s) =>
        s is VariableDeclarationStatement vd && vd.Variables.All(v => IsTrivialZeroInit(v.Initializer));

    private static void SkipEmptyDecls(List<Statement> stmts, ref int idx, HashSet<string> deadCandidates)
    {
        while (idx < stmts.Count && stmts[idx] is VariableDeclarationStatement vd && vd.Variables.All(v => IsTrivialZeroInit(v.Initializer)))
        {
            foreach (var v in vd.Variables) deadCandidates.Add(v.Name);
            idx++;
        }
    }

    private static bool IsTrivialZeroInit(Expression init) =>
        init is null || init is DefaultValueExpression or NullReferenceExpression
        || init is PrimitiveExpression { Value: 0 or 0L or 0u or 0UL or 0f or 0.0 or false };

    private static bool IsLoopBody(BlockStatement block) =>
        block.Parent is WhileStatement or DoWhileStatement or ForStatement or ForeachStatement;

    private static bool TryMatchAssignOrDecl(Statement stmt, out string name, out Expression rhs)
    {
        switch (stmt)
        {
            case ExpressionStatement { Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: IdentifierExpression id, Right: { } r } }:
                name = id.Identifier;
                rhs = r;
                return true;
            case VariableDeclarationStatement { Variables.Count: 1 } vd when vd.Variables.Single().Initializer is not null:
                var v = vd.Variables.Single();
                name = v.Name;
                rhs = v.Initializer;
                return true;
            default:
                name = "";
                rhs = null!;
                return false;
        }
    }

    private static bool TryMatchPureSrcAssign(Statement stmt, string expectedVar, out Expression rhs)
    {
        if (TryMatchAssignOrDecl(stmt, out var name, out rhs)
            && name == expectedVar
            && !AstWalk.HasAny(rhs, n => n is IdentifierExpression id && id.Identifier == expectedVar))
            return true;
        rhs = null!;
        return false;
    }

    private static bool TryMatchMathCall(Expression expr, string memberName, out Expression arg)
    {
        if (Unparen(expr) is InvocationExpression { Arguments.Count: 1, Target: MemberReferenceExpression mr } inv
            && mr.MemberName == memberName
            && (mr.Target is TypeReferenceExpression or IdentifierExpression { Identifier: "Math" }
                || (mr.Target is MemberReferenceExpression mrTarget && mrTarget.MemberName == "Math")))
        {
            arg = inv.Arguments.Single();
            return true;
        }
        arg = null!;
        return false;
    }

    private static bool IsDiffSub(Expression rhs, string srcVar, string truncVar)
    {
        if (Unparen(rhs) is not BinaryOperatorExpression { Operator: BinaryOperatorType.Subtract } sub) return false;
        var left = StripDoubleCast(Unparen(sub.Left));
        return left is IdentifierExpression lid && lid.Identifier == srcVar
            && Unparen(sub.Right) is IdentifierExpression rid && rid.Identifier == truncVar;
    }

    private static Expression StripDoubleCast(Expression e) =>
        Unparen(e) is CastExpression { Type: PrimitiveType { Keyword: "double" } } ce ? Unparen(ce.Expression) : Unparen(e);

    private static IfElseStatement? UnwrapSingleIf(Statement? stmt) => stmt switch
    {
        IfElseStatement ifs => ifs,
        BlockStatement { Statements.Count: 1 } bs => bs.Statements.Single() as IfElseStatement,
        _ => null,
    };

    private static bool TryReplaceDirectIntCast(Statement anchorStmt, string resVar, Expression roundCall)
    {
        var refs = AstWalk.Collect<IdentifierExpression>(anchorStmt, id => id.Identifier == resVar);
        if (refs.Count != 1) return false;
        var soleRef = refs[0];
        AstNode outer = soleRef;
        while (outer.Parent is ParenthesizedExpression paren) outer = paren;
        if (outer.Parent is not CastExpression cast || !IsInt32Type(cast.Type)) return false;
        ReplaceUnwrappingParens(cast, roundCall, anchorStmt);
        return true;
    }

    private static bool TryMatchBankersBranch(
        IfElseStatement ifs, string diffVar, string truncVar, string copyVar, out string resVar, out string? tieLabel)
    {
        resVar = "";
        tieLabel = null;
        var tIf = UnwrapSingleIf(ifs.TrueStatement);
        var fIf = UnwrapSingleIf(ifs.FalseStatement);
        if (tIf is null || fIf is null) return false;

        if (TryMatchHalfBranch(tIf, diffVar, copyVar, isCeiling: true, out var r1, out var l1)
            && TryMatchHalfBranch(fIf, diffVar, copyVar, isCeiling: false, out var r2, out var l2)
            && r1 == r2 && l1 == l2)
        {
            resVar = r1;
            tieLabel = l1;
            return true;
        }
        if (TryMatchHalfBranch(tIf, diffVar, copyVar, isCeiling: false, out r1, out l1)
            && TryMatchHalfBranch(fIf, diffVar, copyVar, isCeiling: true, out r2, out l2)
            && r1 == r2 && l1 == l2)
        {
            resVar = r1;
            tieLabel = l1;
            return true;
        }
        if (TryMatchInlineTieHalfBranch(tIf, diffVar, truncVar, copyVar, isCeiling: true, out r1)
            && TryMatchInlineTieHalfBranch(fIf, diffVar, truncVar, copyVar, isCeiling: false, out r2)
            && r1 == r2)
        {
            resVar = r1;
            tieLabel = null;
            return true;
        }
        if (TryMatchInlineTieHalfBranch(tIf, diffVar, truncVar, copyVar, isCeiling: false, out r1)
            && TryMatchInlineTieHalfBranch(fIf, diffVar, truncVar, copyVar, isCeiling: true, out r2)
            && r1 == r2)
        {
            resVar = r1;
            tieLabel = null;
            return true;
        }
        return false;
    }

    private static bool TryMatchHalfBranch(
        IfElseStatement inner, string diffVar, string copyVar, bool isCeiling, out string resVar, out string tieLabel)
    {
        resVar = "";
        tieLabel = "";
        if (Unparen(inner.Condition) is not BinaryOperatorExpression { Operator: BinaryOperatorType.InEquality } ne) return false;
        var hasDiff = Unparen(ne.Left) is IdentifierExpression d && d.Identifier == diffVar;
        if (!hasDiff) return false;
        var expectedHalf = isCeiling ? -0.5 : 0.5;
        if (!TryGetDoubleLiteral(ne.Right, out var halfVal) || !halfVal.Equals(expectedHalf)) return false;

        if (!TryMatchHalfRoundStmt(inner.TrueStatement, copyVar, isCeiling, expectedHalf, out var rId))
            return false;

        if (inner.FalseStatement is not BlockStatement { Statements.Count: >= 2 } tieBlock) return false;
        if (tieBlock.Statements.LastOrDefault() is not GotoStatement gs) return false;
        resVar = rId;
        tieLabel = gs.Label;
        return true;
    }

    private static bool TryMatchInlineTieHalfBranch(
        IfElseStatement inner, string diffVar, string truncVar, string copyVar, bool isCeiling, out string resVar)
    {
        resVar = "";
        if (Unparen(inner.Condition) is not BinaryOperatorExpression { Operator: BinaryOperatorType.Equality } eq) return false;
        if (Unparen(eq.Left) is not IdentifierExpression d || d.Identifier != diffVar) return false;
        var expectedHalf = isCeiling ? -0.5 : 0.5;
        if (!TryGetDoubleLiteral(eq.Right, out var halfVal) || !halfVal.Equals(expectedHalf)) return false;

        if (inner.TrueStatement is not BlockStatement { Statements.Count: 2 } tieBlock) return false;
        if (tieBlock.Statements.First() is not ExpressionStatement
            {
                Expression: AssignmentExpression
                {
                    Operator: AssignmentOperatorType.Assign,
                    Left: IdentifierExpression tieRes,
                    Right: { } tieRhs
                }
            }
            || Unparen(tieRhs) is not IdentifierExpression tieTrunc
            || tieTrunc.Identifier != truncVar)
            return false;
        if (tieBlock.Statements.Last() is not IfElseStatement { FalseStatement: null } parityIf) return false;
        if (!AstWalk.HasAny(parityIf.Condition, static n =>
                n is BinaryOperatorExpression { Operator: BinaryOperatorType.BitwiseAnd } ba
                && Unparen(ba.Right) is PrimitiveExpression { Value: 1 or 1L or 1u or 1UL }))
            return false;

        var adjustStmt = parityIf.TrueStatement switch
        {
            BlockStatement { Statements.Count: 1 } bs => bs.Statements.Single() as ExpressionStatement,
            ExpressionStatement es => es,
            _ => null,
        };
        var expectedDelta = isCeiling ? -1.0 : 1.0;
        var validDelta = adjustStmt?.Expression switch
        {
            AssignmentExpression adjAssign
                when Unparen(adjAssign.Left) is IdentifierExpression adjLeft
                && adjLeft.Identifier == tieRes.Identifier
                => adjAssign.Operator switch
                {
                    AssignmentOperatorType.Add => TryGetDoubleLiteral(adjAssign.Right, out var addVal) && addVal.Equals(expectedDelta),
                    AssignmentOperatorType.Subtract => TryGetDoubleLiteral(adjAssign.Right, out var subVal) && (-subVal).Equals(expectedDelta),
                    AssignmentOperatorType.Assign when Unparen(adjAssign.Right) is BinaryOperatorExpression { Operator: BinaryOperatorType.Add } addBin
                        && Unparen(addBin.Left) is IdentifierExpression bl && bl.Identifier == tieRes.Identifier
                        => TryGetDoubleLiteral(addBin.Right, out var binVal) && binVal.Equals(expectedDelta),
                    AssignmentOperatorType.Assign when Unparen(adjAssign.Right) is BinaryOperatorExpression { Operator: BinaryOperatorType.Subtract } subBin
                        && Unparen(subBin.Left) is IdentifierExpression sbl && sbl.Identifier == tieRes.Identifier
                        => TryGetDoubleLiteral(subBin.Right, out var sbinVal) && (-sbinVal).Equals(expectedDelta),
                    _ => false,
                },
            UnaryOperatorExpression
            {
                Operator: UnaryOperatorType.Increment or UnaryOperatorType.PostIncrement,
                Expression: var incExpr
            } when expectedDelta.Equals(1.0)
                && Unparen(incExpr) is IdentifierExpression incId && incId.Identifier == tieRes.Identifier
                => true,
            UnaryOperatorExpression
            {
                Operator: UnaryOperatorType.Decrement or UnaryOperatorType.PostDecrement,
                Expression: var decExpr
            } when expectedDelta.Equals(-1.0)
                && Unparen(decExpr) is IdentifierExpression decId && decId.Identifier == tieRes.Identifier
                => true,
            _ => false,
        };
        if (!validDelta) return false;

        if (!TryMatchHalfRoundStmt(inner.FalseStatement, copyVar, isCeiling, expectedHalf, out var roundRes))
            return false;
        if (roundRes != tieRes.Identifier) return false;

        resVar = tieRes.Identifier;
        return true;
    }

    private static bool TryMatchHalfRoundStmt(
        Statement stmt, string copyVar, bool isCeiling, double expectedHalf, out string resVar)
    {
        resVar = "";
        var roundStmt = stmt switch
        {
            BlockStatement { Statements.Count: 1 } bs => bs.Statements.Single() as ExpressionStatement,
            ExpressionStatement es => es,
            _ => null,
        };
        if (roundStmt?.Expression is not AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: IdentifierExpression rId, Right: { } callExpr })
            return false;
        if (!TryMatchMathCall(callExpr, isCeiling ? "Ceiling" : "Floor", out var innerArg)) return false;
        if (Unparen(innerArg) is not BinaryOperatorExpression binExpr
            || StripDoubleCast(binExpr.Left) is not IdentifierExpression cId || cId.Identifier != copyVar
            || !TryGetDoubleLiteral(binExpr.Right, out var addHalf))
            return false;
        var validHalf = binExpr.Operator == BinaryOperatorType.Add
            ? addHalf.Equals(expectedHalf)
            : isCeiling && binExpr.Operator == BinaryOperatorType.Subtract && addHalf.Equals(0.5);
        if (!validHalf) return false;
        resVar = rId.Identifier;
        return true;
    }

    private static bool TryMatchTieLabelBlock(
        LabelStatement labelStmt, string resVar, out ExpressionStatement tieAssignStmt, out GotoStatement? tieGotoStmt, out string? joinLabel)
    {
        tieAssignStmt = null!;
        tieGotoStmt = null;
        joinLabel = null;
        if (labelStmt.NextSibling is not ExpressionStatement
            {
                Expression: AssignmentExpression
                {
                    Operator: AssignmentOperatorType.Assign,
                    Left: IdentifierExpression lid,
                    Right: var rawRight
                }
            } es || lid.Identifier != resVar || Unparen(rawRight) is not ConditionalExpression condExpr)
            return false;
        if (!AstWalk.HasAny(condExpr.Condition, static n => n is BinaryOperatorExpression { Operator: BinaryOperatorType.BitwiseAnd } ba && Unparen(ba.Right) is PrimitiveExpression { Value: 1 or 1L or 1u or 1UL }))
            return false;
        tieAssignStmt = es;
        if (es.NextSibling is GotoStatement gs)
        {
            tieGotoStmt = gs;
            joinLabel = gs.Label;
        }
        else if (es.NextSibling is LabelStatement nextLbl)
        {
            joinLabel = nextLbl.Label;
        }
        return true;
    }

    private static void CollectAssignedLocals(AstNode root, HashSet<string> dest)
    {
        AstWalk.Visit<AssignmentExpression>(root, a =>
        {
            if (a.Left is IdentifierExpression id) dest.Add(id.Identifier);
        });
    }

    private static bool HasGotoTarget(BlockStatement methodBody, string label) =>
        AstWalk.HasAny(methodBody, n => n is GotoStatement g && g.Label == label);

    private static bool ContainsIdentifierBefore(BlockStatement block, int beforeExclusive, string name)
    {
        var idx = 0;
        foreach (var s in block.Statements)
        {
            if (idx >= beforeExclusive) break;
            if (AstWalk.HasAny(s, n => n is IdentifierExpression id && id.Identifier == name))
                return true;
            idx++;
        }
        return false;
    }

    private static bool IsVarDeadAfter(Statement afterStmt, BlockStatement methodBody, string varName, string? joinLabel)
    {
        // Walk forward in enclosing block(s) and optional joinLabel; safe iff we hit an unconditional assign/return before any read.
        for (var s = afterStmt.NextSibling as Statement; s is not null; s = s.NextSibling as Statement)
        {
            if (ContainsUnconditionalAssign(s, varName)) return true;
            if (AstWalk.HasAny(s, n => n is IdentifierExpression id && id.Identifier == varName)) return false;
            if (s is ReturnStatement or ThrowStatement) return true;
            if (s is GotoStatement) break;
        }
        if (afterStmt.Parent is BlockStatement parentBlock && !ReferenceEquals(parentBlock, methodBody))
        {
            var outer = parentBlock.Parent as Statement;
            while (outer is BlockStatement) outer = outer.Parent as Statement;
            if (outer is IfElseStatement ifs && outer.Parent is BlockStatement)
                return IsVarDeadAfter(ifs, methodBody, varName, joinLabel);
            return false;
        }
        if (joinLabel is not null)
        {
            var lbl = AstWalk.Collect<LabelStatement>(methodBody, ls => ls.Label == joinLabel).FirstOrDefault();
            if (lbl is not null)
            {
                for (var s = lbl.NextSibling as Statement; s is not null; s = s.NextSibling as Statement)
                {
                    if (ContainsUnconditionalAssign(s, varName)) return true;
                    if (AstWalk.HasAny(s, n => n is IdentifierExpression id && id.Identifier == varName)) return false;
                    if (s is ReturnStatement or ThrowStatement) return true;
                }
            }
        }
        return true;
    }

    private static bool ContainsUnconditionalAssign(Statement s, string varName) =>
        s is ExpressionStatement { Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: IdentifierExpression id, Right: var rhs } }
        && id.Identifier == varName
        && !AstWalk.HasAny(rhs, n => n is IdentifierExpression r && r.Identifier == varName);

    private static bool IsDeclaredAsDouble(BlockStatement methodBody, string varName)
    {
        foreach (var vd in AstWalk.Collect<VariableDeclarationStatement>(methodBody))
        {
            if (vd.Type is PrimitiveType { Keyword: "double" }
                && vd.Variables.Any(v => v.Name == varName))
                return true;
        }
        return false;
    }

    private static bool HasIntConsumer(BlockStatement block, Statement? afterStmt, LabelStatement? joinLabelStmt, string resVar)
    {
        for (var s = afterStmt; s is not null; s = s.NextSibling as Statement)
        {
            if (HasIntCastOrGuard(s, resVar)) return true;
            if (ContainsUnconditionalAssign(s, resVar) || s is ReturnStatement or ThrowStatement) break;
        }
        if (joinLabelStmt is not null)
        {
            for (var s = joinLabelStmt.NextSibling as Statement; s is not null && s is not LabelStatement; s = s.NextSibling as Statement)
            {
                if (HasIntCastOrGuard(s, resVar)) return true;
                if (ContainsUnconditionalAssign(s, resVar) || s is ReturnStatement or ThrowStatement or GotoStatement) break;
            }
        }
        return false;
    }

    private static bool HasIntCastOrGuard(AstNode scope, string resVar) =>
        AstWalk.HasAny(scope, n =>
            n is CastExpression { Type: PrimitiveType { Keyword: "int" } } ce && Unparen(ce.Expression) is IdentifierExpression id && id.Identifier == resVar);

    private static bool IsSoleIntConsumer(Statement consumer, string resVar, BlockStatement methodBody, BlockStatement block)
    {
        if (!HasIntCastOrGuard(consumer, resVar)) return false;
        // Require exactly one occurrence of resVar inside consumer (apart from the +Inf guard condition itself).
        var restHasRef = false;
        for (var s = consumer.NextSibling as Statement; s is not null; s = s.NextSibling as Statement)
        {
            if (ContainsUnconditionalAssign(s, resVar)) break;
            if (AstWalk.HasAny(s, n => n is IdentifierExpression id && id.Identifier == resVar)) { restHasRef = true; break; }
            if (s is ReturnStatement or ThrowStatement) break;
        }
        if (restHasRef) return false;
        // Also ensure resVar is not read elsewhere outside this block (unless overwritten at block/other branch).
        if (!ReferenceEquals(block, methodBody))
        {
            var outer = block.Parent as Statement;
            while (outer is not null && outer.Parent is not BlockStatement) outer = outer.Parent as Statement;
            if (outer is IfElseStatement ifs)
                return IsVarDeadAfter(ifs, methodBody, resVar, null);
            return false;
        }
        return true;
    }

    private static bool FoldOverflowGuardsInNode(AstNode scope, string resVar, Expression? inlineIntExpr)
    {
        var folded = false;
        foreach (var cond in AstWalk.Collect<ConditionalExpression>(scope))
        {
            if (!AstWalk.IsAttachedTo(cond, scope)) continue;
            if (!IsResNotPosInf(cond.Condition, resVar)) continue;
            if (!IsMinIntFallback(cond.FalseExpression)) continue;
            var replacement = InlineCastInReplacement(Unparen(cond.TrueExpression), resVar, inlineIntExpr, out var ok);
            if (!ok) continue;
            ReplaceUnwrappingParens(cond, replacement, scope);
            folded = true;
        }
        foreach (var bin in AstWalk.Collect<BinaryOperatorExpression>(scope))
        {
            if (!AstWalk.IsAttachedTo(bin, scope)) continue;
            if (bin.Operator == BinaryOperatorType.ConditionalOr)
            {
                Expression? keep = IsResEqPosInf(bin.Left, resVar) ? bin.Right
                                 : IsResEqPosInf(bin.Right, resVar) ? bin.Left : null;
                if (keep is null) continue;
                var replacement = InlineCastInReplacement(Unparen(keep), resVar, inlineIntExpr, out var ok);
                if (!ok) continue;
                ReplaceUnwrappingParens(bin, replacement, scope);
                folded = true;
            }
            else if (bin.Operator == BinaryOperatorType.ConditionalAnd)
            {
                Expression? keep = IsResNotPosInf(bin.Left, resVar) ? bin.Right
                                 : IsResNotPosInf(bin.Right, resVar) ? bin.Left : null;
                if (keep is null) continue;
                var replacement = InlineCastInReplacement(Unparen(keep), resVar, inlineIntExpr, out var ok);
                if (!ok) continue;
                ReplaceUnwrappingParens(bin, replacement, scope);
                folded = true;
            }
        }
        return folded;
    }

    private static Expression InlineCastInReplacement(Expression expr, string resVar, Expression? inlineIntExpr, out bool ok)
    {
        ok = true;
        if (inlineIntExpr is null) return expr;
        if (expr is CastExpression selfCast && selfCast.Type is PrimitiveType { Keyword: "int" }
            && Unparen(selfCast.Expression) is IdentifierExpression selfId && selfId.Identifier == resVar)
            return inlineIntExpr.Clone();
        var intCasts = AstWalk.Collect<CastExpression>(expr, c =>
            c.Type is PrimitiveType { Keyword: "int" } && Unparen(c.Expression) is IdentifierExpression id && id.Identifier == resVar);
        if (intCasts.Count != 1)
        {
            ok = false;
            return expr;
        }
        ReplaceUnwrappingParens(intCasts[0], inlineIntExpr.Clone(), expr);
        return expr;
    }

    private static void ReplaceUnwrappingParens(AstNode target, Expression replacement, AstNode stopAt)
    {
        AstNode outer = target;
        while (outer.Parent is ParenthesizedExpression paren && !ReferenceEquals(paren, stopAt))
            outer = paren;
        outer.ReplaceWith(Unparen(replacement).Detach());
    }

    private static bool IsResNotPosInf(Expression cond, string resVar) =>
        Unparen(cond) is BinaryOperatorExpression { Operator: BinaryOperatorType.InEquality } ne
        && ((Unparen(ne.Left) is IdentifierExpression l && l.Identifier == resVar && IsPosInfinityExpr(ne.Right))
            || (Unparen(ne.Right) is IdentifierExpression r && r.Identifier == resVar && IsPosInfinityExpr(ne.Left)));

    private static bool IsResEqPosInf(Expression cond, string resVar) =>
        Unparen(cond) is BinaryOperatorExpression { Operator: BinaryOperatorType.Equality } eq
        && ((Unparen(eq.Left) is IdentifierExpression l && l.Identifier == resVar && IsPosInfinityExpr(eq.Right))
            || (Unparen(eq.Right) is IdentifierExpression r && r.Identifier == resVar && IsPosInfinityExpr(eq.Left)));

    private static bool IsPosInfinityExpr(Expression e) =>
        Unparen(e) is MemberReferenceExpression
        {
            MemberName: "PositiveInfinity",
            Target: TypeReferenceExpression { Type: PrimitiveType { Keyword: "double" } or SimpleType { Identifier: "Double" } }
                or IdentifierExpression { Identifier: "double" or "Double" }
        }
        || (Unparen(e) is InvocationExpression { Arguments.Count: 1, Target: MemberReferenceExpression { MemberName: "Reinterpret" } } inv
            && Unparen(inv.Arguments.Single()) is PrimitiveExpression { Value: 9218868437227405312L });

    private static bool IsMinIntFallback(Expression e)
    {
        e = Unparen(e);
        if (e is MemberReferenceExpression { MemberName: "MinValue" }) return true;
        if (TryGetDoubleLiteral(e, out var d) && d < -2e9) return true;
        return false;
    }

    private static bool TryGetDoubleLiteral(Expression e, out double value)
    {
        switch (Unparen(e))
        {
            case PrimitiveExpression { Value: double d }: value = d; return true;
            case PrimitiveExpression { Value: float f }: value = f; return true;
            case UnaryOperatorExpression { Operator: UnaryOperatorType.Minus } u when TryGetDoubleLiteral(u.Expression, out var inner):
                value = -inner;
                return true;
            default:
                value = 0;
                return false;
        }
    }

    private static void PruneDeadLocalsAndLabels(BlockStatement methodBody, HashSet<string> deadCandidates)
    {
        var remainingIds = new HashSet<string>(StringComparer.Ordinal);
        AstWalk.Visit<IdentifierExpression>(methodBody, id => remainingIds.Add(id.Identifier));
        foreach (var d in AstWalk.Collect<VariableDeclarationStatement>(methodBody))
        {
            if (d.Variables.Count != 1) continue;
            var v = d.Variables.Single();
            if (deadCandidates.Contains(v.Name)
                && (v.Initializer is null || v.Initializer is DefaultValueExpression)
                && !remainingIds.Contains(v.Name))
                d.Remove();
        }
        foreach (var lbl in AstWalk.Collect<LabelStatement>(methodBody))
        {
            if (!HasGotoTarget(methodBody, lbl.Label))
                lbl.Remove();
        }
    }

    private static void RecordRemovedDecls(AstNode? root, Dictionary<string, AstType> map)
    {
        if (root is null) return;
        if (root is VariableDeclarationStatement selfVd)
            RecordDeclVars(selfVd, map);
        AstWalk.Visit<VariableDeclarationStatement>(root, vd => RecordDeclVars(vd, map));
    }

    private static void RecordDeclVars(VariableDeclarationStatement vd, Dictionary<string, AstType> map)
    {
        if (vd.Type is null) return;
        foreach (var v in vd.Variables)
            map.TryAdd(v.Name, vd.Type.Clone());
    }

    private static bool HasRefOutside(BlockStatement methodBody, BlockStatement innerBlock, string name)
    {
        var found = false;
        AstWalk.Visit<IdentifierExpression>(methodBody, id =>
        {
            if (!found && id.Identifier == name && !IsDescendantOf(id, innerBlock))
                found = true;
        });
        return found;
    }

    private static bool IsDescendantOf(AstNode node, AstNode ancestor)
    {
        for (AstNode? a = node; a is not null; a = a.Parent)
            if (ReferenceEquals(a, ancestor)) return true;
        return false;
    }

    private static void EnsureReferencedDeclsPresent(BlockStatement methodBody, Dictionary<string, AstType> removedDecls)
    {
        if (removedDecls.Count == 0) return;
        foreach (var (name, type) in removedDecls)
        {
            var hasUncoveredUse = false;
            AstWalk.Visit<IdentifierExpression>(methodBody, id =>
            {
                if (!hasUncoveredUse && id.Identifier == name && !IsIdentifierDeclaredInScope(id, methodBody, name))
                    hasUncoveredUse = true;
            });
            if (!hasUncoveredUse) continue;

            // Remove/demote any nested declaration of `name` before hoisting to methodBody so we never introduce CS0136 shadowing.
            foreach (var vd in AstWalk.Collect<VariableDeclarationStatement>(methodBody))
            {
                if (ReferenceEquals(vd.Parent, methodBody) || vd.Variables.Count != 1) continue;
                var v = vd.Variables.Single();
                if (v.Name != name) continue;
                if (v.Initializer is null || v.Initializer is DefaultValueExpression)
                    vd.Remove();
                else
                    vd.ReplaceWith(new ExpressionStatement(new AssignmentExpression(new IdentifierExpression(name), v.Initializer.Detach())));
            }

            var hasTopDecl = methodBody.Statements.OfType<VariableDeclarationStatement>()
                .Any(vd => vd.Variables.Any(v => v.Name == name));
            if (!hasTopDecl)
            {
                var hoisted = new VariableDeclarationStatement(type.Clone(), name, new DefaultValueExpression(type.Clone()));
                if (methodBody.Statements.FirstOrDefault() is { } first)
                    methodBody.Statements.InsertBefore(first, hoisted);
                else
                    methodBody.Statements.Add(hoisted);
            }
        }
    }

    private static bool IsIdentifierDeclaredInScope(IdentifierExpression id, BlockStatement methodBody, string name)
    {
        AstNode? cur = id;
        while (cur is not null)
        {
            AstNode? stmt = cur;
            while (stmt is not null && stmt.Parent is not BlockStatement)
                stmt = stmt.Parent;
            if (stmt?.Parent is not BlockStatement block) break;

            foreach (var s in block.Statements)
            {
                if (s is VariableDeclarationStatement vd && vd.Variables.Any(v => v.Name == name))
                    return true;
                if (ReferenceEquals(s, stmt)) break;
            }
            if (ReferenceEquals(block, methodBody)) break;
            cur = block.Parent;
        }
        return false;
    }
}
