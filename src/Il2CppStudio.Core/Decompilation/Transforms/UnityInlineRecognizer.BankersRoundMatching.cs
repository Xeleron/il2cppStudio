using System.Diagnostics.CodeAnalysis;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.CSharp.Syntax.PatternMatching;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;

namespace Il2CppStudio.Core.Decompilation.Transforms;

public static partial class UnityInlineRecognizer
{
    private static bool IsDiffSub(Expression rhs, string srcVar, string truncVar)
    {
        if (Unparen(rhs) is not BinaryOperatorExpression { Operator: BinaryOperatorType.Subtract } sub) return false;
        var left = StripDoubleCast(Unparen(sub.Left));
        return left is IdentifierExpression lid && lid.Identifier == srcVar
            && Unparen(sub.Right) is IdentifierExpression rid && rid.Identifier == truncVar;
    }

    [return: NotNullIfNotNull(nameof(e))]
    private static Expression? StripDoubleCast(Expression? e) =>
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

    private static bool IsPosInfinityExpr(Expression? e) =>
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
