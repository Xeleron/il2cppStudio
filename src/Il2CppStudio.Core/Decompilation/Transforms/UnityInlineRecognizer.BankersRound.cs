using System.Diagnostics.CodeAnalysis;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.CSharp.Syntax.PatternMatching;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;

namespace Il2CppStudio.Core.Decompilation.Transforms;

public static partial class UnityInlineRecognizer
{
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

    [return: NotNullIfNotNull(nameof(e))]
    private static Expression? Unparen(Expression? e)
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

    private static bool IsTrivialZeroInit(Expression? init) =>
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

}
