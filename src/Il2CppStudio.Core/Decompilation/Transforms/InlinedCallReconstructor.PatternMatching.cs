using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;

namespace Il2CppStudio.Core.Decompilation.Transforms;

public static partial class InlinedCallReconstructor
{
    // ------------------------------------------------------------------ AST pattern matching

    private sealed class MatchBindings
    {
        public readonly Dictionary<int, Expression> Args = new();
        public readonly Dictionary<string, string> LocalRenames = new(StringComparer.Ordinal);

        public MatchBindings Clone()
        {
            var c = new MatchBindings();
            foreach (var kv in Args) c.Args[kv.Key] = kv.Value;
            foreach (var kv in LocalRenames) c.LocalRenames[kv.Key] = kv.Value;
            return c;
        }
    }

    private sealed record MatchContext(
        CalleeTemplate Template,
        CallerContext Caller,
        Dictionary<string, Expression> Aliases,
        MatchBindings Bindings,
        List<Statement> CallerStmts,
        int StartIdx,
        int CurIdx,
        HashSet<string>? HoistedMatchedLocals = null);

    private static bool MatchStatement(
        Statement tStmt,
        Statement cStmt,
        MatchContext ctx,
        ref Expression? receiver,
        ref bool recvThis)
    {
        switch (tStmt, cStmt)
        {
            case (ExpressionStatement tes, ExpressionStatement ces):
                return MatchExpr(tes.Expression, ces.Expression, ctx.Template, ctx.Caller, ctx.Aliases, ctx.Bindings, ref receiver, ref recvThis);

            case (IfElseStatement tif, IfElseStatement cif):
                return MatchIf(tif, cif, ctx, ref receiver, ref recvThis);

            case (ForStatement tfor, ForStatement cfor):
                return MatchFor(tfor, cfor, ctx, ref receiver, ref recvThis);

            case (DoWhileStatement td, DoWhileStatement cd):
                return MatchStatementBranch(td.EmbeddedStatement, cd.EmbeddedStatement, ctx, ref receiver, ref recvThis)
                    && MatchExpr(td.Condition, cd.Condition, ctx.Template, ctx.Caller, ctx.Aliases, ctx.Bindings, ref receiver, ref recvThis);

            case (WhileStatement tw, WhileStatement cw):
                return MatchExpr(tw.Condition, cw.Condition, ctx.Template, ctx.Caller, ctx.Aliases, ctx.Bindings, ref receiver, ref recvThis)
                    && MatchStatementBranch(tw.EmbeddedStatement, cw.EmbeddedStatement, ctx, ref receiver, ref recvThis);

            case (VariableDeclarationStatement tvd, VariableDeclarationStatement cvd)
                when tvd.Variables.Count == 1 && cvd.Variables.Count == 1:
                var tv = tvd.Variables.Single();
                var cv = cvd.Variables.Single();
                ctx.Bindings.LocalRenames[tv.Name] = cv.Name;
                if (tv.Initializer is null != cv.Initializer is null) return false;
                return tv.Initializer is null || MatchExpr(tv.Initializer, cv.Initializer, ctx.Template, ctx.Caller, ctx.Aliases, ctx.Bindings, ref receiver, ref recvThis);

            case (VariableDeclarationStatement tvd, ExpressionStatement
            {
                Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: IdentifierExpression cvId, Right: var cInit }
            })
                when tvd.Variables.Count == 1 && ctx.Caller.CallerLocalAndParamNames.Contains(cvId.Identifier):
                var tv2 = tvd.Variables.Single();
                if (tv2.Initializer is null) return false;
                ctx.Bindings.LocalRenames[tv2.Name] = cvId.Identifier;
                ctx.HoistedMatchedLocals?.Add(cvId.Identifier);
                return MatchExpr(tv2.Initializer, cInit, ctx.Template, ctx.Caller, ctx.Aliases, ctx.Bindings, ref receiver, ref recvThis);

            case (BlockStatement tb, BlockStatement cb):
                return MatchBlock(tb, cb, ctx, ref receiver, ref recvThis);

            case (ReturnStatement tr, ReturnStatement cr):
                if (tr.Expression is null != cr.Expression is null) return false;
                return tr.Expression is null || MatchExpr(tr.Expression, cr.Expression, ctx.Template, ctx.Caller, ctx.Aliases, ctx.Bindings, ref receiver, ref recvThis);

            default:
                return false;
        }
    }

    private static bool MatchIf(IfElseStatement tif, IfElseStatement cif, MatchContext ctx, ref Expression? receiver, ref bool recvThis)
    {
        // Direct match (including both empty/null else).
        var saveBindings = ctx.Bindings.Clone();
        var saveRecv = receiver;
        var saveRecvThis = recvThis;
        if (MatchExpr(tif.Condition, cif.Condition, ctx.Template, ctx.Caller, ctx.Aliases, ctx.Bindings, ref receiver, ref recvThis)
            && MatchStatementBranch(tif.TrueStatement, cif.TrueStatement, ctx, ref receiver, ref recvThis)
            && MatchStatementBranch(tif.FalseStatement, cif.FalseStatement, ctx, ref receiver, ref recvThis))
        {
            return true;
        }

        // Flatten nested `if (A) { if (B) { body } }` inside `cif` to match `if (A && B) { body }` in `tif`.
        ctx.Bindings.Args.Clear();
        foreach (var kv in saveBindings.Args) ctx.Bindings.Args[kv.Key] = kv.Value;
        ctx.Bindings.LocalRenames.Clear();
        foreach (var kv in saveBindings.LocalRenames) ctx.Bindings.LocalRenames[kv.Key] = kv.Value;
        receiver = saveRecv;
        recvThis = saveRecvThis;

        if (tif.FalseStatement is null && cif.FalseStatement is null
            && Unparen(tif.Condition) is BinaryOperatorExpression { Operator: BinaryOperatorType.ConditionalAnd } tAnd
            && UnwrapSingleStmt(cif.TrueStatement) is IfElseStatement { FalseStatement: null } nestedCif)
        {
            var tConjuncts = new List<Expression>();
            FlattenLogicChain(tAnd, BinaryOperatorType.ConditionalAnd, tConjuncts);
            var cConjuncts = new List<Expression>();
            var deepestBody = ExtractNestedIfChain(cif, cConjuncts);
            if (tConjuncts.Count == cConjuncts.Count)
            {
                for (var k = 0; k < tConjuncts.Count; k++)
                {
                    if (!MatchExpr(tConjuncts[k], cConjuncts[k], ctx.Template, ctx.Caller, ctx.Aliases, ctx.Bindings, ref receiver, ref recvThis))
                        return false;
                }
                return MatchStatementBranch(tif.TrueStatement, deepestBody, ctx, ref receiver, ref recvThis);
            }
        }

        return false;
    }

    private static Statement ExtractNestedIfChain(IfElseStatement root, List<Expression> conjuncts)
    {
        IfElseStatement cur = root;
        while (true)
        {
            FlattenLogicChain(cur.Condition, BinaryOperatorType.ConditionalAnd, conjuncts);
            if (cur.FalseStatement is null && UnwrapSingleStmt(cur.TrueStatement) is IfElseStatement inner && inner.FalseStatement is null)
            {
                cur = inner;
                continue;
            }
            return cur.TrueStatement;
        }
    }

    private static bool MatchFor(ForStatement tfor, ForStatement cfor, MatchContext ctx, ref Expression? receiver, ref bool recvThis)
    {
        if (tfor.Initializers.Count != 1 || cfor.Initializers.Count != 1) return false;
        if (tfor.Iterators.Count != cfor.Iterators.Count) return false;
        if (!MatchStatement(tfor.Initializers.First(), cfor.Initializers.First(), ctx, ref receiver, ref recvThis))
            return false;
        if (!MatchExpr(tfor.Condition, cfor.Condition, ctx.Template, ctx.Caller, ctx.Aliases, ctx.Bindings, ref receiver, ref recvThis))
            return false;
        for (var i = 0; i < tfor.Iterators.Count; i++)
        {
            if (!MatchStatement(tfor.Iterators.ElementAt(i), cfor.Iterators.ElementAt(i), ctx, ref receiver, ref recvThis))
                return false;
        }
        return MatchStatementBranch(tfor.EmbeddedStatement, cfor.EmbeddedStatement, ctx, ref receiver, ref recvThis);
    }

    private static bool MatchStatementBranch(Statement tBranch, Statement cBranch, MatchContext ctx, ref Expression? receiver, ref bool recvThis)
    {
        if (tBranch is null && cBranch is null) return true;
        if (tBranch is null || cBranch is null) return false;
        var tb = tBranch is BlockStatement blkT ? blkT : new BlockStatement { Statements = { (Statement)tBranch.Clone() } };
        var cb = cBranch is BlockStatement blkC ? blkC : new BlockStatement { Statements = { (Statement)cBranch.Clone() } };
        return MatchBlock(tb, cb, ctx, ref receiver, ref recvThis);
    }

    private static bool MatchBlock(BlockStatement tb, BlockStatement cb, MatchContext ctx, ref Expression? receiver, ref bool recvThis)
    {
        var tList = tb.Statements.ToList();
        var cList = cb.Statements.ToList();
        var localAliases = new Dictionary<string, Expression>(ctx.Aliases, StringComparer.Ordinal);
        foreach (var kv in BuildBlockAliasMap(cb, ctx.Caller))
            localAliases.TryAdd(kv.Key, kv.Value);

        var cIdx = 0;
        var tIdx = 0;
        var subCtx = ctx with { Aliases = localAliases, CallerStmts = cList };
        while (tIdx < tList.Count)
        {
            if (cIdx >= cList.Count) return false;
            if (TryConsumeInRunAlias(cList, cb, cIdx, localAliases, ctx.Caller, out var aName, out var aRhs))
            {
                var pB = ctx.Bindings.Clone();
                var pR = receiver;
                var pRT = recvThis;
                if (!MatchStatement(tList[tIdx], cList[cIdx], subCtx with { Bindings = pB }, ref pR, ref pRT))
                {
                    localAliases[aName] = aRhs;
                    cIdx++;
                    continue;
                }
            }
            if (tIdx + 1 < tList.Count && cIdx + 1 < cList.Count
                && AreSwappableFieldAssigns(tList[tIdx], tList[tIdx + 1])
                && AreSwappableFieldAssigns(cList[cIdx], cList[cIdx + 1]))
            {
                var sB = ctx.Bindings.Clone();
                var sR = receiver;
                var sRT = recvThis;
                if (MatchStatement(tList[tIdx], cList[cIdx + 1], subCtx with { Bindings = sB }, ref sR, ref sRT)
                    && MatchStatement(tList[tIdx + 1], cList[cIdx], subCtx with { Bindings = sB }, ref sR, ref sRT))
                {
                    ctx.Bindings.Args.Clear();
                    foreach (var kv in sB.Args) ctx.Bindings.Args[kv.Key] = kv.Value;
                    ctx.Bindings.LocalRenames.Clear();
                    foreach (var kv in sB.LocalRenames) ctx.Bindings.LocalRenames[kv.Key] = kv.Value;
                    receiver = sR;
                    recvThis = sRT;
                    tIdx += 2;
                    cIdx += 2;
                    continue;
                }
            }
            if (!MatchStatement(tList[tIdx], cList[cIdx], subCtx, ref receiver, ref recvThis))
                return false;
            tIdx++;
            cIdx++;
        }
        return cIdx == cList.Count;
    }

    private static bool MatchExpr(
        Expression tExpr,
        Expression cExpr,
        CalleeTemplate tmpl,
        CallerContext caller,
        Dictionary<string, Expression> aliases,
        MatchBindings bindings,
        ref Expression? receiver,
        ref bool recvThis)
    {
        tExpr = Unparen(tExpr);
        cExpr = Unparen(cExpr);
        if (tExpr is null || cExpr is null) return false;

        // Parameter slot binding (`tExpr` is parameter name, possibly inside `(int)param`).
        var tParamCheck = tExpr is CastExpression { Type: PrimitiveType { Keyword: "int" or "long" } } tIntCast
            && Unparen(tIntCast.Expression) is IdentifierExpression
            ? Unparen(tIntCast.Expression)
            : tExpr;

        if (tParamCheck is IdentifierExpression tId)
        {
            var paramIdx = FindParamIndex(tmpl, tId.Identifier);
            if (paramIdx >= 0)
            {
                var parameter = tmpl.Parameters[paramIdx];
                var resolved = ResolveThroughAliases(cExpr, aliases);
                // A cast to the bare parameter's type belongs at the call site. A restored property
                // may have lost its type annotation, so it cannot tell the binder the cast is needed.
                if (ReferenceEquals(tParamCheck, tExpr) && parameter.TypeFullName is "System.Int32" or "int"
                    && Unparen(resolved) is CastExpression { Type: PrimitiveType { Keyword: "int" } })
                    return TryBindArg(tmpl, parameter, resolved, bindings, aliases);
                return TryBindArg(tmpl, parameter, UnwrapLosslessIntCast(resolved), bindings, aliases);
            }
            if (bindings.LocalRenames.TryGetValue(tId.Identifier, out var renamed))
            {
                return cExpr is IdentifierExpression cId && cId.Identifier == renamed;
            }
        }

        // Unwrap lossless `(int)longVar` or redundant `(int)intField` on caller side if template expects un-cast expression.
        if (cExpr is CastExpression { Type: PrimitiveType { Keyword: "int" } } cCast
            && tExpr is not CastExpression)
        {
            var castInner = Unparen(cCast.Expression);
            if (castInner is IdentifierExpression cLongId && aliases.TryGetValue(cLongId.Identifier, out var longVal))
                cExpr = longVal;
            else
                cExpr = castInner;
        }
        else if (cExpr is IdentifierExpression cVarId && aliases.TryGetValue(cVarId.Identifier, out var varAlias))
        {
            // Keep `cVarId` if `tExpr` is a local rename; otherwise compare against aliased expression!
            if (tExpr is not IdentifierExpression tCheck || !bindings.LocalRenames.ContainsKey(tCheck.Identifier))
                cExpr = UnwrapLosslessIntCast(varAlias);
        }

        // Receiver member access: `this.member` in template vs `recv.member` or bare `member` (if same type) in caller.
        if (tExpr is MemberReferenceExpression { Target: ThisReferenceExpression } tThisMember)
        {
            return MatchReceiverMember(tThisMember.MemberName, cExpr, tmpl, caller, aliases, ref receiver, ref recvThis);
        }

        // Static declaring-type member access: `DeclType.member`.
        if (tExpr is MemberReferenceExpression { Target: TypeReferenceExpression } tStaticMember
            && cExpr is MemberReferenceExpression cStaticMember
            && tStaticMember.MemberName == cStaticMember.MemberName)
        {
            // The same field name can occur on different classes. The template's
            // short owner name alone says nothing about the caller's field.
            if (tStaticMember.GetSymbol() is IField original && cStaticMember.GetSymbol() is IField actual)
                return original.MemberDefinition.Equals(actual.MemberDefinition) && original.DeclaringType.Equals(actual.DeclaringType);
            var expected = tStaticMember.Target.ToString();
            var candidate = cStaticMember.Target.Annotation<TypeResolveResult>()?.Type.FullName
                ?? (cStaticMember.GetSymbol() as IField)?.DeclaringType.FullName
                ?? cStaticMember.Target.ToString();
            return expected == candidate || expected == tmpl.DeclaringTypeName && candidate == tmpl.DeclaringTypeFullName;
        }

        // Subtract(x, C) in caller <-> Add(ArgExpr, x) in template (e.g. `baldiAnger - 1f` <-> `value + baldiAnger`).
        if (tExpr is BinaryOperatorExpression { Operator: BinaryOperatorType.Add } tAddForSub
            && cExpr is BinaryOperatorExpression { Operator: BinaryOperatorType.Subtract } cSub
            && IsNegatableConstant(cSub.Right, out var negatedConst))
        {
            var syntheticAdd = new BinaryOperatorExpression((Expression)cSub.Left.Clone(), BinaryOperatorType.Add, negatedConst);
            if (MatchBinary(tAddForSub, syntheticAdd, tmpl, caller, aliases, bindings, ref receiver, ref recvThis))
                return true;
        }

        switch (tExpr, cExpr)
        {
            case (PrimitiveExpression tp, PrimitiveExpression cp):
                return PrimitivesEqual(tp.Value, cp.Value);

            case (NullReferenceExpression, NullReferenceExpression):
                return true;

            case (ThisReferenceExpression, ThisReferenceExpression):
                return BindReceiver(new ThisReferenceExpression(), isThis: true, tmpl, caller, ref receiver, ref recvThis);

            case (TypeReferenceExpression tr, TypeReferenceExpression cr):
                return TypesMatch(tr.Type.ToString(), cr.Type.ToString(), tmpl.DeclaringTypeName);

            case (IdentifierExpression ti, IdentifierExpression ci):
                if (ti.Identifier == ci.Identifier) return true;
                return false;

            case (MemberReferenceExpression tm, MemberReferenceExpression cm):
                if (tm.MemberName != cm.MemberName) return false;
                if (tm.Target is ThisReferenceExpression)
                    return MatchReceiverMember(tm.MemberName, cm, tmpl, caller, aliases, ref receiver, ref recvThis);
                if (!MatchExpr(tm.Target, cm.Target, tmpl, caller, aliases, bindings, ref receiver, ref recvThis))
                    return false;
                return tm.TypeArguments.Count == cm.TypeArguments.Count;

            case (IndexerExpression tidx, IndexerExpression cidx):
                if (tidx.Arguments.Count != cidx.Arguments.Count) return false;
                if (!MatchExpr(tidx.Target, cidx.Target, tmpl, caller, aliases, bindings, ref receiver, ref recvThis))
                    return false;
                for (var i = 0; i < tidx.Arguments.Count; i++)
                    if (!MatchExpr(tidx.Arguments.ElementAt(i), cidx.Arguments.ElementAt(i), tmpl, caller, aliases, bindings, ref receiver, ref recvThis))
                        return false;
                return true;

            case (BinaryOperatorExpression tb, BinaryOperatorExpression cb):
                return MatchBinary(tb, cb, tmpl, caller, aliases, bindings, ref receiver, ref recvThis);

            case (UnaryOperatorExpression tu, UnaryOperatorExpression cu):
                if (tu.Operator == cu.Operator)
                    return MatchExpr(tu.Expression, cu.Expression, tmpl, caller, aliases, bindings, ref receiver, ref recvThis);
                return false;

            case (AssignmentExpression ta, AssignmentExpression ca):
                return ta.Operator == ca.Operator
                    && MatchExpr(ta.Left, ca.Left, tmpl, caller, aliases, bindings, ref receiver, ref recvThis)
                    && MatchExpr(ta.Right, ca.Right, tmpl, caller, aliases, bindings, ref receiver, ref recvThis);

            case (InvocationExpression tinv, InvocationExpression cinv):
                if (tinv.Arguments.Count != cinv.Arguments.Count) return false;
                if (!MatchExpr(tinv.Target, cinv.Target, tmpl, caller, aliases, bindings, ref receiver, ref recvThis))
                    return false;
                for (var i = 0; i < tinv.Arguments.Count; i++)
                    if (!MatchExpr(tinv.Arguments.ElementAt(i), cinv.Arguments.ElementAt(i), tmpl, caller, aliases, bindings, ref receiver, ref recvThis))
                        return false;
                return true;

            case (ObjectCreateExpression toce, ObjectCreateExpression coce):
                if (toce.Type.ToString() != coce.Type.ToString() || toce.Arguments.Count != coce.Arguments.Count)
                    return false;
                for (var i = 0; i < toce.Arguments.Count; i++)
                    if (!MatchExpr(toce.Arguments.ElementAt(i), coce.Arguments.ElementAt(i), tmpl, caller, aliases, bindings, ref receiver, ref recvThis))
                        return false;
                return true;

            case (NamedArgumentExpression tna, NamedArgumentExpression cna):
                return tna.Name == cna.Name && MatchExpr(tna.Expression, cna.Expression, tmpl, caller, aliases, bindings, ref receiver, ref recvThis);

            case (NamedArgumentExpression tnaOnly, _):
                return MatchExpr(tnaOnly.Expression, cExpr, tmpl, caller, aliases, bindings, ref receiver, ref recvThis);

            case (_, NamedArgumentExpression cnaOnly):
                return MatchExpr(tExpr, cnaOnly.Expression, tmpl, caller, aliases, bindings, ref receiver, ref recvThis);

            case (CastExpression tcast, CastExpression ccast):
                return tcast.Type.ToString() == ccast.Type.ToString()
                    && MatchExpr(tcast.Expression, ccast.Expression, tmpl, caller, aliases, bindings, ref receiver, ref recvThis);

            case (OutVarDeclarationExpression tov, OutVarDeclarationExpression cov):
                bindings.LocalRenames[tov.Variable.Name] = cov.Variable.Name;
                return true;

            case (OutVarDeclarationExpression tov, DirectionExpression { FieldDirection: FieldDirection.Out, Expression: IdentifierExpression cid }):
                bindings.LocalRenames[tov.Variable.Name] = cid.Identifier;
                return true;

            case (DeclarationExpression { Designation: SingleVariableDesignation tSvd }, DeclarationExpression { Designation: SingleVariableDesignation cSvd }):
                bindings.LocalRenames[tSvd.Identifier] = cSvd.Identifier;
                return true;

            case (DeclarationExpression { Designation: SingleVariableDesignation tSvd }, IdentifierExpression cid):
                bindings.LocalRenames[tSvd.Identifier] = cid.Identifier;
                return true;

            case (DirectionExpression { FieldDirection: FieldDirection.Out, Expression: IdentifierExpression tOutId },
                  DirectionExpression { FieldDirection: FieldDirection.Out, Expression: IdentifierExpression cOutId })
                when FindParamIndex(tmpl, tOutId.Identifier) < 0:
                if (bindings.LocalRenames.TryGetValue(tOutId.Identifier, out var existingOut))
                    return existingOut == cOutId.Identifier;
                bindings.LocalRenames[tOutId.Identifier] = cOutId.Identifier;
                return true;

            case (DirectionExpression td, DirectionExpression cd):
                return td.FieldDirection == cd.FieldDirection
                    && MatchExpr(td.Expression, cd.Expression, tmpl, caller, aliases, bindings, ref receiver, ref recvThis);

            case (ConditionalExpression tcond, ConditionalExpression ccond):
                return MatchExpr(tcond.Condition, ccond.Condition, tmpl, caller, aliases, bindings, ref receiver, ref recvThis)
                    && MatchExpr(tcond.TrueExpression, ccond.TrueExpression, tmpl, caller, aliases, bindings, ref receiver, ref recvThis)
                    && MatchExpr(tcond.FalseExpression, ccond.FalseExpression, tmpl, caller, aliases, bindings, ref receiver, ref recvThis);

            case (DefaultValueExpression tdv, DefaultValueExpression cdv):
                var tType = tdv.Type?.ToString() ?? "";
                var cType = cdv.Type?.ToString() ?? "";
                return TypesMatch(tType, cType, cType);

            default:
                return false;
        }
    }

    private static bool MatchBinary(
        BinaryOperatorExpression tb,
        BinaryOperatorExpression cb,
        CalleeTemplate tmpl,
        CallerContext caller,
        Dictionary<string, Expression> aliases,
        MatchBindings bindings,
        ref Expression? receiver,
        ref bool recvThis)
    {
        if (tb.Operator == cb.Operator)
        {
            var saved = bindings.Clone();
            var savedR = receiver;
            var savedRT = recvThis;
            if (MatchExpr(tb.Left, cb.Left, tmpl, caller, aliases, bindings, ref receiver, ref recvThis)
                && MatchExpr(tb.Right, cb.Right, tmpl, caller, aliases, bindings, ref receiver, ref recvThis))
                return true;

            if (IsCommutativeOrSymmetric(tb.Operator))
            {
                RestoreBindings(bindings, saved, out receiver, savedR, out recvThis, savedRT);
                if (MatchExpr(tb.Left, cb.Right, tmpl, caller, aliases, bindings, ref receiver, ref recvThis)
                    && MatchExpr(tb.Right, cb.Left, tmpl, caller, aliases, bindings, ref receiver, ref recvThis))
                    return true;
            }
            return false;
        }

        // Flipped relational operators: `a >= b` <-> `b <= a`, `a > b` <-> `b < a`.
        if (FlipRelational(tb.Operator) == cb.Operator)
        {
            return MatchExpr(tb.Left, cb.Right, tmpl, caller, aliases, bindings, ref receiver, ref recvThis)
                && MatchExpr(tb.Right, cb.Left, tmpl, caller, aliases, bindings, ref receiver, ref recvThis);
        }

        return false;
    }

    private static bool MatchReceiverMember(
        string memberName,
        Expression cExpr,
        CalleeTemplate tmpl,
        CallerContext caller,
        Dictionary<string, Expression> aliases,
        ref Expression? receiver,
        ref bool recvThis)
    {
        if (cExpr is MemberReferenceExpression cm && cm.MemberName == memberName)
        {
            var resolvedTarget = ResolveThroughAliases(cm.Target, aliases);
            var isThis = resolvedTarget is ThisReferenceExpression;
            return BindReceiver(resolvedTarget, isThis, tmpl, caller, ref receiver, ref recvThis);
        }
        // Inside the same declaring class (or derived class), bare `memberName` refers to `this.memberName`.
        if (cExpr is IdentifierExpression cid && cid.Identifier == memberName
            && !caller.CallerLocalAndParamNames.Contains(memberName)
            && IsCallerSameOrDerivedOf(tmpl, caller))
        {
            return BindReceiver(new ThisReferenceExpression(), isThis: true, tmpl, caller, ref receiver, ref recvThis);
        }
        return false;
    }

    private static bool BindReceiver(
        Expression candidate,
        bool isThis,
        CalleeTemplate tmpl,
        CallerContext caller,
        ref Expression? receiver,
        ref bool recvThis)
    {
        if (isThis && !IsCallerSameOrDerivedOf(tmpl, caller))
            return false;
        if (!isThis && !ReceiverHasCompatibleType(candidate, tmpl, caller))
            return false;

        if (receiver is null)
        {
            receiver = candidate;
            recvThis = isThis;
            return true;
        }
        if (recvThis && isThis) return true;
        if (recvThis != isThis) return false;
        return ExpressionsStructurallyEqual(receiver, candidate);
    }

    private static bool ReceiverHasCompatibleType(Expression candidate, CalleeTemplate tmpl, CallerContext caller)
    {
        var candType = candidate.Annotation<ResolveResult>()?.Type;
        if (candType is null && candidate is IdentifierExpression id && caller.OwnerTypeDef is not null)
        {
            var field = caller.OwnerTypeDef.GetFields(f => f.Name == id.Identifier).FirstOrDefault();
            candType = field?.Type;
        }
        if (candType is null && candidate is MemberReferenceExpression mr)
        {
            candType = mr.Annotation<MemberResolveResult>()?.Member.ReturnType;
        }
        if (candType is null)
        {
            // Conservative syntax fallback when caller has type `SimpleType` matching `DeclaringTypeName`.
            if (candidate is InvocationExpression { Target: MemberReferenceExpression { MemberName: "GetComponent" } m }
                && m.TypeArguments.FirstOrDefault() is { } ta)
                return TypesMatch(ta.ToString(), tmpl.DeclaringTypeFullName, tmpl.DeclaringTypeName);
            if (candidate is MemberReferenceExpression { Target: TypeReferenceExpression { Type: SimpleType { Identifier: "Singleton" } st }, MemberName: "Instance" }
                && st.TypeArguments.FirstOrDefault() is { } sArg)
                return TypesMatch(sArg.ToString(), tmpl.DeclaringTypeFullName, tmpl.DeclaringTypeName);
            return false;
        }
        if (string.Equals(candType.FullName, tmpl.DeclaringTypeFullName, StringComparison.Ordinal))
            return true;
        if (candType.GetDefinition() is { } def)
            return def.GetAllBaseTypeDefinitions().Any(bt => string.Equals(bt.FullName, tmpl.DeclaringTypeFullName, StringComparison.Ordinal));
        return false;
    }

    private static bool TryBindArg(
        CalleeTemplate tmpl,
        TemplateParam param,
        Expression argExpr,
        MatchBindings bindings,
        Dictionary<string, Expression> aliases)
    {
        if (!IsArgTypeCompatible(param, argExpr))
            return false;

        if (bindings.Args.TryGetValue(param.Index, out var existing))
        {
            if (ArgsStructurallyEqual(param, existing, argExpr))
                return true;
            return false;
        }

        bindings.Args[param.Index] = argExpr;
        return true;
    }

    private static bool ArgsStructurallyEqual(TemplateParam param, Expression a, Expression b)
    {
        if (ExpressionsStructurallyEqual(a, b))
            return true;
        if (param.IsEnum && param.EnumNames is not null)
        {
            if (TryGetEnumConstantName(param, a, out var nameA) && TryGetEnumConstantName(param, b, out var nameB))
                return string.Equals(nameA, nameB, StringComparison.Ordinal);
        }
        return false;
    }

    private static bool TryGetEnumConstantName(TemplateParam param, Expression expr, out string memberName)
    {
        expr = Unparen(expr);
        if (expr is MemberReferenceExpression mr && TypesMatch(mr.Target.ToString(), param.TypeFullName, param.ShortTypeName))
        {
            memberName = mr.MemberName;
            return true;
        }
        if (TryGetIntConstant(expr, out var val) && param.EnumNames!.TryGetValue(val, out var resolved))
        {
            memberName = resolved;
            return true;
        }
        memberName = "";
        return false;
    }

    private static bool IsArgTypeCompatible(TemplateParam param, Expression argExpr)
    {
        if (param.IsEnum)
        {
            if (TryGetIntConstant(argExpr, out _) || TryGetEnumConstantName(param, argExpr, out _)) return true;
            if (Unparen(argExpr) is CastExpression ce && TypesMatch(ce.Type.ToString(), param.TypeFullName, param.ShortTypeName))
                return true;
            var resolved = argExpr.Annotation<ResolveResult>()?.Type;
            return resolved is not null && string.Equals(resolved.FullName, param.TypeFullName, StringComparison.Ordinal);
        }

        var t = argExpr.Annotation<ResolveResult>()?.Type;
        if (t is null || t.Kind == TypeKind.Unknown)
        {
            if (argExpr is PrimitiveExpression pe)
            {
                return param.TypeFullName switch
                {
                    "System.Single" => pe.Value is float or int or double,
                    "System.Double" => pe.Value is double or float or int or long,
                    "System.Int32" => pe.Value is int,
                    "System.String" => pe.Value is string,
                    "System.Boolean" => pe.Value is bool,
                    _ => true,
                };
            }
            if (argExpr is UnaryOperatorExpression { Operator: UnaryOperatorType.Minus or UnaryOperatorType.Plus, Expression: PrimitiveExpression })
                return param.TypeFullName is "System.Single" or "System.Double" or "System.Int32" or "System.Int64";
            if (ExpressionTypeFullName(argExpr) is { } inferred)
            {
                if (string.Equals(inferred, param.TypeFullName, StringComparison.Ordinal)) return true;
                if (param.TypeFullName is "System.Single" or "System.Double"
                    && inferred is "System.Int32" or "System.Single" or "System.Double" or "System.Int64") return true;
                if (param.TypeFullName == "System.Object") return true;
                // A Unity vector/struct value cannot bind to a numeric template parameter; keep
                // rejecting that mistyped shape while other symbol-only expressions stay permissive.
                if (inferred.StartsWith("UnityEngine.", StringComparison.Ordinal)
                    && param.TypeFullName is "System.Single" or "System.Double" or "System.Int32" or "System.Int64"
                        or "System.Byte" or "System.SByte" or "System.Int16" or "System.UInt16"
                        or "System.UInt32" or "System.UInt64"
                        or "float" or "double" or "int" or "long" or "byte" or "sbyte" or "short" or "ushort" or "uint" or "ulong")
                    return false;
            }
            // A narrowing conversion cannot be inferred just from the shape of an expression that lost its type.
            return param.TypeFullName is not ("System.Byte" or "System.SByte" or "System.Int16" or "System.UInt16");
        }

        if (param.GenericTypeName is { } genericType && !t.IsKnownType(KnownTypeCode.Object))
            return t.Kind == TypeKind.Null || t.GetAllBaseTypes().Any(type => type.ReflectionName == genericType);

        if (string.Equals(t.FullName, param.TypeFullName, StringComparison.Ordinal))
            return true;
        if (param.TypeFullName is "System.Single" or "System.Double"
            && t.FullName is "System.Int32" or "System.Single" or "System.Double" or "System.Int64")
            return true;
        if (param.TypeFullName == "System.Object")
            return true;
        if (t.GetDefinition() is { } def && def.GetAllBaseTypeDefinitions().Any(bt => string.Equals(bt.FullName, param.TypeFullName, StringComparison.Ordinal)))
            return true;
        return false;
    }

}
