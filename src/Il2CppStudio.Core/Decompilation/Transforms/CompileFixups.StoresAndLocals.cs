using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Decompilation.Transforms.Casts;
using Il2CppStudio.Core.Decompilation.Transforms.ErasedArguments;
using Il2CppStudio.Core.Decompilation.Transforms.ExplicitInterfaces;
using Il2CppStudio.Core.Decompilation.Transforms.Iterators;
using Il2CppStudio.Core.Decompilation.Transforms.Reinterprets;
using Il2CppStudio.Core.Workspace;
using CallInstruction = ICSharpCode.Decompiler.IL.CallInstruction;
using static Il2CppStudio.Core.Decompilation.Transforms.ErasedArguments.ErasedArgumentWitnesses;

namespace Il2CppStudio.Core.Decompilation.Transforms;

public static partial class CompileFixups
{
    private static void UnwrapReinterpretBool(SyntaxTree tree)
    {
        foreach (var inv in AstWalk.Collect<InvocationExpression>(tree))
        {
            if (inv.Parent is null || !IsReinterpretCall(inv) || inv.Arguments.Count != 1) continue;
            var targetType = (inv.Target as MemberReferenceExpression)?.TypeArguments.FirstOrDefault();
            if (targetType is not PrimitiveType { Keyword: "int" or "uint" or "long" }) continue;
            if (UnwrapParens(inv.Arguments.Single()) is InvocationExpression innerInv
                && IsReinterpretCall(innerInv) && innerInv.Arguments.Count == 1
                && IsBoolZeroOneConditional(UnwrapParens(innerInv.Arguments.Single()), out _))
            {
                inv.ReplaceWith(innerInv.Arguments.Single().Detach());
            }
        }

        foreach (var cmp in AstWalk.Collect<BinaryOperatorExpression>(tree, static b =>
            b.Operator is BinaryOperatorType.Equality or BinaryOperatorType.InEquality))
        {
            if (cmp.Parent is null) continue;
            if (!TryEvalConstInt(cmp.Right, out var cmpVal) || cmpVal != 0) continue;
            var lhs = UnwrapParens(cmp.Left);
            Expression? innerCond = null;
            if (lhs is BinaryOperatorExpression { Operator: BinaryOperatorType.BitwiseAnd } bitAnd
                && TryEvalConstInt(bitAnd.Right, out var mask) && mask == 1)
            {
                var andLeft = UnwrapParens(bitAnd.Left);
                if (IsBoolZeroOneConditional(andLeft, out var c1)) innerCond = c1;
                else if (andLeft is InvocationExpression rInv && IsReinterpretCall(rInv) && rInv.Arguments.Count == 1
                    && IsBoolZeroOneConditional(UnwrapParens(rInv.Arguments.Single()), out var c2))
                    innerCond = c2;
            }
            if (innerCond is null) continue;
            if (cmp.Operator == BinaryOperatorType.Equality)
            {
                var arg = innerCond.Detach();
                if (arg is BinaryOperatorExpression or ConditionalExpression or AssignmentExpression)
                    arg = new ParenthesizedExpression(arg);
                cmp.ReplaceWith(new UnaryOperatorExpression(UnaryOperatorType.Not, arg));
            }
            else
            {
                cmp.ReplaceWith(innerCond.Detach());
            }
        }

        static bool IsBoolZeroOneConditional(Expression? e, out Expression cond)
        {
            if (e is ConditionalExpression ce && TryEvalConstInt(ce.TrueExpression, out var tv) && tv == 1
                && TryEvalConstInt(ce.FalseExpression, out var fv) && fv == 0)
            {
                cond = ce.Condition;
                return true;
            }
            cond = null!;
            return false;
        }
    }

    private static void StripRedundantZeroFieldStores(SyntaxTree tree)
    {
        foreach (var block in AstWalk.Collect<BlockStatement>(tree))
        {
            var stmts = block.Statements.ToList();
            for (var i = 0; i < stmts.Count; i++)
            {
                // Case A: `T x = default(T);` followed by `x.field = 0;`
                if (stmts[i] is VariableDeclarationStatement { Variables.Count: 1 } vds
                    && vds.Type is not ComposedType { HasRefSpecifier: true }
                    && vds.Variables.Single() is { Initializer: DefaultValueExpression } dv)
                {
                    var k = i + 1;
                    while (k < stmts.Count && IsZeroFieldStoreOn(stmts[k], dv.Name))
                    {
                        stmts[k].Remove();
                        k++;
                    }
                    i = k - 1;
                    continue;
                }

                // Case B: contiguous run of `x.field = 0;` directly before a statement passing `out x` with no other ref to `x`.
                if (TryGetZeroFieldStoreTarget(stmts[i], out var targetName))
                {
                    var end = i + 1;
                    while (end < stmts.Count && IsZeroFieldStoreOn(stmts[end], targetName))
                        end++;
                    if (end < stmts.Count && IsSoleOutParamUseInStatement(stmts[end], targetName))
                    {
                        for (var k = i; k < end; k++)
                            stmts[k].Remove();
                        i = end - 1;
                        continue;
                    }
                }

                // Case C: contiguous run of pure field stores on local `x` immediately before `x = new T(...)` / `default(T)`
                // (with an RHS that does not read `x`). Covers MSVC pre-.ctor struct field clears across unsafe/multi-field chains.
                if (TryGetPureFieldStoreTarget(stmts[i], out var targetNameC))
                {
                    var end = i + 1;
                    while (end < stmts.Count && TryGetPureFieldStoreTarget(stmts[end], out var nextTarget) && nextTarget == targetNameC)
                        end++;
                    if (end < stmts.Count && IsUnconditionalOverwriteOfLocal(stmts[end], targetNameC))
                    {
                        for (var k = i; k < end; k++)
                            stmts[k].Remove();
                        i = end - 1;
                    }
                }
            }
        }

        static bool IsZeroFieldStoreOn(Statement s, string localName) =>
            TryGetZeroFieldStoreTarget(s, out var target) && target == localName;

        static bool TryGetZeroFieldStoreTarget(Statement s, out string localName)
        {
            localName = "";
            if (s is not ExpressionStatement { Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: MemberReferenceExpression mr, Right: var rhs } })
                return false;
            if (!IsZeroLiteralExpr(rhs)) return false;
            Expression cur = mr;
            while (cur is MemberReferenceExpression m)
            {
                if (m.Annotation<MemberResolveResult>()?.Member is IProperty) return false;
                cur = m.Target;
            }
            if (cur is not IdentifierExpression rootId) return false;
            localName = rootId.Identifier;
            return true;
        }

        static bool TryGetPureFieldStoreTarget(Statement s, out string localName)
        {
            localName = "";
            var inner = s switch
            {
                ExpressionStatement es => es,
                UnsafeStatement { Body.Statements.Count: 1 } us when us.Body.Statements.FirstOrDefault() is ExpressionStatement innerEs => innerEs,
                _ => null,
            };
            if (inner?.Expression is not AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: MemberReferenceExpression mr, Right: var rhs })
                return false;
            Expression cur = mr;
            while (cur is MemberReferenceExpression m)
            {
                if (m.Annotation<MemberResolveResult>()?.Member is IProperty) return false;
                cur = m.Target;
            }
            if (cur is not IdentifierExpression rootId) return false;
            var target = rootId.Identifier;
            localName = target;
            if (!IsSideEffectFreeForDeadStore(rhs)) return false;
            if (AstWalk.HasAny(rhs, id => id is IdentifierExpression ie && ie.Identifier == target))
                return false;
            return true;
        }

        static bool IsSideEffectFreeForDeadStore(Expression e)
        {
            e = UnwrapParens(e);
            return e switch
            {
                PrimitiveExpression or NullReferenceExpression or DefaultValueExpression or ThisReferenceExpression or IdentifierExpression => true,
                CastExpression c => IsSideEffectFreeForDeadStore(c.Expression),
                UncheckedExpression u => IsSideEffectFreeForDeadStore(u.Expression),
                UnaryOperatorExpression { Operator: UnaryOperatorType.Plus or UnaryOperatorType.Minus or UnaryOperatorType.Not or UnaryOperatorType.BitNot } u
                    => IsSideEffectFreeForDeadStore(u.Expression),
                MemberReferenceExpression mr when mr.Annotation<MemberResolveResult>()?.Member is not IProperty
                    => mr.Target is TypeReferenceExpression || IsSideEffectFreeForDeadStore(mr.Target),
                InvocationExpression { Target: MemberReferenceExpression { MemberName: "NullRef" }, Arguments.Count: 0 } => true,
                _ => false,
            };
        }

        static bool IsUnconditionalOverwriteOfLocal(Statement stmt, string localName) =>
            stmt is ExpressionStatement
            {
                Expression: AssignmentExpression
                {
                    Operator: AssignmentOperatorType.Assign,
                    Left: IdentifierExpression lid,
                    Right: var rhs
                }
            }
            && lid.Identifier == localName
            && UnwrapParens(rhs) is ObjectCreateExpression or DefaultValueExpression
            && !AstWalk.HasAny(rhs, n => n is IdentifierExpression ie && ie.Identifier == localName);

        static bool IsZeroLiteralExpr(Expression e)
        {
            e = UnwrapParens(e);
            return e switch
            {
                PrimitiveExpression { Value: 0 or 0L or 0u or 0UL or 0f or 0d or false or (byte)0 or (sbyte)0 or (short)0 or (ushort)0 } => true,
                NullReferenceExpression => true,
                DefaultValueExpression => true,
                CastExpression c => IsZeroLiteralExpr(c.Expression),
                MemberReferenceExpression { MemberName: "None" or "Empty" } mr when mr.Annotation<MemberResolveResult>()?.Member is IField { IsConst: true } f && f.GetConstantValue() is 0 => true,
                _ => false,
            };
        }

        static bool IsSoleOutParamUseInStatement(Statement stmt, string localName)
        {
            Expression? headExpr = stmt switch
            {
                IfElseStatement ifs => ifs.Condition,
                ExpressionStatement es => es.Expression,
                ReturnStatement rs => rs.Expression,
                VariableDeclarationStatement vd => vd.Variables.FirstOrDefault()?.Initializer,
                _ => null,
            };
            if (headExpr is null) return false;
            var ids = AstWalk.Collect<IdentifierExpression>(headExpr, id => id.Identifier == localName);
            return ids.Count == 1
                && ids[0].Parent is DirectionExpression { FieldDirection: FieldDirection.Out };
        }
    }

    /// <summary>Ref-assigning a result tied to narrower-scoped variables into a wider-scoped ref local does
    /// not compile (CS8374). When every use of the target stays inside the assignment's block, the declaration
    /// sinks to the assignment itself.</summary>
    internal static void SinkRefAssignTargetLocals(SyntaxTree tree)
    {
        foreach (var assign in AstWalk.Collect<AssignmentExpression>(tree))
        {
            if (assign.Operator != AssignmentOperatorType.Assign
                || assign.Left is not IdentifierExpression refId
                || assign.Right is not DirectionExpression { FieldDirection: FieldDirection.Ref })
                continue;
            if (assign.Parent is not ExpressionStatement stmt) continue;
            var assignBlock = stmt.GetParent<BlockStatement>();
            if (assignBlock is null) continue;
            VariableDeclarationStatement? refDecl = null;
            for (AstNode? n = assign; n is not null && refDecl is null; n = n.Parent)
            {
                if (n is BlockStatement b)
                    refDecl = b.Statements.OfType<VariableDeclarationStatement>()
                        .FirstOrDefault(v => v.Variables.Any(vi => vi.Name == refId.Identifier));
            }
            if (refDecl?.Parent is not BlockStatement refBlock) continue;
            var targetVar = refDecl.Variables.Single(v => v.Name == refId.Identifier);
            if (!IsDroppableDummyInit(targetVar.Initializer)) continue;
            var uses = AstWalk.Collect<IdentifierExpression>(refBlock)
                .Where(id => id.Identifier == refId.Identifier && id != refId).ToList();
            var stmtList = assignBlock.Statements.ToList();
            var stmtIndex = stmtList.IndexOf(stmt);
            bool OutsideOrBefore(IdentifierExpression u)
            {
                if (!u.AncestorsAndSelf.Contains(assignBlock)) return true;
                AstNode? top = u;
                while (top is not null && top.Parent != assignBlock) top = top.Parent;
                return top is not Statement topStmt || stmtList.IndexOf(topStmt) < stmtIndex;
            }
            if (uses.Any(OutsideOrBefore)) continue;
            if (refDecl is null) continue;
            refDecl.Remove();
            var declType = refDecl.Type.Clone();
            if (assign.Right is DirectionExpression { FieldDirection: FieldDirection.Ref }
                && declType is not ComposedType { HasRefSpecifier: true })
                declType = new ComposedType { BaseType = declType, HasRefSpecifier = true };
            stmt.ReplaceWith(new VariableDeclarationStatement(
                declType, refId.Identifier, assign.Right.Clone()));
        }

        static bool IsDroppableDummyInit(Expression? init) => init switch
        {
            null => false,
            DefaultValueExpression => true,
            DirectionExpression { Expression: { } e } => UnwrapParens(e) is IndexerExpression { Target: { } t }
                && UnwrapParens(t) is ObjectCreateExpression or ArrayCreateExpression,
            _ => false,
        };
    }

    private static void HoistRefAssignTargetLocals(SyntaxTree tree)
    {
        foreach (var assign in AstWalk.Collect<AssignmentExpression>(tree))
        {
            if (assign.Operator != AssignmentOperatorType.Assign
                || assign.Left is not IdentifierExpression refId
                || assign.Right is not DirectionExpression { FieldDirection: FieldDirection.Ref, Expression: var refTarget })
                continue;

            var cur = UnwrapParens(refTarget);
            while (cur is MemberReferenceExpression mr)
                cur = UnwrapParens(mr.Target);
            if (cur is not IdentifierExpression targetId) continue;

            var refDecl = FindEnclosingVarDecl(assign, refId.Identifier);
            var targetDecl = FindEnclosingVarDecl(assign, targetId.Identifier);
            if (refDecl?.Parent is not BlockStatement refBlock || targetDecl?.Parent is not BlockStatement targetBlock)
                continue;
            if (!targetBlock.Ancestors.Contains(refBlock) || targetDecl.Variables.Count != 1)
                continue;

            var targetVar = targetDecl.Variables.Single();
            if (refBlock.Statements.OfType<VariableDeclarationStatement>()
                .Any(v => v.Variables.Any(vi => vi.Name == targetVar.Name)))
                continue;

            var anchor = targetBlock.AncestorsAndSelf.OfType<Statement>().FirstOrDefault(s => s.Parent == refBlock)
                ?? refBlock.Statements.FirstOrDefault();
            if (targetVar.Initializer is null || targetVar.Initializer is DefaultValueExpression)
            {
                targetDecl.Remove();
                if (anchor is not null) refBlock.Statements.InsertBefore(anchor, targetDecl);
                else refBlock.Statements.Add(targetDecl);
            }
            else
            {
                var init = targetVar.Initializer.Detach();
                var hoisted = new VariableDeclarationStatement(
                    targetDecl.Type.Clone(), targetVar.Name, new DefaultValueExpression(targetDecl.Type.Clone()));
                targetDecl.ReplaceWith(new ExpressionStatement(new AssignmentExpression(
                    new IdentifierExpression(targetVar.Name), init)));
                if (anchor is not null) refBlock.Statements.InsertBefore(anchor, hoisted);
                else refBlock.Statements.Add(hoisted);
            }
        }

        static VariableDeclarationStatement? FindEnclosingVarDecl(AstNode origin, string name)
        {
            for (AstNode? n = origin; n is not null; n = n.Parent)
            {
                if (n is BlockStatement b)
                {
                    foreach (var vds in b.Statements.OfType<VariableDeclarationStatement>())
                        if (vds.Variables.Any(v => v.Name == name))
                            return vds;
                }
            }
            return null;
        }
    }

    /// <summary>An assignment to a local whose only declaration sits inside a sibling loop scope
    /// (folded into a <c>for</c> initializer) names no visible variable; redeclare it at the
    /// assignment with the type of the existing declaration.</summary>
    private static void DeclareUndeclaredAssignedLocals(SyntaxTree tree)
    {
        var roots = new List<AstNode>();
        roots.AddRange(AstWalk.Collect<MethodDeclaration>(tree));
        roots.AddRange(AstWalk.Collect<ConstructorDeclaration>(tree));
        roots.AddRange(AstWalk.Collect<Accessor>(tree));

        foreach (var root in roots)
        {
            // Only loop-scoped declarations (for-initializer, foreach variable) can strand a later
            // assignment outside their scope; other sibling declarations are not proof of reuse.
            var candidates = new Dictionary<string, (AstType Type, AstNode Node)>(StringComparer.Ordinal);
            foreach (var f in root.Descendants.OfType<ForStatement>())
                foreach (var decl in f.Initializers.OfType<VariableDeclarationStatement>())
                    foreach (var vi in decl.Variables)
                        if (vi.Name is { } n && n != "_" && !candidates.ContainsKey(n))
                            candidates[n] = (decl.Type, decl);
            foreach (var f in root.Descendants.OfType<ForeachStatement>())
                if (f.VariableDesignation is SingleVariableDesignation svd && svd.Identifier != "_" && !candidates.ContainsKey(svd.Identifier))
                    candidates[svd.Identifier] = (f.VariableType, f);
            if (candidates.Count == 0) continue;

            // Names introduced by declaration expressions (out/ref variables) are declared by
            // those expressions; never redeclare them.
            var expressionDeclared = new HashSet<string>(
                root.Descendants.OfType<DeclarationExpression>()
                    .Select(d => d.Designation)
                    .OfType<SingleVariableDesignation>()
                    .Select(d => d.Identifier));

            foreach (var assign in root.Descendants.OfType<AssignmentExpression>().ToList())
            {
                if (assign.Operator != AssignmentOperatorType.Assign
                    || assign.Left is not IdentifierExpression id
                    || assign.Parent is not ExpressionStatement stmt
                    || id.Identifier == "_"
                    || id.Annotation<MemberResolveResult>() is not null
                    || expressionDeclared.Contains(id.Identifier)
                    || !candidates.TryGetValue(id.Identifier, out var candidate)
                    || IsDeclaredAt(assign, id.Identifier, root))
                    continue;
                // A declaration inside a lambda body does not declare the name outside it.
                if (candidate.Node.Ancestors.OfType<LambdaExpression>().Any(l => !assign.Ancestors.Contains(l))
                    || candidate.Node.Ancestors.OfType<AnonymousMethodExpression>().Any(l => !assign.Ancestors.Contains(l)))
                    continue;
                stmt.ReplaceWith(new VariableDeclarationStatement(candidate.Type.Clone(), id.Identifier, assign.Right.Detach()));
            }
        }

        static bool IsDeclaredAt(AstNode origin, string name, AstNode root)
        {
            if (root is MethodDeclaration md && md.Parameters.Any(p => p.Name == name)) return true;
            if (root is ConstructorDeclaration cd && cd.Parameters.Any(p => p.Name == name)) return true;
            for (AstNode? n = origin; n is not null; n = n.Parent)
            {
                switch (n)
                {
                    case BlockStatement b when b.Statements.OfType<VariableDeclarationStatement>()
                        .Any(v => v.Variables.Any(vi => vi.Name == name)):
                        return true;
                    case ForStatement f when f.Initializers.OfType<VariableDeclarationStatement>()
                        .Any(v => v.Variables.Any(vi => vi.Name == name)):
                        return true;
                    case ForeachStatement f when f.VariableDesignation is SingleVariableDesignation svd && svd.Identifier == name:
                        return true;
                    case LambdaExpression l when l.Parameters.Any(p => p.Name == name):
                        return true;
                    case AnonymousMethodExpression a when a.Parameters.Any(p => p.Name == name):
                        return true;
                }
                if (n == root) break;
            }
            return false;
        }
    }

    /// <summary>A negated struct operand materializes as <c>0 - x</c> when the lift folds unary
    /// negation through a zero literal; no subtraction from int exists for it, so spell unary minus
    /// when the operand's type declares the unary operator.</summary>
    private static void SpellStructNegationAsUnaryMinus(SyntaxTree tree)
    {
        foreach (var bin in AstWalk.Collect<BinaryOperatorExpression>(tree))
        {
            if (bin.Operator != BinaryOperatorType.Subtract
                || UnwrapParens(bin.Left) is not PrimitiveExpression { Value: 0 }
                || bin.Right.Annotation<ResolveResult>()?.Type is not { Kind: TypeKind.Struct } operandType
                || operandType.GetDefinition()?.Methods.Any(m => m.Name == "op_UnaryNegation") != true
                || operandType.GetDefinition()?.Methods.Any(m => m.Name == "op_Subtraction"
                    && m.Parameters.Count == 2
                    && m.Parameters[0].Type.FullName is "System.SByte" or "System.Byte" or "System.Int16" or "System.UInt16"
                        or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64"
                        or "System.Single" or "System.Double" or "System.Decimal") == true)
                continue;
            var right = UnwrapParens(bin.Right).Detach();
            bin.ReplaceWith(new UnaryOperatorExpression(UnaryOperatorType.Minus,
                right is BinaryOperatorExpression or UnaryOperatorExpression or ConditionalExpression or AssignmentExpression
                    ? new ParenthesizedExpression(right)
                    : right));
        }
    }

}
