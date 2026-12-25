using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;

namespace Il2CppStudio.Core.Decompilation.Transforms;

public static partial class InlinedCallReconstructor
{
    // ------------------------------------------------------------------ alias & utility helpers

    private static Dictionary<string, Expression> BuildEffectiveAliasesForBlock(
        BlockStatement block,
        BlockStatement methodBody,
        CallerContext caller)
    {
        if (ReferenceEquals(block, methodBody))
            return BuildBlockAliasMap(methodBody, caller);

        var ancestors = new List<BlockStatement>();
        for (AstNode? cur = block; cur is not null; cur = cur.Parent)
        {
            if (cur is BlockStatement b)
                ancestors.Add(b);
            if (ReferenceEquals(cur, methodBody))
                break;
        }
        ancestors.Reverse();

        var combined = new Dictionary<string, Expression>(StringComparer.Ordinal);
        foreach (var anc in ancestors)
        {
            var ancAliases = BuildBlockAliasMap(anc, caller);
            var ancMutated = new HashSet<string>(StringComparer.Ordinal);
            AstWalk.ForEachNode(anc, n =>
            {
                if (n is AssignmentExpression a && a.Left is IdentifierExpression lid)
                    ancMutated.Add(lid.Identifier);
                else if (n is DirectionExpression d && d.Expression is IdentifierExpression did)
                    ancMutated.Add(did.Identifier);
                else if (n is UnaryOperatorExpression { Operator: UnaryOperatorType.Increment or UnaryOperatorType.Decrement or UnaryOperatorType.PostIncrement or UnaryOperatorType.PostDecrement } u
                    && u.Expression is IdentifierExpression uid)
                    ancMutated.Add(uid.Identifier);
            });
            foreach (var mut in ancMutated)
                combined.Remove(mut);
            foreach (var kv in ancAliases)
                combined[kv.Key] = kv.Value;
        }
        return combined;
    }

    private static Dictionary<string, Expression> BuildBlockAliasMap(BlockStatement block, CallerContext caller)
    {
        var raw = new Dictionary<string, Expression>(StringComparer.Ordinal);
        var mutatedVars = new HashSet<string>(StringComparer.Ordinal);

        AstWalk.ForEachNode(block, n =>
        {
            if (n is AssignmentExpression a && a.Left is IdentifierExpression lid)
                mutatedVars.Add(lid.Identifier);
            else if (n is DirectionExpression d && d.Expression is IdentifierExpression did)
                mutatedVars.Add(did.Identifier);
            else if (n is UnaryOperatorExpression { Operator: UnaryOperatorType.Increment or UnaryOperatorType.Decrement or UnaryOperatorType.PostIncrement or UnaryOperatorType.PostDecrement } u
                && u.Expression is IdentifierExpression uid)
                mutatedVars.Add(uid.Identifier);
        });

        foreach (var s in block.Statements)
        {
            if (s is VariableDeclarationStatement { Variables.Count: 1 } vd
                && vd.Variables.Single() is { Initializer: {} init } v
                && init is not DefaultValueExpression
                && !mutatedVars.Contains(v.Name)
                && !(vd.Type is ComposedType { HasRefSpecifier: true })
                && !HasSideEffects(init))
            {
                raw[v.Name] = init;
            }
        }

        // Also capture converging `if / else if / else { ... return; }` invariant local assignments (e.g. `PrincipalScript.CorrectPlayer`).
        foreach (var s in block.Statements)
        {
            if (s is IfElseStatement ifs)
                CollectBranchInvariantAliases(ifs, mutatedVars, raw);
        }

        return raw;
    }

    private static void CollectBranchInvariantAliases(
        IfElseStatement ifs,
        HashSet<string> mutatedVars,
        Dictionary<string, Expression> dest)
    {
        var branchMaps = new List<Dictionary<string, Expression>>();
        IfElseStatement? cur = ifs;
        while (cur is not null)
        {
            if (CollectDirectAssignsIfNotTerminating(cur.TrueStatement, out var tbMap))
                branchMaps.Add(tbMap);

            if (cur.FalseStatement is IfElseStatement nextIf)
            {
                cur = nextIf;
                continue;
            }
            if (cur.FalseStatement is not null && CollectDirectAssignsIfNotTerminating(cur.FalseStatement, out var fbMap))
                branchMaps.Add(fbMap);
            break;
        }
        if (branchMaps.Count < 2) return;

        foreach (var (name, expr) in branchMaps[0])
        {
            if (dest.ContainsKey(name)) continue;
            if (branchMaps.Skip(1).All(m => m.TryGetValue(name, out var other) && ExpressionsStructurallyEqual(expr, other)))
                dest[name] = expr;
        }
    }

    private static bool CollectDirectAssignsIfNotTerminating(Statement branch, out Dictionary<string, Expression> assigns)
    {
        assigns = new Dictionary<string, Expression>(StringComparer.Ordinal);
        var stmts = branch is BlockStatement b ? b.Statements.ToList() : [branch];
        if (stmts.Count > 0 && stmts[^1] is ReturnStatement or ThrowStatement)
            return false; // terminating branch does not reach statements after the if-else
        foreach (var s in stmts)
        {
            if (s is ExpressionStatement { Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: IdentifierExpression lhs, Right: var r } }
                && !HasSideEffects(r))
            {
                assigns[lhs.Identifier] = r;
            }
        }
        return assigns.Count > 0;
    }

    /// <summary>A whole-body single-return expression matching a same-type peer method is an ICF duplicate,
    /// not evidence of a former call: outlining it makes the peers call each other. Property getters stay
    /// outlineable because an inlined field/expression read recovered to a property call is expected.</summary>
    private static bool IsSingleReturnPeerOutline(CalleeTemplate tmpl, CallerContext caller, Expression node) =>
        caller.IsSingleReturnBody && !tmpl.IsPropertyGetter && IsCallerSameType(tmpl, caller)
        && node.Parent is ReturnStatement;

    private static bool IsSameCallee(CalleeTemplate tmpl, CallerContext caller)
    {
        if (!IsCallerSameType(tmpl, caller)) return false;
        if (string.Equals(tmpl.CalleeSignatureKey, caller.SignatureKey, StringComparison.Ordinal))
            return true;
        if (!string.Equals(tmpl.Name, caller.MethodName, StringComparison.Ordinal)
            || tmpl.IsPropertyGetter != caller.IsPropertyGetter
            || tmpl.Parameters.Count != caller.ParamShortTypes.Count)
            return false;
        for (var i = 0; i < tmpl.Parameters.Count; i++)
        {
            if (!string.Equals(tmpl.Parameters[i].ShortTypeName, caller.ParamShortTypes[i], StringComparison.Ordinal))
                return false;
        }
        return true;
    }

    private static string StripGenericArity(string name)
    {
        var tick = name.LastIndexOf('`');
        if (tick <= 0) return name;
        for (var i = tick + 1; i < name.Length; i++)
            if (!char.IsAsciiDigit(name[i])) return name;
        return name[..tick];
    }

    private static bool IsCallerSameType(CalleeTemplate tmpl, CallerContext caller) =>
        string.Equals(tmpl.DeclaringTypeFullName, caller.TypeFullName, StringComparison.Ordinal)
        || string.Equals(StripGenericArity(tmpl.DeclaringTypeFullName), StripGenericArity(caller.TypeFullName), StringComparison.Ordinal);

    private static bool IsCallerSameOrDerivedOf(CalleeTemplate tmpl, CallerContext caller) =>
        IsCallerSameType(tmpl, caller)
        || (caller.OwnerTypeDef?.GetAllBaseTypeDefinitions().Any(bt => string.Equals(bt.FullName, tmpl.DeclaringTypeFullName, StringComparison.Ordinal)) == true);

    private static HashSet<string> CollectDeclaredMemberNames(TypeDeclaration? td, ITypeDefinition? def)
    {
        var set = new HashSet<string>(StringComparer.Ordinal);
        if (td is not null)
        {
            foreach (var m in td.Members)
            {
                if (m is FieldDeclaration fd) foreach (var v in fd.Variables) set.Add(v.Name);
                else if (m is PropertyDeclaration pd) set.Add(pd.Name);
                else if (m is MethodDeclaration md) set.Add(md.Name);
            }
        }
        if (def is not null)
        {
            foreach (var mem in def.GetMembers()) set.Add(mem.Name);
        }
        return set;
    }

    private static HashSet<string> CollectLocalNames(BlockStatement body, IReadOnlyList<string> paramNames)
    {
        var set = new HashSet<string>(paramNames, StringComparer.Ordinal);
        AstWalk.Visit<VariableInitializer>(body, vi => set.Add(vi.Name));
        return set;
    }

    private static bool HasReadAfter(List<Statement> stmts, int startIdx, string name)
    {
        for (var i = startIdx; i < stmts.Count; i++)
        {
            if (stmts[i] is ExpressionStatement { Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: IdentifierExpression lhs, Right: var rhs } }
                && lhs.Identifier == name && !AstWalk.HasAny(rhs, n => n is IdentifierExpression id && id.Identifier == name))
                return false;
            if (AstWalk.HasAny(stmts[i], n => n is IdentifierExpression id && id.Identifier == name))
                return true;
        }
        return false;
    }

    private static bool ReferencesIdentifier(Expression expr, string name) =>
        (expr is IdentifierExpression id0 && id0.Identifier == name)
        || AstWalk.HasAny(expr, n => n is IdentifierExpression id && id.Identifier == name
            && !(id.Parent is MemberReferenceExpression mr && mr.MemberName == name && mr.Target != id));

    private static bool HasSideEffects(Expression expr) =>
        AstWalk.HasAny(expr, static n =>
            n is InvocationExpression or ObjectCreateExpression or AssignmentExpression or DirectionExpression
            || n is UnaryOperatorExpression { Operator: UnaryOperatorType.Increment or UnaryOperatorType.Decrement or UnaryOperatorType.PostIncrement or UnaryOperatorType.PostDecrement })
        || expr is InvocationExpression or ObjectCreateExpression or AssignmentExpression or DirectionExpression
        || expr is UnaryOperatorExpression { Operator: UnaryOperatorType.Increment or UnaryOperatorType.Decrement or UnaryOperatorType.PostIncrement or UnaryOperatorType.PostDecrement };

    private static Expression UnwrapLosslessIntCast(Expression e) =>
        Unparen(e) is CastExpression { Type: PrimitiveType { Keyword: "int" } } ce ? Unparen(ce.Expression) : Unparen(e);

    private static Expression? Unparen(Expression? e)
    {
        while (e is ParenthesizedExpression p) e = p.Expression;
        return e;
    }

    private static Statement? UnwrapSingleStmt(Statement s) => s switch
    {
        BlockStatement { Statements.Count: 1 } b => b.Statements.Single(),
        BlockStatement => null,
        _ => s,
    };

    private static int FindParamIndex(CalleeTemplate tmpl, string name)
    {
        for (var i = 0; i < tmpl.Parameters.Count; i++)
            if (tmpl.Parameters[i].Name == name) return i;
        return -1;
    }

    private static bool IsCommutativeOrSymmetric(BinaryOperatorType op) => op is
        BinaryOperatorType.Add or BinaryOperatorType.Multiply
        or BinaryOperatorType.Equality or BinaryOperatorType.InEquality
        or BinaryOperatorType.ConditionalAnd or BinaryOperatorType.ConditionalOr
        or BinaryOperatorType.BitwiseAnd or BinaryOperatorType.BitwiseOr or BinaryOperatorType.ExclusiveOr;

    private static BinaryOperatorType? FlipRelational(BinaryOperatorType op) => op switch
    {
        BinaryOperatorType.LessThan => BinaryOperatorType.GreaterThan,
        BinaryOperatorType.LessThanOrEqual => BinaryOperatorType.GreaterThanOrEqual,
        BinaryOperatorType.GreaterThan => BinaryOperatorType.LessThan,
        BinaryOperatorType.GreaterThanOrEqual => BinaryOperatorType.LessThanOrEqual,
        _ => null,
    };

    private static bool IsNegatableConstant(Expression e, out Expression negated)
    {
        e = Unparen(e);
        negated = null!;
        switch (e)
        {
            case PrimitiveExpression { Value: float f }:
                negated = new PrimitiveExpression(-f);
                return true;
            case PrimitiveExpression { Value: double d }:
                negated = new PrimitiveExpression(-d);
                return true;
            case PrimitiveExpression { Value: int i }:
                negated = new PrimitiveExpression(-i);
                return true;
            default:
                return false;
        }
    }

    private static bool PrimitivesEqual(object? a, object? b)
    {
        if (Equals(a, b)) return true;
        if (a is int ia && b is long lb) return ia == lb;
        if (a is long la && b is int ib) return la == ib;
        if (a is float fa && b is double db) return Math.Abs(fa - db) < 1e-6;
        if (a is double da && b is float fb) return Math.Abs(da - fb) < 1e-6;
        return false;
    }

    private static bool TryGetIntConstant(Expression e, out long value)
    {
        e = Unparen(e);
        if (e is PrimitiveExpression { Value: int i }) { value = i; return true; }
        if (e is PrimitiveExpression { Value: uint u }) { value = u; return true; }
        if (e is PrimitiveExpression { Value: long l }) { value = l; return true; }
        value = 0;
        return false;
    }

    private static bool TypesMatch(string a, string b, string fallbackShort) =>
        string.Equals(a, b, StringComparison.Ordinal) || string.Equals(a, fallbackShort, StringComparison.Ordinal);

    private static bool ExpressionsStructurallyEqual(Expression a, Expression b) =>
        string.Equals(Unparen(a).ToString(), Unparen(b).ToString(), StringComparison.Ordinal);

    private static void RestoreBindings(
        MatchBindings target,
        MatchBindings snapshot,
        out Expression? recv,
        Expression? savedRecv,
        out bool recvThis,
        bool savedRecvThis)
    {
        target.Args.Clear();
        foreach (var kv in snapshot.Args) target.Args[kv.Key] = kv.Value;
        target.LocalRenames.Clear();
        foreach (var kv in snapshot.LocalRenames) target.LocalRenames[kv.Key] = kv.Value;
        recv = savedRecv;
        recvThis = savedRecvThis;
    }

    private static void AddSameAssemblyType(IType t, IModule? curModule, HashSet<string> dest)
    {
        if (t is ArrayType arr) t = arr.ElementType;
        if (t.GetDefinition() is { Kind: TypeKind.Class or TypeKind.Struct } def && !def.Name.Contains('<'))
        {
            if (curModule is null || ReferenceEquals(def.ParentModule, curModule))
                dest.Add(def.FullName);
        }
    }

    private static string GetTypeFullName(TypeDeclaration td)
    {
        var stack = new Stack<string>();
        for (AstNode? a = td; a is not null; a = a.Parent)
        {
            if (a is TypeDeclaration t) stack.Push(t.Name);
            else if (a is NamespaceDeclaration ns && !string.IsNullOrEmpty(ns.Name)) stack.Push(ns.Name);
        }
        return string.Join('.', stack);
    }

    /// <summary>
    /// How the call site must spell a parameter's enum type. A nested enum is reachable only through the chain that
    /// declares it — `Event2D_Controller.CgEffectParam.Type`, never `Type` — and the reconstructed call has no other
    /// source for that chain, so the metadata full name (which separates nesting with `/`) is used when one is nested.
    /// A top-level enum keeps its short name, which is what every non-nested call site already binds to.
    /// </summary>
    internal static string QualifiedTypeName(TemplateParam param) =>
        param.IsNestedEnum || param.TypeFullName.Contains('/')
            ? param.TypeFullName.Replace('/', '.').Replace('+', '.')
            : param.ShortTypeName;

    private static Expression EnumTypeExpression(TemplateParam param) =>
        param.IsNestedEnum || param.TypeFullName.Contains('/')
            ? new TypeReferenceExpression(ParseAstType(QualifiedTypeName(param)))
            : new IdentifierExpression(param.ShortTypeName);

    private static AstType ParseAstType(string fullName)
    {
        var parts = fullName.Split('.');
        AstType cur = new SimpleType(parts[0]);
        for (var i = 1; i < parts.Length; i++)
            cur = new MemberType(cur, parts[i]);
        return cur;
    }

    private static string ExtractShortName(AstType t) => t switch
    {
        SimpleType st => st.Identifier,
        MemberType mt => mt.MemberName,
        PrimitiveType pt => pt.Keyword,
        _ => t.ToString(),
    };

    private static bool DuplicateSingleStatementGotoTails(BlockStatement body)
    {
        if (!AstWalk.HasAny<LabelStatement>(body) || !AstWalk.HasAny<GotoStatement>(body))
            return false;

        var any = false;
        var progress = true;
        while (progress)
        {
            progress = false;
            var blocks = new List<BlockStatement> { body };
            AstWalk.CollectInto(body, blocks);

            foreach (var blk in blocks)
            {
                if (!ReferenceEquals(blk, body) && !AstWalk.IsAttachedTo(blk, body)) continue;
                var stmts = blk.Statements.ToList();
                for (var i = 1; i + 2 < stmts.Count; i++)
                {
                    if (stmts[i] is not LabelStatement lbl) continue;
                    if (stmts[i - 1] is not (ReturnStatement or ThrowStatement or BreakStatement or ContinueStatement or GotoStatement or YieldBreakStatement))
                        continue;

                    var tailExprs = new List<ExpressionStatement>();
                    var termIdx = -1;
                    for (var k = 1; k <= 3 && i + k + 1 < stmts.Count; k++)
                    {
                        if (stmts[i + k] is ExpressionStatement es)
                        {
                            tailExprs.Add(es);
                            if (stmts[i + k + 1] is GotoStatement or ReturnStatement)
                            {
                                termIdx = i + k + 1;
                                break;
                            }
                        }
                        else
                        {
                            break;
                        }
                    }
                    if (tailExprs.Count == 0 || termIdx < 0)
                        continue;

                    if (stmts[termIdx] is GotoStatement nextG && nextG.Label == lbl.Label) continue;

                    var targetingGotos = AstWalk.Collect<GotoStatement>(body, g => g.Label == lbl.Label);
                    if (targetingGotos.Count == 0 || targetingGotos.Count > 6) continue;
                    if (targetingGotos.Any(g => g.Parent is not BlockStatement)) continue;

                    foreach (var g in targetingGotos)
                    {
                        var gBlk = (BlockStatement)g.Parent!;
                        foreach (var tailExpr in tailExprs)
                            gBlk.Statements.InsertBefore(g, (Statement)tailExpr.Clone());
                        gBlk.Statements.InsertBefore(g, (Statement)stmts[termIdx].Clone());
                        g.Remove();
                    }
                    stmts[i].Remove();
                    foreach (var tailExpr in tailExprs)
                        tailExpr.Remove();
                    stmts[termIdx].Remove();
                    progress = true;
                    any = true;
                    break;
                }
                if (progress) break;
            }

            if (!progress)
            {
                // Prune fall-through `goto L;` immediately preceding `L:` or trailing inside `if`/`else` right before `L:`.
                foreach (var blk in blocks)
                {
                    if (!ReferenceEquals(blk, body) && !AstWalk.IsAttachedTo(blk, body)) continue;
                    var stmts = blk.Statements.ToList();
                    for (var i = 0; i + 1 < stmts.Count; i++)
                    {
                        if (stmts[i + 1] is not LabelStatement nextLbl) continue;
                        if (stmts[i] is GotoStatement gDirect && gDirect.Label == nextLbl.Label)
                        {
                            gDirect.Remove();
                            progress = true;
                            any = true;
                            break;
                        }
                        if (stmts[i] is IfElseStatement ifs)
                        {
                            if (RemoveTrailingGoto(ifs.TrueStatement, nextLbl.Label)
                                | RemoveTrailingGoto(ifs.FalseStatement, nextLbl.Label))
                            {
                                progress = true;
                                any = true;
                                break;
                            }
                        }
                    }
                    if (progress) break;
                }
            }

            if (!progress)
            {
                var usedLabels = new HashSet<string>(
                    AstWalk.Collect<GotoStatement>(body).Select(static g => g.Label),
                    StringComparer.Ordinal);
                foreach (var lbl in AstWalk.Collect<LabelStatement>(body))
                {
                    if (!usedLabels.Contains(lbl.Label))
                    {
                        lbl.Remove();
                        progress = true;
                        any = true;
                    }
                }
            }
        }
        return any;

        static bool RemoveTrailingGoto(Statement branch, string label)
        {
            if (branch is BlockStatement b)
            {
                if (b.Statements.LastOrDefault() is GotoStatement g && g.Label == label)
                {
                    g.Remove();
                    return true;
                }
                if (b.Statements.LastOrDefault() is IfElseStatement tailIf)
                    return RemoveTrailingGoto(tailIf.TrueStatement, label) | RemoveTrailingGoto(tailIf.FalseStatement, label);
            }
            if (branch is IfElseStatement nestedIf)
                return RemoveTrailingGoto(nestedIf.TrueStatement, label) | RemoveTrailingGoto(nestedIf.FalseStatement, label);
            return false;
        }
    }

    private static int CountBodyNodes(BlockStatement body)
    {
        var count = 1;
        AstWalk.ForEachNode(body, _ => count++);
        return count;
    }

}
