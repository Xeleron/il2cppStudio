using System.Diagnostics.CodeAnalysis;
using System.Text;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>Parameter descriptor for an extracted callee template.</summary>
public sealed record TemplateParam(
    int Index,
    string Name,
    string TypeFullName,
    string ShortTypeName,
    bool IsBool,
    bool IsEnum,
    IReadOnlyDictionary<long, string>? EnumNames,
    string? GenericTypeName = null,
    bool IsNestedEnum = false);

/// <summary>
/// Normalized AST template representing a small-to-medium method or property getter
/// whose body may have been inlined into callers by IL2CPP / MSVC.
/// </summary>
public sealed class CalleeTemplate
{
    public required string DeclaringTypeFullName { get; init; }
    public required string DeclaringTypeName { get; init; }
    public required IReadOnlySet<string> BaseTypeFullNames { get; init; }
    public required string Name { get; init; }
    public required bool IsPropertyGetter { get; init; }
    public required bool IsStatic { get; init; }
    public required bool IsVoid { get; init; }
    public required string ReturnTypeFullName { get; init; }
    public required Accessibility Accessibility { get; init; }
    public required IReadOnlyList<TemplateParam> Parameters { get; init; }
    public required IReadOnlyList<Statement> Statements { get; init; }
    public int TotalStatements { get; init; }
    public required Expression? PureReturnExpression { get; init; }
    public required IReadOnlyDictionary<int, Expression>? FixedArgs { get; init; }
    public required bool AccessesPrivateMembers { get; init; }
    public required bool ContainsControlFlow { get; init; }
    public required bool HasCompoundSingleStatement { get; init; }
    public required bool IsUniquePublicZeroArgConstantSetter { get; init; }
    public required int Weight { get; init; }
    public required string CalleeSignatureKey { get; init; }
}

/// <summary>
/// Extracts normalized, side-effect-aware AST templates from a decompiled <see cref="SyntaxTree"/>
/// without any runtime reflection.
/// </summary>
public static class TemplateExtractor
{
    private const int MaxTemplateStatements = 25;

    public static IReadOnlyList<CalleeTemplate> ExtractFromType(SyntaxTree tree, string? targetTypeFullName = null) =>
        ExtractFromTypes(AstWalk.Collect<TypeDeclaration>(tree), targetTypeFullName);

    /// <summary>
    /// Extracts templates from already-collected type declarations, in the same order as a tree scan.
    /// Repeat lookups in one caller tree reuse the declaration list instead of rescanning the tree.
    /// </summary>
    internal static IReadOnlyList<CalleeTemplate> ExtractFromTypes(
        IReadOnlyList<TypeDeclaration> typeDeclarations,
        string? targetTypeFullName = null)
    {
        var results = new List<CalleeTemplate>();
        foreach (var td in typeDeclarations)
        {
            if (td.Name.Contains('<') || td.Name.Contains('>')) continue;
            var typeDef = td.GetSymbol() as ITypeDefinition;
            var fullName = typeDef?.FullName ?? GetTypeFullName(td);
            if (targetTypeFullName is not null && !string.Equals(fullName, targetTypeFullName, StringComparison.Ordinal))
                continue;

            var baseTypes = new HashSet<string>(StringComparer.Ordinal);
            if (typeDef is not null)
            {
                foreach (var bt in typeDef.GetAllBaseTypeDefinitions())
                {
                    if (!string.Equals(bt.FullName, fullName, StringComparison.Ordinal))
                        baseTypes.Add(bt.FullName);
                }
            }

            var typeMemberAccess = CollectTypeMemberInfo(td, typeDef);
            var constantSetters = new List<(MethodDeclaration Method, CalleeTemplate Template, string FieldKey)>();
            var fieldConstantCounts = new Dictionary<string, int>(StringComparer.Ordinal);

            foreach (var member in td.Members)
            {
                if (member is MethodDeclaration md)
                {
                    if (md.Body is null) continue;
                    if (md.Name.Contains('<') || md.Name.Contains('>')) continue;
                    if (md.Modifiers.HasFlag(Modifiers.Abstract) || md.Modifiers.HasFlag(Modifiers.Extern)) continue;
                    if (md.Parameters.Any(p => p.ParameterModifier != ReferenceKind.None)) continue;

                    var stmts = NormalizeBodyStatements(md.Body);
                    if (stmts.Count == 0 || stmts.Count > MaxTemplateStatements) continue;
                    if (AstWalk.HasAny(md.Body, static n => n is YieldReturnStatement or YieldBreakStatement or GotoStatement or LabelStatement))
                        continue;

                    var methodSym = md.GetSymbol() as IMethod;
                    var isVoid = methodSym?.ReturnType.IsKnownType(KnownTypeCode.Void) ?? IsVoidAstType(md.ReturnType);
                    var retFullName = methodSym?.ReturnType.FullName ?? md.ReturnType.ToString();
                    var acc = methodSym?.Accessibility ?? AccessibilityFromModifiers(md.Modifiers);
                    var isStatic = md.Modifiers.HasFlag(Modifiers.Static);
                    var parameters = ExtractParams(md, methodSym);
                    var sigKey = BuildSignatureKey(md.Name, parameters);
                    var localAndParamNames = CollectEntityLocalAndParamNames(md);

                    var qualStmts = stmts.Select(s => QualifyDeclaringMembers(s, fullName, typeMemberAccess, isStatic, localAndParamNames)).ToList();
                    var accessesPrivate = UsesPrivateMember(qualStmts, typeMemberAccess);

                    // Pure expression template (single `return expr;` or 2-stmt guard return `if (c) return false; return b;`).
                    Expression? pureExpr = null;
                    if (!isVoid)
                        pureExpr = TryBuildPureReturnExpr(qualStmts, typeMemberAccess);

                    if (pureExpr is not null)
                    {
                        AddPureExprTemplate(
                            results, fullName, td.Name, baseTypes, md.Name, isPropertyGetter: false,
                            isStatic, retFullName, acc, parameters, pureExpr, accessesPrivate, sigKey);

                        // If the pure expression invokes a pure same-type 1-stmt helper (e.g., `GetActionKey(action)` inside `GetActionKeyDown`),
                        // also emit its expanded form so callers match whether the inner call was inlined or not.
                        var expandedPureExpr = TryExpandPureSameTypeCalls(pureExpr, typeMemberAccess);
                        if (expandedPureExpr is not null)
                        {
                            var expandedPrivate = accessesPrivate || AstWalk.HasAny(expandedPureExpr,
                                n => n is MemberReferenceExpression { Target: ThisReferenceExpression or TypeReferenceExpression } mr
                                    && typeMemberAccess.NonPublicNames.Contains(mr.MemberName));
                            AddPureExprTemplate(
                                results, fullName, td.Name, baseTypes, md.Name, isPropertyGetter: false,
                                isStatic, retFullName, acc, parameters, expandedPureExpr, expandedPrivate, sigKey);
                        }
                    }

                    // Statement-sequence templates (void methods, or bool branch-pruned specializations).
                    if (isVoid)
                    {
                        AddStatementTemplates(
                            results,
                            constantSetters,
                            fieldConstantCounts,
                            md,
                            fullName,
                            td.Name,
                            baseTypes,
                            acc,
                            isStatic,
                            retFullName,
                            parameters,
                            qualStmts,
                            accessesPrivate,
                            sigKey);
                    }
                }
                else if (member is PropertyDeclaration pd
                    && (pd.ExpressionBody is not null || (pd.Getter is {} getter && getter.Body is not null)))
                {
                    if (pd.Name.Contains('<')) continue;
                    var propSym = pd.GetSymbol() as IProperty;
                    var acc = propSym?.Getter?.Accessibility ?? propSym?.Accessibility ?? AccessibilityFromModifiers(pd.Modifiers);
                    var isStatic = pd.Modifiers.HasFlag(Modifiers.Static);
                    List<Statement> qualStmts;
                    if (pd.ExpressionBody is not null)
                    {
                        var qualRet = QualifyDeclaringMembers(
                            new ReturnStatement((Expression)pd.ExpressionBody.Clone()),
                            fullName,
                            typeMemberAccess,
                            isStatic,
                            []);
                        qualStmts = [qualRet];
                    }
                    else
                    {
                        var propGetter = pd.Getter!;
                        if (propGetter.Body is null || propGetter.Body.Statements.Count != 1) continue;
                        qualStmts = NormalizeBodyStatements(propGetter.Body)
                            .Select(s => QualifyDeclaringMembers(s, fullName, typeMemberAccess, isStatic, CollectEntityLocalAndParamNames(propGetter)))
                            .ToList();
                    }
                    var pureExpr = TryBuildPureReturnExpr(qualStmts, typeMemberAccess);
                    if (pureExpr is null) continue;

                    results.Add(new CalleeTemplate
                    {
                        DeclaringTypeFullName = fullName,
                        DeclaringTypeName = td.Name,
                        BaseTypeFullNames = baseTypes,
                        Name = pd.Name,
                        IsPropertyGetter = true,
                        IsStatic = isStatic,
                        IsVoid = false,
                        ReturnTypeFullName = propSym?.ReturnType.FullName ?? pd.ReturnType.ToString(),
                        Accessibility = acc,
                        Parameters = [],
                        Statements = [],
                        TotalStatements = 0,
                        PureReturnExpression = pureExpr,
                        FixedArgs = null,
                        AccessesPrivateMembers = UsesPrivateMember(qualStmts, typeMemberAccess),
                        ContainsControlFlow = false,
                        HasCompoundSingleStatement = false,
                        IsUniquePublicZeroArgConstantSetter = false,
                        Weight = CountNodes(pureExpr),
                        CalleeSignatureKey = $"{pd.Name}#get",
                    });
                }
            }

            // Reconcile uniqueness of 0-arg public constant-setter templates (`SilenceDoor()`, `GoCrazy()`, ...).
            foreach (var (_, tmpl, fieldKey) in constantSetters)
            {
                if (fieldConstantCounts.GetValueOrDefault(fieldKey) == 1)
                {
                    results.Add(new CalleeTemplate
                    {
                        DeclaringTypeFullName = tmpl.DeclaringTypeFullName,
                        DeclaringTypeName = tmpl.DeclaringTypeName,
                        BaseTypeFullNames = tmpl.BaseTypeFullNames,
                        Name = tmpl.Name,
                        IsPropertyGetter = false,
                        IsStatic = tmpl.IsStatic,
                        IsVoid = true,
                        ReturnTypeFullName = tmpl.ReturnTypeFullName,
                        Accessibility = tmpl.Accessibility,
                        Parameters = tmpl.Parameters,
                        Statements = tmpl.Statements,
                        TotalStatements = tmpl.TotalStatements,
                        PureReturnExpression = null,
                        FixedArgs = tmpl.FixedArgs,
                        AccessesPrivateMembers = tmpl.AccessesPrivateMembers,
                        ContainsControlFlow = tmpl.ContainsControlFlow,
                        HasCompoundSingleStatement = tmpl.HasCompoundSingleStatement,
                        IsUniquePublicZeroArgConstantSetter = true,
                        Weight = tmpl.Weight,
                        CalleeSignatureKey = tmpl.CalleeSignatureKey,
                    });
                }
                else
                {
                    results.Add(tmpl);
                }
            }
        }
        return results;
    }

    private static void AddStatementTemplates(
        List<CalleeTemplate> results,
        List<(MethodDeclaration Method, CalleeTemplate Template, string FieldKey)> constantSetters,
        Dictionary<string, int> fieldConstantCounts,
        MethodDeclaration md,
        string fullName,
        string shortName,
        IReadOnlySet<string> baseTypes,
        Accessibility acc,
        bool isStatic,
        string retFullName,
        List<TemplateParam> parameters,
        List<Statement> qualStmts,
        bool accessesPrivate,
        string sigKey)
    {
        var baseTmpl = BuildStatementTemplate(
            fullName, shortName, baseTypes, md.Name, acc, isStatic, retFullName,
            parameters, qualStmts, fixedArgs: null, accessesPrivate, sigKey);

        if (qualStmts.Count == 1
            && parameters.Count == 0
            && acc is Accessibility.Public or Accessibility.Internal
            && TryGetNonDefaultFieldConstantSetterKey(qualStmts[0], out var setterKey))
        {
            fieldConstantCounts[setterKey] = fieldConstantCounts.GetValueOrDefault(setterKey) + 1;
            constantSetters.Add((md, baseTmpl, setterKey));
        }
        else
        {
            results.Add(baseTmpl);
        }

        // Branch-pruned specializations for methods with 1 bool parameter whose branches depend on it.
        var boolParams = parameters.Where(p => p.IsBool).ToList();
        if (boolParams.Count == 1)
        {
            var bp = boolParams[0];
            if (qualStmts.Any(s => AstWalk.HasAny(s, n => n is IdentifierExpression id && id.Identifier == bp.Name)))
            {
                foreach (var val in new[] { false, true })
                {
                    var pruned = PruneBoolParam(qualStmts, bp.Name, val, out var prunedAnyBranch);
                    if (!prunedAnyBranch || pruned.Count == 0) continue;
                    var prunedPrivate = accessesPrivate || baseTmpl.AccessesPrivateMembers;
                    results.Add(BuildStatementTemplate(
                        fullName, shortName, baseTypes, md.Name, acc, isStatic, retFullName,
                        parameters, pruned, new Dictionary<int, Expression> { [bp.Index] = new PrimitiveExpression(val) },
                        prunedPrivate, sigKey));
                }
            }
        }

        // Default-constant conditional-keep pruning: `target = ((p == DefaultConst) ? target : p);`
        foreach (var p in parameters)
        {
            var (prunedStmts, defaultConst) = TryPruneDefaultKeepParam(qualStmts, p.Name);
            if (prunedStmts is null || defaultConst is null) continue;
            results.Add(BuildStatementTemplate(
                fullName, shortName, baseTypes, md.Name, acc, isStatic, retFullName,
                parameters, prunedStmts, new Dictionary<int, Expression> { [p.Index] = defaultConst },
                accessesPrivate || baseTmpl.AccessesPrivateMembers, sigKey));
        }
    }

    private static CalleeTemplate BuildStatementTemplate(
        string fullName,
        string shortName,
        IReadOnlySet<string> baseTypes,
        string name,
        Accessibility acc,
        bool isStatic,
        string retFullName,
        IReadOnlyList<TemplateParam> parameters,
        List<Statement> stmts,
        IReadOnlyDictionary<int, Expression>? fixedArgs,
        bool accessesPrivate,
        string sigKey)
    {
        var holder = new BlockStatement();
        foreach (var s in stmts) holder.Statements.Add(s);
        var hasControlFlow = stmts.Any(HasControlFlow);
        var hasCompoundSingle = stmts.Count == 1 && IsCompoundSingleStatement(stmts[0]);
        var nodeCount = 0;
        foreach (var s in stmts) nodeCount += CountNodes(s);
        var weight = stmts.Count * 20 + nodeCount + (accessesPrivate ? 3 : 0) + (fixedArgs is not null ? 2 : 0);

        return new CalleeTemplate
        {
            DeclaringTypeFullName = fullName,
            DeclaringTypeName = shortName,
            BaseTypeFullNames = baseTypes,
            Name = name,
            IsPropertyGetter = false,
            IsStatic = isStatic,
            IsVoid = true,
            ReturnTypeFullName = retFullName,
            Accessibility = acc,
            Parameters = parameters,
            Statements = stmts,
            TotalStatements = CountAllStatements(stmts),
            PureReturnExpression = null,
            FixedArgs = fixedArgs,
            AccessesPrivateMembers = accessesPrivate,
            ContainsControlFlow = hasControlFlow,
            HasCompoundSingleStatement = hasCompoundSingle,
            IsUniquePublicZeroArgConstantSetter = false,
            Weight = weight,
            CalleeSignatureKey = sigKey,
        };
    }

    private static bool TryGetNonDefaultFieldConstantSetterKey(Statement stmt, out string key)
    {
        key = "";
        if (stmt is not ExpressionStatement { Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: MemberReferenceExpression mr, Right: var rhs } })
            return false;
        if (mr.Target is not (ThisReferenceExpression or TypeReferenceExpression))
            return false;
        if (!TryFormatNonDefaultConstant(rhs, out var valKey))
            return false;
        key = $"{mr.MemberName}={valKey}";
        return true;
    }

    private static bool TryFormatNonDefaultConstant(Expression rhs, out string valKey)
    {
        valKey = "";
        while (rhs is ParenthesizedExpression p) rhs = p.Expression;
        switch (rhs)
        {
            case PrimitiveExpression { Value: bool b } when b:
                valKey = "true";
                return true;
            case PrimitiveExpression { Value: int i } when i != 0:
                valKey = $"i{i}";
                return true;
            case PrimitiveExpression { Value: float f } when f != 0f:
                valKey = $"f{BitConverter.SingleToInt32Bits(f)}";
                return true;
            case PrimitiveExpression { Value: double d } when d != 0d:
                valKey = $"d{BitConverter.DoubleToInt64Bits(d)}";
                return true;
            case PrimitiveExpression { Value: string s }:
                valKey = $"s:{s}";
                return true;
            case UnaryOperatorExpression { Operator: UnaryOperatorType.Minus } u when TryFormatNonDefaultConstant(u.Expression, out var inner):
                valKey = $"-{inner}";
                return true;
            default:
                return false;
        }
    }

    private static List<Statement> PruneBoolParam(List<Statement> stmts, string paramName, bool value, out bool prunedAnyBranch)
    {
        prunedAnyBranch = false;
        var output = new List<Statement>();
        foreach (var stmt in stmts)
            AppendPruned(stmt, paramName, value, output, ref prunedAnyBranch);
        return output;
    }

    private static void AppendPruned(Statement stmt, string paramName, bool value, List<Statement> dest, ref bool prunedAnyBranch)
    {
        if (stmt is IfElseStatement ifs && TryEvalBoolCondition(ifs.Condition, paramName, value, out var result))
        {
            prunedAnyBranch = true;
            var chosen = result ? ifs.TrueStatement : ifs.FalseStatement;
            if (chosen is not null)
            {
                if (chosen is BlockStatement b)
                    foreach (var s in b.Statements) AppendPruned(s, paramName, value, dest, ref prunedAnyBranch);
                else
                    AppendPruned(chosen, paramName, value, dest, ref prunedAnyBranch);
            }
            return;
        }

        var clone = (Statement)stmt.Clone();
        if (clone is IfElseStatement clonedIf)
        {
            SubstituteBoolParam(clonedIf.Condition, paramName, value);
            var tb = new List<Statement>();
            if (clonedIf.TrueStatement is not null)
            {
                if (clonedIf.TrueStatement is BlockStatement tbBlk)
                    foreach (var s in tbBlk.Statements) AppendPruned(s, paramName, value, tb, ref prunedAnyBranch);
                else
                    AppendPruned(clonedIf.TrueStatement, paramName, value, tb, ref prunedAnyBranch);
            }
            clonedIf.TrueStatement = WrapIfStatements(tb);
            if (clonedIf.FalseStatement is not null)
            {
                var fb = new List<Statement>();
                if (clonedIf.FalseStatement is BlockStatement fbBlk)
                    foreach (var s in fbBlk.Statements) AppendPruned(s, paramName, value, fb, ref prunedAnyBranch);
                else
                    AppendPruned(clonedIf.FalseStatement, paramName, value, fb, ref prunedAnyBranch);
                clonedIf.FalseStatement = fb.Count == 0 ? null : WrapIfStatements(fb);
            }
        }
        else
        {
            SubstituteBoolParam(clone, paramName, value);
        }
        dest.Add(clone);
    }

    private static void SubstituteBoolParam(AstNode root, string paramName, bool value)
    {
        var matches = AstWalk.Collect<IdentifierExpression>(root, id =>
            id.Identifier == paramName
            && !(id.Parent is MemberReferenceExpression mr && mr.MemberName == paramName && mr.Target != id));
        foreach (var id in matches)
            id.ReplaceWith(new PrimitiveExpression(value));
    }

    private static BlockStatement WrapIfStatements(List<Statement> stmts)
    {
        var blk = new BlockStatement();
        foreach (var s in stmts) blk.Statements.Add((Statement)s.Clone());
        return blk;
    }

    private static bool TryEvalBoolCondition(Expression cond, string paramName, bool value, out bool result)
    {
        while (cond is ParenthesizedExpression p) cond = p.Expression;
        if (cond is IdentifierExpression id && id.Identifier == paramName)
        {
            result = value;
            return true;
        }
        if (cond is UnaryOperatorExpression { Operator: UnaryOperatorType.Not } u && TryEvalBoolCondition(u.Expression, paramName, value, out var inner))
        {
            result = !inner;
            return true;
        }
        result = false;
        return false;
    }

    private static Expression? TryBuildPureReturnExpr(List<Statement> stmts, TypeMemberInfo info)
    {
        if (stmts.Count == 1 && stmts[0] is ReturnStatement { Expression: {} r1 })
        {
            return IsPureExpr(r1) ? (Expression)r1.Clone() : null;
        }

        // Collapse 2-statement guard-return bool helpers (`if (!a) return false; return b;` -> `a && b`,
        // `if (a) return false; return b;` -> `!a && b`, `if (a) return true; return b;` -> `a || b`).
        if (stmts.Count == 2
            && stmts[0] is IfElseStatement { FalseStatement: null } ifs
            && UnwrapSingleStatement(ifs.TrueStatement) is ReturnStatement { Expression: PrimitiveExpression { Value: bool guardRet } }
            && stmts[1] is ReturnStatement { Expression: {} tailExpr }
            && IsPureReturnCondition(ifs.Condition, info)
            && IsPureReturnCondition(tailExpr, info))
        {
            var condClone = (Expression)ifs.Condition.Clone();
            var tailClone = (Expression)tailExpr.Clone();
            if (!guardRet)
                return new BinaryOperatorExpression(InvertBoolExpr(condClone), BinaryOperatorType.ConditionalAnd, tailClone);
            return new BinaryOperatorExpression(condClone, BinaryOperatorType.ConditionalOr, tailClone);
        }

        return null;
    }

    private static Expression InvertBoolExpr(Expression expr)
    {
        while (expr is ParenthesizedExpression p) expr = p.Expression.Detach();
        if (expr is UnaryOperatorExpression { Operator: UnaryOperatorType.Not } u)
            return u.Expression.Detach();
        if (expr is BinaryOperatorExpression bin)
        {
            var invOp = bin.Operator switch
            {
                BinaryOperatorType.Equality => BinaryOperatorType.InEquality,
                BinaryOperatorType.InEquality => BinaryOperatorType.Equality,
                BinaryOperatorType.LessThan => BinaryOperatorType.GreaterThanOrEqual,
                BinaryOperatorType.LessThanOrEqual => BinaryOperatorType.GreaterThan,
                BinaryOperatorType.GreaterThan => BinaryOperatorType.LessThanOrEqual,
                BinaryOperatorType.GreaterThanOrEqual => BinaryOperatorType.LessThan,
                _ => (BinaryOperatorType?)null,
            };
            if (invOp is not null)
                return new BinaryOperatorExpression(bin.Left.Detach(), invOp.Value, bin.Right.Detach());
        }
        return new UnaryOperatorExpression(UnaryOperatorType.Not, expr is BinaryOperatorExpression ? new ParenthesizedExpression(expr) : expr);
    }

    private static bool IsPureExpr(Expression expr)
    {
        return !AstWalk.HasAny(expr, static n =>
            n is AssignmentExpression or InvocationExpression or ObjectCreateExpression or DirectionExpression
            || n is UnaryOperatorExpression { Operator: UnaryOperatorType.Increment or UnaryOperatorType.Decrement or UnaryOperatorType.PostIncrement or UnaryOperatorType.PostDecrement });
    }

    private static bool IsPureReturnCondition(Expression expr, TypeMemberInfo info)
    {
        if (IsPureExpr(expr)) return true;
        if (expr is UnaryOperatorExpression { Operator: UnaryOperatorType.Not } u)
            return IsPureReturnCondition(u.Expression, info);
        if (expr is InvocationExpression inv
            && inv.Target is MemberReferenceExpression { Target: ThisReferenceExpression, MemberName: var mName }
            && info.PureReadOnlyMethodNames.Contains(mName))
        {
            return inv.Arguments.All(IsPureExpr);
        }
        return false;
    }

    internal static List<Statement> NormalizeBodyStatements(BlockStatement body)
    {
        var list = new List<Statement>();
        foreach (var raw in body.Statements)
            NormalizeStatementInto((Statement)raw.Clone(), list);
        if (list.Count > 0 && list[^1] is ReturnStatement { Expression: null })
            list.RemoveAt(list.Count - 1);

        // Drop hoisted uninitialized / default(T) `out`-only declarations (`InputBinding value; ... out value`)
        // so callers that hoisted `value` to an outer scope match with the same statement count.
        for (var i = list.Count - 1; i >= 0; i--)
        {
            if (list[i] is VariableDeclarationStatement { Variables.Count: 1 } vd
                && vd.Variables.Single() is { Initializer: var init } v
                && (init is null || init is DefaultValueExpression))
            {
                var usedAsOut = false;
                for (var j = i + 1; j < list.Count; j++)
                {
                    if (AstWalk.HasAny(list[j], n =>
                        n is DirectionExpression { FieldDirection: FieldDirection.Out, Expression: IdentifierExpression id }
                        && id.Identifier == v.Name))
                    {
                        usedAsOut = true;
                        break;
                    }
                }
                if (usedAsOut)
                    list.RemoveAt(i);
            }
        }
        return list;
    }

    internal static void NormalizeStatementInto(Statement stmt, List<Statement> dest)
    {
        switch (stmt)
        {
            // `if ((x = rhs) OP k) { ... }` -> `x = rhs; if (x OP k) { ... }`
            case IfElseStatement ifs when ExtractEmbeddedAssignFromCondition(ifs.Condition, out var preAssign, out var rewrittenCond):
                dest.Add(new ExpressionStatement(preAssign));
                ifs.Condition = rewrittenCond;
                NormalizeIfChildren(ifs);
                dest.Add(ifs);
                return;

            // `T tmp = (x = rhs);` -> `x = rhs; T tmp = x;`
            case VariableDeclarationStatement { Variables.Count: 1 } vds
                when vds.Variables.Single() is { Initializer: {} rawInit } v
                && UnparenExpr(rawInit) is AssignmentExpression { Operator: AssignmentOperatorType.Assign } innerAssign:
                var clonedLhs = (Expression)innerAssign.Left.Clone();
                dest.Add(new ExpressionStatement((Expression)innerAssign.Clone()));
                v.Initializer = clonedLhs;
                dest.Add(vds);
                return;

            case IfElseStatement normalIf:
                NormalizeIfChildren(normalIf);
                dest.Add(normalIf);
                return;

            case WhileStatement ws when ws.EmbeddedStatement is BlockStatement wb:
                ws.EmbeddedStatement = NormalizeBlock(wb);
                dest.Add(ws);
                return;

            case ForStatement fs when fs.EmbeddedStatement is BlockStatement fb:
                fs.EmbeddedStatement = NormalizeBlock(fb);
                dest.Add(fs);
                return;

            default:
                dest.Add(stmt);
                return;
        }
    }

    private static BlockStatement NormalizeBlock(BlockStatement block)
    {
        var res = new BlockStatement();
        var normalized = new List<Statement>();
        foreach (var s in block.Statements)
            NormalizeStatementInto((Statement)s.Clone(), normalized);
        foreach (var s in normalized)
            res.Statements.Add(s);
        return res;
    }

    private static void NormalizeIfChildren(IfElseStatement ifs)
    {
        if (ifs.TrueStatement is BlockStatement tb)
        {
            var list = new List<Statement>();
            foreach (var s in tb.Statements) NormalizeStatementInto((Statement)s.Clone(), list);
            ifs.TrueStatement = WrapIfStatements(list);
        }
        if (ifs.FalseStatement is BlockStatement fb)
        {
            var list = new List<Statement>();
            foreach (var s in fb.Statements) NormalizeStatementInto((Statement)s.Clone(), list);
            ifs.FalseStatement = WrapIfStatements(list);
        }
    }

    private static bool ExtractEmbeddedAssignFromCondition(Expression cond, out AssignmentExpression assign, out Expression rewrittenCond)
    {
        assign = null!;
        rewrittenCond = cond;
        if (cond is BinaryOperatorExpression bin && bin.Left is ParenthesizedExpression { Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign } a })
        {
            assign = a.Detach();
            bin.Left = (Expression)assign.Left.Clone();
            rewrittenCond = cond;
            return true;
        }
        return false;
    }

    private sealed class TypeMemberInfo
    {
        public readonly HashSet<string> InstanceNames = new(StringComparer.Ordinal);
        public readonly HashSet<string> StaticNames = new(StringComparer.Ordinal);
        public readonly HashSet<string> NonPublicNames = new(StringComparer.Ordinal);
        public readonly HashSet<string> PureReadOnlyMethodNames = new(StringComparer.Ordinal);
        public readonly Dictionary<string, (List<string> Params, Expression Body)> PureReadOnlyMethods = new(StringComparer.Ordinal);
    }

    private static TypeMemberInfo CollectTypeMemberInfo(TypeDeclaration td, ITypeDefinition? typeDef)
    {
        var info = new TypeMemberInfo();
        foreach (var m in td.Members)
        {
            var isStatic = m.Modifiers.HasFlag(Modifiers.Static);
            var isNonPublic = !m.Modifiers.HasFlag(Modifiers.Public);
            if (m is FieldDeclaration fd)
            {
                foreach (var v in fd.Variables)
                {
                    (isStatic ? info.StaticNames : info.InstanceNames).Add(v.Name);
                    if (isNonPublic) info.NonPublicNames.Add(v.Name);
                }
            }
            else if (m is PropertyDeclaration pd)
            {
                (isStatic ? info.StaticNames : info.InstanceNames).Add(pd.Name);
                if (isNonPublic) info.NonPublicNames.Add(pd.Name);
            }
            else if (m is MethodDeclaration md && !md.Name.Contains('<'))
            {
                (isStatic ? info.StaticNames : info.InstanceNames).Add(md.Name);
                if (isNonPublic) info.NonPublicNames.Add(md.Name);
                if (md.Body is not null
                    && md.Body.Statements.Count == 1
                    && md.Body.Statements.Single() is ReturnStatement { Expression: {} retExpr }
                    && IsPureExpr(retExpr))
                {
                    info.PureReadOnlyMethodNames.Add(md.Name);
                    var pNames = md.Parameters.Select(p => p.Name).ToList();
                    var qualifiedRetStmt = QualifyDeclaringMembers(
                        new ReturnStatement((Expression)retExpr.Clone()),
                        typeDef?.FullName ?? GetTypeFullName(td),
                        info,
                        isStatic,
                        pNames.ToHashSet(StringComparer.Ordinal));
                    if (qualifiedRetStmt is ReturnStatement { Expression: not null } qRet)
                        info.PureReadOnlyMethods[md.Name] = (pNames, (Expression)qRet.Expression.Clone());
                }
            }
        }
        if (typeDef is not null)
        {
            foreach (var bm in typeDef.GetMembers(m => m.DeclaringTypeDefinition != typeDef && m.Accessibility != Accessibility.Public && m.Accessibility != Accessibility.Private))
            {
                if (bm is IField or IProperty or IMethod { IsConstructor: false })
                {
                    (bm.IsStatic ? info.StaticNames : info.InstanceNames).Add(bm.Name);
                    info.NonPublicNames.Add(bm.Name);
                }
            }
        }
        return info;
    }

    private static HashSet<string> CollectEntityLocalAndParamNames(AstNode entity)
    {
        var set = new HashSet<string>(StringComparer.Ordinal);
        AstWalk.Visit<VariableInitializer>(entity, vi => set.Add(vi.Name));
        AstWalk.Visit<SingleVariableDesignation>(entity, svd => set.Add(svd.Identifier));
        if (entity is MethodDeclaration md)
            foreach (var p in md.Parameters) set.Add(p.Name);
        else if (entity is Accessor)
            set.Add("value");
        return set;
    }

    private static Statement QualifyDeclaringMembers(Statement stmt, string typeFullName, TypeMemberInfo info, bool inStaticMethod, HashSet<string> localAndParamNames)
    {
        var clone = (Statement)stmt.Clone();
        var ids = AstWalk.Collect<IdentifierExpression>(clone);
        foreach (var id in ids)
        {
            if (localAndParamNames.Contains(id.Identifier)) continue;
            if (id.Parent is MemberReferenceExpression mr && mr.MemberName == id.Identifier && mr.Target != id)
                continue;
            if (id.Parent is MemberReferenceExpression mrTarget && mrTarget.Target == id)
            {
                // `audioQueue.Play(...)` -> `audioQueue` is the target of a MemberReferenceExpression: fall through to check!
            }
            if (!inStaticMethod && info.InstanceNames.Contains(id.Identifier))
            {
                var rep = new MemberReferenceExpression(new ThisReferenceExpression(), id.Identifier);
                foreach (var ta in id.TypeArguments.ToList()) rep.TypeArguments.Add(ta.Detach());
                if (id.Annotation<ResolveResult>() is { } rr) rep.AddAnnotation(rr);
                id.ReplaceWith(rep);
            }
            else if (info.StaticNames.Contains(id.Identifier))
            {
                var rep = new MemberReferenceExpression(new TypeReferenceExpression(ParseAstType(typeFullName)), id.Identifier);
                foreach (var ta in id.TypeArguments.ToList()) rep.TypeArguments.Add(ta.Detach());
                if (id.Annotation<ResolveResult>() is { } rr) rep.AddAnnotation(rr);
                id.ReplaceWith(rep);
            }
        }
        return clone;
    }

    private static bool UsesPrivateMember(IEnumerable<Statement> stmts, TypeMemberInfo info)
    {
        foreach (var s in stmts)
        {
            if (AstWalk.HasAny(s, n => n is MemberReferenceExpression { Target: ThisReferenceExpression or TypeReferenceExpression } mr
                && info.NonPublicNames.Contains(mr.MemberName)))
                return true;
        }
        return false;
    }

    private static List<TemplateParam> ExtractParams(MethodDeclaration md, IMethod? methodSym)
    {
        var list = new List<TemplateParam>();
        var idx = 0;
        foreach (var p in md.Parameters)
        {
            var iParam = methodSym is not null && idx < methodSym.Parameters.Count ? methodSym.Parameters[idx] : null;
            var pType = iParam?.Type;
            var typeFullName = pType?.FullName ?? p.Type?.ToString() ?? "";
            var shortName = pType?.Name ?? (p.Type is not null ? ExtractShortName(p.Type) : "");
            var isBool = pType?.IsKnownType(KnownTypeCode.Boolean) ?? p.Type is PrimitiveType { Keyword: "bool" };
            var isEnum = pType?.Kind == TypeKind.Enum;
            Dictionary<long, string>? enumNames = null;
            if (isEnum && pType?.GetDefinition() is { } enumDef)
            {
                enumNames = new Dictionary<long, string>();
                foreach (var f in enumDef.Fields)
                {
                    if (f.IsConst && f.GetConstantValue() is { } cv)
                    {
                        var val = cv switch
                        {
                            byte b => b,
                            sbyte sb => sb,
                            short s16 => s16,
                            ushort u16 => u16,
                            int i32 => i32,
                            uint u32 => (long)u32,
                            long i64 => i64,
                            _ => (long?)null,
                        };
                        if (val.HasValue) enumNames.TryAdd(val.Value, f.Name);
                    }
                }
            }
            list.Add(new TemplateParam(idx, p.Name, typeFullName, shortName, isBool, isEnum, enumNames,
                pType is { TypeArguments.Count: > 0 } ? pType.ReflectionName : null,
                isEnum && pType?.DeclaringType is not null));
            idx++;
        }
        return list;
    }

    private static string ExtractShortName(AstType t) => t switch
    {
        SimpleType st => st.Identifier,
        MemberType mt => mt.MemberName,
        PrimitiveType pt => pt.Keyword,
        _ => t.ToString(),
    };

    private static AstType ParseAstType(string fullName)
    {
        var parts = fullName.Split('.');
        AstType cur = new SimpleType(parts[0]);
        for (var i = 1; i < parts.Length; i++)
            cur = new MemberType(cur, parts[i]);
        return cur;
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

    private static string BuildSignatureKey(string name, List<TemplateParam> parameters)
    {
        if (parameters.Count == 0) return name;
        var sb = new StringBuilder(name).Append('(');
        for (var i = 0; i < parameters.Count; i++)
        {
            if (i > 0) sb.Append(',');
            sb.Append(parameters[i].TypeFullName);
        }
        return sb.Append(')').ToString();
    }

    private static bool HasControlFlow(Statement s) =>
        s is IfElseStatement or WhileStatement or DoWhileStatement or ForStatement or ForeachStatement or SwitchStatement
        || AstWalk.HasAny(s, static n => n is IfElseStatement or WhileStatement or DoWhileStatement or ForStatement or ForeachStatement or SwitchStatement);

    private static bool IsCompoundSingleStatement(Statement s) =>
        CountNodes(s) >= 8
        && AstWalk.HasAny(s, static n => n is InvocationExpression or IndexerExpression);

    private static int CountNodes(AstNode root)
    {
        var count = 1;
        AstWalk.ForEachNode(root, _ => count++);
        return count;
    }

    internal static int CountAllStatements(IEnumerable<Statement> stmts)
    {
        var c = 0;
        foreach (var s in stmts)
        {
            if (s is not BlockStatement) c++;
            AstWalk.ForEachNode(s, n =>
            {
                if (n is Statement sub and not BlockStatement) c++;
            });
        }
        return c;
    }

    private static Statement? UnwrapSingleStatement(Statement stmt) => stmt switch
    {
        BlockStatement { Statements.Count: 1 } b => b.Statements.Single(),
        BlockStatement => null,
        _ => stmt,
    };

    private static bool IsVoidAstType(AstType t) => t is PrimitiveType { Keyword: "void" };

    private static void AddPureExprTemplate(
        List<CalleeTemplate> results,
        string fullName,
        string shortName,
        IReadOnlySet<string> baseTypes,
        string name,
        bool isPropertyGetter,
        bool isStatic,
        string retFullName,
        Accessibility acc,
        IReadOnlyList<TemplateParam> parameters,
        Expression pureExpr,
        bool accessesPrivate,
        string sigKey)
    {
        results.Add(new CalleeTemplate
        {
            DeclaringTypeFullName = fullName,
            DeclaringTypeName = shortName,
            BaseTypeFullNames = baseTypes,
            Name = name,
            IsPropertyGetter = isPropertyGetter,
            IsStatic = isStatic,
            IsVoid = false,
            ReturnTypeFullName = retFullName,
            Accessibility = acc,
            Parameters = parameters,
            Statements = [],
            TotalStatements = 0,
            PureReturnExpression = pureExpr,
            FixedArgs = null,
            AccessesPrivateMembers = accessesPrivate,
            ContainsControlFlow = false,
            HasCompoundSingleStatement = false,
            IsUniquePublicZeroArgConstantSetter = false,
            Weight = CountNodes(pureExpr),
            CalleeSignatureKey = sigKey,
        });
    }

    private static Expression? TryExpandPureSameTypeCalls(Expression pureExpr, TypeMemberInfo info)
    {
        if (info.PureReadOnlyMethods.Count == 0) return null;
        var clone = (Expression)pureExpr.Clone();
        var expanded = false;
        var invs = AstWalk.Collect<InvocationExpression>(clone);
        if (clone is InvocationExpression rootInv) invs.Insert(0, rootInv);

        foreach (var inv in invs)
        {
            if (inv.Parent is null && !ReferenceEquals(inv, clone)) continue;
            if (inv.Target is not MemberReferenceExpression { Target: ThisReferenceExpression, MemberName: var mName })
                continue;
            if (!info.PureReadOnlyMethods.TryGetValue(mName, out var def))
                continue;
            if (def.Params.Count != inv.Arguments.Count)
                continue;

            var args = inv.Arguments.ToList();
            var bodyClone = (Expression)def.Body.Clone();
            for (var p = 0; p < def.Params.Count; p++)
            {
                var pName = def.Params[p];
                var arg = args[p];
                var refs = AstWalk.Collect<IdentifierExpression>(bodyClone, id => id.Identifier == pName
                    && !(id.Parent is MemberReferenceExpression mr && mr.MemberName == pName && mr.Target != id));
                if (bodyClone is IdentifierExpression rootP && rootP.Identifier == pName)
                    bodyClone = (Expression)arg.Clone();
                else
                    foreach (var r in refs) r.ReplaceWith((Expression)arg.Clone());
            }

            if (ReferenceEquals(inv, clone))
                clone = bodyClone;
            else
                inv.ReplaceWith(bodyClone);
            expanded = true;
        }
        return expanded ? clone : null;
    }

    private static (List<Statement>? Pruned, Expression? DefaultConst) TryPruneDefaultKeepParam(List<Statement> stmts, string paramName)
    {
        for (var i = 0; i < stmts.Count; i++)
        {
            if (stmts[i] is not ExpressionStatement
                {
                    Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: var lhs, Right: var rawRhs }
                })
                continue;

            if (UnparenExpr(rawRhs) is not ConditionalExpression cond)
                continue;
            if (UnparenExpr(cond.Condition) is not BinaryOperatorExpression cmp)
                continue;

            Expression? defaultConst = null;
            if (UnparenExpr(cmp.Left) is IdentifierExpression lId && lId.Identifier == paramName)
                defaultConst = UnparenExpr(cmp.Right);
            else if (UnparenExpr(cmp.Right) is IdentifierExpression rId && rId.Identifier == paramName)
                defaultConst = UnparenExpr(cmp.Left);
            if (defaultConst is null || AstWalk.HasAny(defaultConst, static n => n is InvocationExpression or AssignmentExpression))
                continue;

            var keepExpr = cmp.Operator == BinaryOperatorType.Equality ? UnparenExpr(cond.TrueExpression) : UnparenExpr(cond.FalseExpression);
            var replaceExpr = cmp.Operator == BinaryOperatorType.Equality ? UnparenExpr(cond.FalseExpression) : UnparenExpr(cond.TrueExpression);
            if (cmp.Operator is not (BinaryOperatorType.Equality or BinaryOperatorType.InEquality))
                continue;

            if (!string.Equals(UnparenExpr(lhs).ToString(), keepExpr.ToString(), StringComparison.Ordinal))
                continue;
            if (replaceExpr is not IdentifierExpression repId || repId.Identifier != paramName)
                continue;

            // Ensure `paramName` is not referenced in any other statement of `stmts`.
            var usedElsewhere = false;
            for (var j = 0; j < stmts.Count; j++)
            {
                if (j == i) continue;
                if (AstWalk.HasAny(stmts[j], n => n is IdentifierExpression id && id.Identifier == paramName
                    && !(id.Parent is MemberReferenceExpression mr && mr.MemberName == paramName && mr.Target != id)))
                {
                    usedElsewhere = true;
                    break;
                }
            }
            if (usedElsewhere || stmts.Count <= 1) continue;

            var pruned = new List<Statement>(stmts.Count - 1);
            for (var j = 0; j < stmts.Count; j++)
            {
                if (j != i) pruned.Add((Statement)stmts[j].Clone());
            }
            return (pruned, (Expression)defaultConst.Clone());
        }
        return (null, null);
    }

    public static IReadOnlyList<CalleeTemplate> MergeTemplates(
        IReadOnlyList<CalleeTemplate> preferred,
        IReadOnlyList<CalleeTemplate> fallback)
    {
        var merged = new List<CalleeTemplate>(preferred.Count + fallback.Count);
        var seen = new HashSet<string>(StringComparer.Ordinal);
        foreach (var t in preferred)
        {
            if (seen.Add(TemplateDedupKey(t)))
                merged.Add(t);
        }
        foreach (var t in fallback)
        {
            if (seen.Add(TemplateDedupKey(t)))
                merged.Add(t);
        }
        return merged;
    }

    private static string TemplateDedupKey(CalleeTemplate t)
    {
        if (t.PureReturnExpression is not null)
            return $"E|{t.DeclaringTypeFullName}|{t.CalleeSignatureKey}|{t.PureReturnExpression}";
        var fixedKey = t.FixedArgs is null
            ? ""
            : string.Join(',', t.FixedArgs.OrderBy(k => k.Key).Select(k => $"{k.Key}={k.Value}"));
        var stmtsKey = string.Join('\n', t.Statements.Select(static s => s.ToString()));
        return $"S|{t.DeclaringTypeFullName}|{t.CalleeSignatureKey}|{fixedKey}|{stmtsKey}";
    }

    [return: NotNullIfNotNull(nameof(e))]
    private static Expression? UnparenExpr(Expression? e)
    {
        while (e is ParenthesizedExpression p) e = p.Expression;
        return e;
    }

    private static Accessibility AccessibilityFromModifiers(Modifiers m) =>
        m.HasFlag(Modifiers.Public) ? Accessibility.Public
        : m.HasFlag(Modifiers.Protected | Modifiers.Internal) ? Accessibility.ProtectedOrInternal
        : m.HasFlag(Modifiers.Internal) ? Accessibility.Internal
        : m.HasFlag(Modifiers.Protected) ? Accessibility.Protected
        : Accessibility.Private;
}
