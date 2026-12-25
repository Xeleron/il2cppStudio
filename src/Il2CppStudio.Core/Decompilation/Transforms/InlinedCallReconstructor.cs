using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>Lazily provides extracted normalized AST templates for referenced same-assembly types.</summary>
public interface IInlinedCallTemplateProvider
{
    IReadOnlyList<CalleeTemplate> GetTemplatesForType(string typeFullName);
}

/// <summary>
/// Clean-room, conservative AST de-inlining pass that matches MSVC/IL2CPP-inlined managed method
/// and property getter bodies back into direct method/property calls without creating cycles,
/// invalid visibility accesses, or side-effect reordering hazards.
/// </summary>
public static class InlinedCallReconstructor
{
    private const int MaxOutliningPasses = 3;

    /// <summary>
    /// Upper bound on template-matching attempts for one caller body. Matching is quadratic in
    /// (templates x statements), and a method that inlined a whole subsystem can reference thousands of
    /// templates from the types it touches, so an unbounded sweep spends minutes per method on attempts that
    /// fail on their last statement. Attempts are spent in priority order — deepest blocks first, then
    /// templates sorted by specificity — so the cheap, high-confidence rewrites still happen and only the
    /// hopeless tail of a pathological method is skipped.
    /// </summary>
    private const int MaxMatchAttemptsPerBody = 25_000;

    /// <summary>Remaining matching attempts for one caller body; see <see cref="MaxMatchAttemptsPerBody"/>.</summary>
    private sealed class MatchBudget(int remaining)
    {
        private int _remaining = remaining;
        public bool Spend() => --_remaining >= 0;
    }

    public static bool Apply(
        SyntaxTree tree,
        IInlinedCallTemplateProvider? provider = null,
        string? declaringTypeFullName = null)
    {
        var tSetup = ExportProfiler.Start();
        var callerTypes = AstWalk.Collect<TypeDeclaration>(tree);
        if (callerTypes.Count == 0 && declaringTypeFullName is null)
            return false;

        var initialLocalTemplatesByType = new Dictionary<string, IReadOnlyList<CalleeTemplate>>(StringComparer.Ordinal);
        var referencedTypes = new HashSet<string>(StringComparer.Ordinal);
        var localTypeNames = new HashSet<string>(StringComparer.Ordinal);
        foreach (var td in callerTypes)
        {
            if (td.Name.Contains('<') || td.Name.Contains('>')) continue;
            var fullName = (td.GetSymbol() as ITypeDefinition)?.FullName ?? GetTypeFullName(td);
            localTypeNames.Add(fullName);
            referencedTypes.Add(fullName);
            var list = TemplateExtractor.ExtractFromTypes(callerTypes, fullName);
            if (list.Count > 0)
                initialLocalTemplatesByType[fullName] = list;
        }

        // Collect all referenced same-assembly type names from member accesses inside bodies.
        IModule? curModule = null;
        foreach (var td in callerTypes)
        {
            if (td.GetSymbol() is ITypeDefinition tdef)
            {
                curModule ??= tdef.ParentModule;
                referencedTypes.Add(tdef.FullName);
            }
        }
        if (curModule is null)
            curModule = (AstWalk.Collect<EntityDeclaration>(tree).FirstOrDefault()?.GetSymbol() as IMember)?.ParentModule;
        if (declaringTypeFullName is not null)
            referencedTypes.Add(declaringTypeFullName);

        AstWalk.Visit<MemberReferenceExpression>(tree, mr =>
        {
            if (mr.Annotation<ResolveResult>()?.Type is { } resolvedType)
                AddSameAssemblyType(resolvedType, curModule, referencedTypes);
            var targetType = mr.Target.Annotation<ResolveResult>()?.Type
                ?? (mr.Target is ParenthesizedExpression p ? p.Expression.Annotation<ResolveResult>()?.Type : null);
            if (targetType is not null)
                AddSameAssemblyType(targetType, curModule, referencedTypes);
        });
        AstWalk.Visit<VariableDeclarationStatement>(tree, vd =>
        {
            var t = vd.Type?.Annotation<TypeResolveResult>()?.Type ?? vd.Variables.FirstOrDefault()?.Initializer?.Annotation<ResolveResult>()?.Type;
            if (t is not null)
                AddSameAssemblyType(t, curModule, referencedTypes);
        });

        var externalTemplatesByType = new Dictionary<string, IReadOnlyList<CalleeTemplate>>(StringComparer.Ordinal);
        if (provider is not null)
        {
            var singleMemberCaller = callerTypes.Sum(static t => t.Members.Count) <= 1;
            foreach (var typeName in referencedTypes)
            {
                if (!initialLocalTemplatesByType.ContainsKey(typeName)
                    || (declaringTypeFullName == typeName && singleMemberCaller))
                {
                    var tFetch = ExportProfiler.Start();
                    var ext = provider.GetTemplatesForType(typeName);
                    ExportProfiler.RecordTemplateFetch(tFetch);
                    if (ext.Count > 0)
                        externalTemplatesByType[typeName] = ext;
                }
            }
        }

        ExportProfiler.RecordApplySetup(tSetup);
        if (initialLocalTemplatesByType.Count == 0 && externalTemplatesByType.Count == 0)
            return false;

        var anyChanged = false;
        // Outlining changes bodies and statements only; it never adds or removes entity declarations.
        var entities = AstWalk.Collect<EntityDeclaration>(tree);
        foreach (var entity in entities)
        {
            if (entity is MethodDeclaration m && m.Body is not null)
                anyChanged |= DuplicateSingleStatementGotoTails(m.Body);
        }

        const int maxTypeRounds = 3;
        for (var typeRound = 0; typeRound < maxTypeRounds; typeRound++)
        {
            var roundTemplates = new List<CalleeTemplate>();
            foreach (var typeName in referencedTypes)
            {
                if (externalTemplatesByType.TryGetValue(typeName, out var extList))
                {
                    roundTemplates.AddRange(extList);
                    continue;
                }

                var curList = typeRound == 0 && initialLocalTemplatesByType.TryGetValue(typeName, out var initFirst)
                    ? initFirst
                    : localTypeNames.Contains(typeName)
                        ? TemplateExtractor.ExtractFromTypes(callerTypes, typeName)
                        : [];
                if (initialLocalTemplatesByType.TryGetValue(typeName, out var initList))
                    roundTemplates.AddRange(TemplateExtractor.MergeTemplates(curList, initList));
                else
                    roundTemplates.AddRange(curList);
            }

            if (roundTemplates.Count == 0) break;

            // Sort longest / most specific templates first; compound expressions & cross-class private-access break ties up.
            roundTemplates.Sort(static (a, b) =>
            {
                var aCompound = a.PureReturnExpression is BinaryOperatorExpression;
                var bCompound = b.PureReturnExpression is BinaryOperatorExpression;
                var compoundCmp = bCompound.CompareTo(aCompound);
                if (compoundCmp != 0) return compoundCmp;
                var cmp = b.Weight.CompareTo(a.Weight);
                if (cmp != 0) return cmp;
                return b.AccessesPrivateMembers.CompareTo(a.AccessesPrivateMembers);
            });

            var stmtTemplates = roundTemplates.Where(static t => t.Statements.Count > 0).ToList();
            // Single-if templates are the only ones the if-tail split can match;
            // indexing them once per round keeps that sweep off every template.
            var singleIfTemplates = stmtTemplates
                .Where(static t => t.Statements.Count == 1
                    && t.Statements[0] is IfElseStatement { FalseStatement: null })
                .ToList();
            var exprTemplates = roundTemplates.Where(static t => t.PureReturnExpression is not null).ToList();
            var exprIndex = new TemplateIndex(exprTemplates);
            if (stmtTemplates.Count == 0 && exprTemplates.Count == 0)
                break;

            var roundChanged = false;
            foreach (var entity in entities)
            {
                if (entity is ConstructorDeclaration) continue;
                BlockStatement body;
                string callerMethodName;
                string callerSigKey;
                bool isPropertyGetter;
                IReadOnlyList<string> callerParamNames;
                IReadOnlyList<string> callerParamShortTypes;
                if (entity is MethodDeclaration md && md.Body is not null)
                {
                    if (md.Name.Contains('<') || md.Name.Contains('>')) continue;
                    body = md.Body;
                    callerMethodName = md.Name;
                    isPropertyGetter = false;
                    var mdSym = md.GetSymbol() as IMethod;
                    var paramList = md.Parameters.ToList();
                    callerParamNames = paramList.Select(p => p.Name).ToList();
                    var pTypes = new List<string>(paramList.Count);
                    var pShort = new List<string>(paramList.Count);
                    for (var pi = 0; pi < paramList.Count; pi++)
                    {
                        var p = paramList[pi];
                        var iParam = mdSym is not null && pi < mdSym.Parameters.Count ? mdSym.Parameters[pi] : null;
                        pTypes.Add(iParam?.Type.FullName ?? p.Type?.ToString() ?? "");
                        pShort.Add(iParam?.Type.Name ?? (p.Type is not null ? ExtractShortName(p.Type) : ""));
                    }
                    callerParamShortTypes = pShort;
                    callerSigKey = paramList.Count == 0 ? md.Name : $"{md.Name}({string.Join(',', pTypes)})";
                }
                else if (entity is Accessor acc && acc.Body is not null && acc.Parent is PropertyDeclaration prop)
                {
                    if (prop.Name.Contains('<') || prop.Setter == acc) continue;
                    body = acc.Body;
                    callerMethodName = prop.Name;
                    callerSigKey = $"{prop.Name}#get";
                    isPropertyGetter = true;
                    callerParamNames = [];
                    callerParamShortTypes = [];
                }
                else
                {
                    continue;
                }

                tSetup = ExportProfiler.Start();
                var ownerTd = entity.Ancestors.OfType<TypeDeclaration>().FirstOrDefault();
                var ownerDef = ownerTd?.GetSymbol() as ITypeDefinition
                    ?? (entity.GetSymbol() as IMember)?.DeclaringTypeDefinition
                    ?? ((entity.Parent as PropertyDeclaration)?.GetSymbol() as IMember)?.DeclaringTypeDefinition;
                var ownerFullName = ownerDef?.FullName ?? declaringTypeFullName ?? (ownerTd is not null ? GetTypeFullName(ownerTd) : "");
                var ownerShortName = ownerDef?.Name ?? ownerTd?.Name ?? ownerFullName.Split('.').Last();
                var callerInfo = new CallerContext(
                    ownerFullName,
                    ownerShortName,
                    ownerTd,
                    ownerDef,
                    callerMethodName,
                    callerSigKey,
                    isPropertyGetter,
                    callerParamShortTypes,
                    body.Statements.Count,
                    TemplateExtractor.CountAllStatements(body.Statements),
                    body.Statements.Count * 20 + CountBodyNodes(body),
                    body.Statements.Count == 1 && body.Statements.FirstOrDefault() is ReturnStatement,
                    CollectDeclaredMemberNames(ownerTd, ownerDef),
                    CollectLocalNames(body, callerParamNames));

                ExportProfiler.RecordEntitySetup(tSetup);
                var budget = new MatchBudget(MaxMatchAttemptsPerBody);
                for (var pass = 0; pass < MaxOutliningPasses; pass++)
                {
                    var passChanged = false;
                    if (exprTemplates.Count > 0)
                    {
                        var tExpr = ExportProfiler.Start();
                        passChanged |= OutlineExpressions(body, exprIndex, callerInfo, budget);
                        ExportProfiler.RecordExprOutline(tExpr);
                    }
                    if (stmtTemplates.Count > 0)
                    {
                        var tStmt = ExportProfiler.Start();
                        passChanged |= OutlineStatements(body, stmtTemplates, singleIfTemplates, callerInfo, budget);
                        ExportProfiler.RecordStmtOutline(tStmt);
                    }

                    if (!passChanged) break;
                    roundChanged = true;
                    anyChanged = true;

                    // Refresh caller counts if the caller itself shrank after outlining.
                    callerInfo.CallerStmtCount = body.Statements.Count;
                    callerInfo.CallerTotalStmtCount = TemplateExtractor.CountAllStatements(body.Statements);
                    callerInfo.CallerWeight = body.Statements.Count * 20 + CountBodyNodes(body);
                }
            }

            if (!roundChanged) break;
        }

        return anyChanged;
    }

    private sealed class CallerContext(
        string typeFullName,
        string typeShortName,
        TypeDeclaration? ownerTypeDecl,
        ITypeDefinition? ownerTypeDef,
        string methodName,
        string signatureKey,
        bool isPropertyGetter,
        IReadOnlyList<string> paramShortTypes,
        int callerStmtCount,
        int callerTotalStmtCount,
        int callerWeight,
        bool isSingleReturnBody,
        HashSet<string> ownerMemberNames,
        HashSet<string> callerLocalAndParamNames)
    {
        public string TypeFullName { get; } = typeFullName;
        public string TypeShortName { get; } = typeShortName;
        public TypeDeclaration? OwnerTypeDecl { get; } = ownerTypeDecl;
        public ITypeDefinition? OwnerTypeDef { get; } = ownerTypeDef;
        public string MethodName { get; } = methodName;
        public string SignatureKey { get; } = signatureKey;
        public bool IsPropertyGetter { get; } = isPropertyGetter;
        public IReadOnlyList<string> ParamShortTypes { get; } = paramShortTypes;
        public int CallerStmtCount { get; set; } = callerStmtCount;
        public int CallerTotalStmtCount { get; set; } = callerTotalStmtCount;
        public int CallerWeight { get; set; } = callerWeight;
        public bool IsSingleReturnBody { get; } = isSingleReturnBody;
        public HashSet<string> OwnerMemberNames { get; } = ownerMemberNames;
        public HashSet<string> CallerLocalAndParamNames { get; } = callerLocalAndParamNames;
    }

    // ------------------------------------------------------------------ expression outlining

    /// <summary>
    /// Root-shape index over expression templates. Matching every template against every
    /// expression node is quadratic and dominated export cost
    /// (profiled: the getter/reconstruct bucket was ~3/4 of export CPU). A template can
    /// only match a node whose root shape is compatible with the template's root shape
    /// (see <see cref="MatchExpr"/>): member name, invocation target name, operator, cast
    /// type, and so on. Templates whose root can match anything (a bare parameter or
    /// identifier, a named-argument wrapper, an unrecognised shape) stay in an always-list
    /// tried for every node, and the known MatchExpr look-throughs (this-member vs bare
    /// identifier, Add template vs Subtract node, lossless int cast, alias expansion,
    /// named-argument unwrap) add their extra candidate keys. Candidate order is the
    /// original template priority order, so which template wins a node never changes;
    /// only hopeless attempts are skipped (and no longer spend match budget).
    /// </summary>
    private sealed class TemplateIndex
    {
        private readonly Dictionary<string, List<(int Order, CalleeTemplate Template)>> _buckets =
            new(StringComparer.Ordinal);
        private readonly List<(int Order, CalleeTemplate Template)> _always = [];

        public List<CalleeTemplate> ChainTemplates { get; } = [];

        public TemplateIndex(List<CalleeTemplate> templates)
        {
            for (var i = 0; i < templates.Count; i++)
            {
                var tmpl = templates[i];
                if (tmpl.PureReturnExpression is BinaryOperatorExpression
                    { Operator: BinaryOperatorType.ConditionalAnd })
                    ChainTemplates.Add(tmpl);
                var key = TemplateRootKey(tmpl);
                if (key is null) _always.Add((i, tmpl));
                else
                {
                    if (!_buckets.TryGetValue(key, out var bucket))
                        _buckets[key] = bucket = [];
                    bucket.Add((i, tmpl));
                }
            }
        }

        public List<CalleeTemplate> CandidatesFor(
            Expression node, Dictionary<string, Expression> aliases)
        {
            var keys = new HashSet<string>(StringComparer.Ordinal);
            CollectNodeKeys(node, aliases, keys, depth: 0);
            var merged = new List<(int Order, CalleeTemplate Template)>(_always);
            foreach (var key in keys)
                if (_buckets.TryGetValue(key, out var bucket))
                    merged.AddRange(bucket);
            merged.Sort(static (a, b) => a.Order.CompareTo(b.Order));
            var result = new List<CalleeTemplate>(merged.Count);
            var seen = new HashSet<int>();
            foreach (var (order, tmpl) in merged)
                if (seen.Add(order))
                    result.Add(tmpl);
            return result;
        }

        private static string? TemplateRootKey(CalleeTemplate tmpl)
        {
            var expr = Unparen(tmpl.PureReturnExpression!)!;
            // A bare parameter/identifier root binds against any node shape.
            if (expr is IdentifierExpression) return null;
            return RootKey(expr);
        }

        private static string? RootKey(Expression expr) => expr switch
        {
            MemberReferenceExpression { Target: ThisReferenceExpression } m => "this-member:" + m.MemberName,
            MemberReferenceExpression m => "member:" + m.MemberName,
            InvocationExpression { Target: MemberReferenceExpression m } => "invoke:" + m.MemberName,
            InvocationExpression => "invoke:?",
            BinaryOperatorExpression b => "bin:" + b.Operator,
            UnaryOperatorExpression u => "un:" + u.Operator,
            AssignmentExpression a => "assign:" + a.Operator,
            IndexerExpression => "indexer",
            ObjectCreateExpression o => "new:" + o.Type,
            CastExpression c => "cast:" + c.Type,
            PrimitiveExpression => "prim",
            NullReferenceExpression => "null",
            ThisReferenceExpression => "this",
            TypeReferenceExpression t => "type:" + t.Type,
            _ => null,
        };

        private static void CollectNodeKeys(
            Expression node, Dictionary<string, Expression> aliases,
            HashSet<string> keys, int depth)
        {
            if (depth > 4) return;
            node = Unparen(node)!;
            if (RootKey(node) is { } key) keys.Add(key);
            switch (node)
            {
                case MemberReferenceExpression member:
                    // this.member templates also match recv.member.
                    keys.Add("this-member:" + member.MemberName);
                    break;
                case IdentifierExpression id:
                    // this.member templates also match a bare member identifier, and an
                    // aliased local matches through its aliased expression.
                    keys.Add("this-member:" + id.Identifier);
                    if (aliases.TryGetValue(id.Identifier, out var aliased))
                        CollectNodeKeys(aliased, aliases, keys, depth + 1);
                    break;
                case BinaryOperatorExpression { Operator: BinaryOperatorType.Subtract }:
                    // Add(x, const) templates match Subtract nodes with a negatable constant.
                    keys.Add("bin:" + BinaryOperatorType.Add);
                    break;
                case CastExpression { Type: PrimitiveType { Keyword: "int" } } cast:
                    // Lossless int casts are looked through on the caller side.
                    CollectNodeKeys(cast.Expression, aliases, keys, depth + 1);
                    break;
                case NamedArgumentExpression named:
                    CollectNodeKeys(named.Expression, aliases, keys, depth + 1);
                    break;
                case DirectionExpression direction:
                    CollectNodeKeys(direction.Expression, aliases, keys, depth + 1);
                    break;
            }
        }
    }


    private static bool OutlineExpressions(BlockStatement body, TemplateIndex templates, CallerContext caller, MatchBudget budget)
    {
        var baseAliases = BuildBlockAliasMap(body, caller);
        return OutlineExpressionsInBlock(body, templates, caller, baseAliases, budget);
    }

    private static bool OutlineExpressionsInBlock(
        BlockStatement block,
        TemplateIndex templates,
        CallerContext caller,
        Dictionary<string, Expression> baseAliases,
        MatchBudget budget)
    {
        var changed = false;
        var liveAliases = new Dictionary<string, Expression>(baseAliases, StringComparer.Ordinal);

        foreach (var stmt in block.Statements.ToList())
        {
            if (stmt.Parent is null) continue;

            // Outlining step A: run De Morgan / logic chain matching FIRST on expressions directly owned by `stmt`.
            changed |= OutlineChainsInStatement(stmt, templates, caller, liveAliases, budget);

            // Outlining step B: direct expression replacement on `stmt`'s expressions.
            var directChanged = OutlineDirectExprsInStatement(stmt, templates, caller, liveAliases, budget);
            if (directChanged)
            {
                changed = true;
                // Re-run chain matching in case an inner expression simplified into `GetActionKey(...)` for `GetActionKeyDown`.
                changed |= OutlineChainsInStatement(stmt, templates, caller, liveAliases, budget);
            }

            // Recurse into nested blocks/branches with scoped alias copies.
            foreach (var childBlock in CollectDirectChildBlocks(stmt))
            {
                var childBase = new Dictionary<string, Expression>(liveAliases, StringComparer.Ordinal);
                foreach (var kv in BuildBlockAliasMap(childBlock, caller))
                    childBase[kv.Key] = kv.Value;
                changed |= OutlineExpressionsInBlock(childBlock, templates, caller, childBase, budget);
            }

            // Maintain live per-statement alias map (handles reassigned temporaries like `inputManager = Singleton<InputManager>.Instance;`).
            UpdateLiveAliasesAfterStatement(stmt, liveAliases, baseAliases);
        }

        return changed;
    }

    private static bool OutlineDirectExprsInStatement(
        Statement stmt,
        TemplateIndex templates,
        CallerContext caller,
        Dictionary<string, Expression> aliases,
        MatchBudget budget)
    {
        var changed = false;
        foreach (var root in GetDirectOwnedExprRoots(stmt))
        {
            var nodes = AstWalk.Collect<Expression>(root).AsEnumerable().Reverse().ToList();
            nodes.Add(root);
            foreach (var node in nodes)
            {
                if (node.Parent is null || !AstWalk.IsAttachedTo(node, stmt)) continue;
                if (node is PrimitiveExpression or IdentifierExpression or ThisReferenceExpression or NullReferenceExpression)
                    continue;
                if (node.Parent is AssignmentExpression a && a.Left == node) continue;
                if (node.Parent is DirectionExpression) continue;
                if (node is MemberReferenceExpression member && InlinedGetterRestorer.IsWrite(member)) continue;

                var candidates = templates.CandidatesFor(node, aliases);
                ExportProfiler.CountExprNode(candidates.Count);
                foreach (var tmpl in candidates)
                {
                    if (!budget.Spend()) return changed;
                    if (IsSameCallee(tmpl, caller) || tmpl.PureReturnExpression is null) continue;
                    if (IsSingleReturnPeerOutline(tmpl, caller, node)) continue;
                    var bindings = new MatchBindings();
                    Expression? receiver = null;
                    bool receiverIsExplicitThis = false;
                    if (!MatchExpr(tmpl.PureReturnExpression, node, tmpl, caller, aliases, bindings, ref receiver, ref receiverIsExplicitThis))
                        continue;
                    if (!CheckAccessibilityAndThreshold(tmpl, caller, receiver, receiverIsExplicitThis, isExpr: true))
                        continue;
                    if (!ValidateArgumentBindings(tmpl, tmpl.PureReturnExpression, bindings, receiver))
                        continue;
                    // Outlining must not change the static type of the expression. IL2CPP inlines a whole
                    // getter chain, so a call site written against the concrete type keeps that type in its
                    // locals (e.g. `SelectButton[] buttons = FieldButton;` where `FieldButton` is declared
                    // `IButton[]`): rebuilding the outer, wider call there yields code that no longer compiles.
                    if (!HasCompatibleResultType(tmpl, node))
                        continue;

                    var rep = BuildCallOrPropertyExpr(tmpl, caller, receiver, receiverIsExplicitThis, bindings);
                    if (rep is null) continue;
                    ReplaceMatchedNode(node, rep);
                    if (!string.IsNullOrEmpty(tmpl.ReturnTypeFullName)) OutlinedType.AddOrUpdate(rep, tmpl.ReturnTypeFullName);
                    changed = true;
                    break;
                }
            }
        }
        return changed;
    }

    /// <summary>
    /// Replaces the expression a template matched, keeping an argument's name. <see cref="MatchExpr"/> looks through
    /// a <c>name:</c> wrapper (its value is what the inlined body produced), but replacing the wrapper itself would
    /// drop the parameter name and leave a named argument ahead of an unnamed one (CS8323) — the name is what makes
    /// the call legal when the callee's parameters are not in call order.
    /// </summary>
    internal sealed class OutlinedReference;

    private static void ReplaceMatchedNode(Expression node, Expression replacement)
    {
        if (node is NamedArgumentExpression named) named.Expression = replacement;
        else if (node is DirectionExpression direction)
        {
            // The getter returns a reference. Keep the caller's direction both in
            // the syntax and on the synthesized call for later ref materialization.
            replacement.AddAnnotation(new OutlinedReference());
            direction.Expression = replacement;
        }
        else node.ReplaceWith(replacement);
    }

    private static bool OutlineChainsInStatement(
        Statement stmt,
        TemplateIndex templates,
        CallerContext caller,
        Dictionary<string, Expression> aliases,
        MatchBudget budget)
    {
        var changed = false;
        foreach (var root in GetDirectOwnedExprRoots(stmt))
        {
            var bins = AstWalk.Collect<BinaryOperatorExpression>(root, static b =>
                b.Operator is BinaryOperatorType.ConditionalAnd or BinaryOperatorType.ConditionalOr).AsEnumerable().Reverse().ToList();
            if (root is BinaryOperatorExpression rb && rb.Operator is BinaryOperatorType.ConditionalAnd or BinaryOperatorType.ConditionalOr)
                bins.Add(rb);

            foreach (var bin in bins)
            {
                var curBin = bin;
                if (curBin.Parent is null || !AstWalk.IsAttachedTo(curBin, stmt)) continue;
                if (curBin.Parent is BinaryOperatorExpression parentBin && parentBin.Operator == curBin.Operator)
                    continue;

                var op = curBin.Operator;
                var chain = new List<Expression>();
                FlattenLogicChain(curBin, op, chain);
                if (chain.Count < 2) continue;

                var madeProgress = true;
                while (madeProgress && chain.Count >= 2)
                {
                    madeProgress = false;
                    for (var idx = 0; idx + 1 < chain.Count; idx++)
                    {
                        foreach (var tmpl in templates.ChainTemplates)
                        {
                            if (!budget.Spend()) return changed;
                            ExportProfiler.CountChainAttempt();
                            if (IsSameCallee(tmpl, caller) || tmpl.PureReturnExpression is not BinaryOperatorExpression tBin)
                                continue;
                            if (IsSingleReturnPeerOutline(tmpl, caller, curBin)) continue;

                            if (op == BinaryOperatorType.ConditionalAnd && tBin.Operator == BinaryOperatorType.ConditionalAnd)
                            {
                                if (TryMatchAdjacentPair(tBin.Left, tBin.Right, chain[idx], chain[idx + 1], negated: false, tmpl, caller, aliases, out var rep))
                                {
                                    ReplaceChainPair(curBin, ref chain, idx, rep);
                                    madeProgress = true;
                                    changed = true;
                                    break;
                                }
                            }
                            else if (op == BinaryOperatorType.ConditionalOr && tBin.Operator == BinaryOperatorType.ConditionalAnd)
                            {
                                // De Morgan: `!(A && B)` == `!A || !B`
                                if (TryMatchAdjacentPair(tBin.Left, tBin.Right, chain[idx], chain[idx + 1], negated: true, tmpl, caller, aliases, out var innerCall))
                                {
                                    var negRep = new UnaryOperatorExpression(UnaryOperatorType.Not, innerCall);
                                    ReplaceChainPair(curBin, ref chain, idx, negRep);
                                    madeProgress = true;
                                    changed = true;
                                    break;
                                }
                            }
                        }
                        if (madeProgress) break;
                    }
                    if (chain.Count < 2) break;
                    // Refresh chain root in case ReplaceChainPair swapped `curBin` inside its parent.
                    var attached = chain[0].Ancestors.OfType<BinaryOperatorExpression>().LastOrDefault(b => b.Operator == op && AstWalk.IsAttachedTo(b, stmt));
                    if (attached is null) break;
                    curBin = attached;
                }
            }
        }
        return changed;
    }

    private static IEnumerable<Expression> GetDirectOwnedExprRoots(Statement stmt)
    {
        switch (stmt)
        {
            case ExpressionStatement es:
                if (es.Expression is not null) yield return es.Expression;
                yield break;
            case VariableDeclarationStatement vds:
                foreach (var v in vds.Variables)
                    if (v.Initializer is not null) yield return v.Initializer;
                yield break;
            case ReturnStatement rs:
                if (rs.Expression is not null) yield return rs.Expression;
                yield break;
            case ThrowStatement ts:
                if (ts.Expression is not null) yield return ts.Expression;
                yield break;
            case IfElseStatement ifs:
                for (IfElseStatement? cur = ifs; cur is not null; cur = cur.FalseStatement as IfElseStatement)
                {
                    if (cur.Condition is not null) yield return cur.Condition;
                }
                yield break;
            case WhileStatement ws:
                if (ws.Condition is not null) yield return ws.Condition;
                yield break;
            case DoWhileStatement dws:
                if (dws.Condition is not null) yield return dws.Condition;
                yield break;
            case ForStatement fs:
                if (fs.Condition is not null) yield return fs.Condition;
                yield break;
            case SwitchStatement ss:
                if (ss.Expression is not null) yield return ss.Expression;
                yield break;
        }
    }

    private static IEnumerable<BlockStatement> CollectDirectChildBlocks(Statement stmt)
    {
        switch (stmt)
        {
            case BlockStatement b:
                yield return b;
                yield break;
            case IfElseStatement ifs:
                foreach (var cb in CollectBranchBlocks(ifs.TrueStatement)) yield return cb;
                foreach (var cb in CollectBranchBlocks(ifs.FalseStatement)) yield return cb;
                yield break;
            case WhileStatement ws:
                foreach (var cb in CollectBranchBlocks(ws.EmbeddedStatement)) yield return cb;
                yield break;
            case DoWhileStatement dws:
                foreach (var cb in CollectBranchBlocks(dws.EmbeddedStatement)) yield return cb;
                yield break;
            case ForStatement fs:
                foreach (var cb in CollectBranchBlocks(fs.EmbeddedStatement)) yield return cb;
                yield break;
            case ForeachStatement fes:
                foreach (var cb in CollectBranchBlocks(fes.EmbeddedStatement)) yield return cb;
                yield break;
            case SwitchStatement ss:
                foreach (var sec in ss.SwitchSections)
                    foreach (var s in sec.Statements)
                        foreach (var cb in CollectBranchBlocks(s)) yield return cb;
                yield break;
        }
    }

    private static IEnumerable<BlockStatement> CollectBranchBlocks(Statement s)
    {
        if (s is null) yield break;
        if (s is BlockStatement b) { yield return b; yield break; }
        if (s is IfElseStatement nestedIf)
        {
            foreach (var cb in CollectDirectChildBlocks(nestedIf)) yield return cb;
        }
    }

    private static void UpdateLiveAliasesAfterStatement(
        Statement stmt,
        Dictionary<string, Expression> liveAliases,
        Dictionary<string, Expression> baseAliases)
    {
        switch (stmt)
        {
            case VariableDeclarationStatement { Variables.Count: 1 } vds
                when vds.Variables.Single() is var v:
                InvalidateAliasesReferencing(liveAliases, v.Name);
                if (v.Initializer is not null && v.Initializer is not DefaultValueExpression
                    && !(vds.Type is ComposedType { HasRefSpecifier: true })
                    && !HasSideEffects(v.Initializer))
                {
                    liveAliases[v.Name] = ResolveThroughAliases(v.Initializer, liveAliases);
                }
                return;

            case ExpressionStatement { Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: IdentifierExpression lid, Right: var r } }:
                InvalidateAliasesReferencing(liveAliases, lid.Identifier);
                if (!HasSideEffects(r))
                    liveAliases[lid.Identifier] = ResolveThroughAliases(r, liveAliases);
                return;

            case LabelStatement:
                liveAliases.Clear();
                foreach (var kv in baseAliases) liveAliases[kv.Key] = kv.Value;
                return;

            default:
                // Invalidate aliases for any local modified anywhere inside nested statements / conditions.
                AstWalk.ForEachNode(stmt, n =>
                {
                    if (n is AssignmentExpression a && a.Left is IdentifierExpression aid)
                        InvalidateAliasesReferencing(liveAliases, aid.Identifier);
                    else if (n is DirectionExpression d && d.Expression is IdentifierExpression did)
                        InvalidateAliasesReferencing(liveAliases, did.Identifier);
                    else if (n is UnaryOperatorExpression { Operator: UnaryOperatorType.Increment or UnaryOperatorType.Decrement or UnaryOperatorType.PostIncrement or UnaryOperatorType.PostDecrement } u
                        && u.Expression is IdentifierExpression uid)
                        InvalidateAliasesReferencing(liveAliases, uid.Identifier);
                });
                return;
        }
    }

    private static void InvalidateAliasesReferencing(Dictionary<string, Expression> liveAliases, string varName)
    {
        liveAliases.Remove(varName);
        var toRemove = liveAliases
            .Where(kv => ReferencesIdentifier(kv.Value, varName))
            .Select(kv => kv.Key)
            .ToList();
        foreach (var k in toRemove) liveAliases.Remove(k);
    }

    private static bool TryMatchAdjacentPair(
        Expression tLeft,
        Expression tRight,
        Expression cLeft,
        Expression cRight,
        bool negated,
        CalleeTemplate tmpl,
        CallerContext caller,
        Dictionary<string, Expression> aliases,
        out Expression callExpr)
    {
        callExpr = null!;
        var bindings = new MatchBindings();
        Expression? receiver = null;
        var recvThis = false;

        Expression tl, tr, cl, cr;
        if (!negated)
        {
            tl = tLeft;
            tr = tRight;
            cl = Unparen(cLeft);
            cr = Unparen(cRight);
        }
        else
        {
            if (!StripNegationForDeMorgan(tLeft, cLeft, out tl, out cl)) return false;
            if (!StripNegationForDeMorgan(tRight, cRight, out tr, out cr)) return false;
        }

        if (!MatchExpr(tl, cl, tmpl, caller, aliases, bindings, ref receiver, ref recvThis))
            return false;
        if (!MatchExpr(tr, cr, tmpl, caller, aliases, bindings, ref receiver, ref recvThis))
            return false;
        if (!CheckAccessibilityAndThreshold(tmpl, caller, receiver, recvThis, isExpr: true))
            return false;
        if (!ValidateArgumentBindings(tmpl, tmpl.PureReturnExpression!, bindings, receiver))
            return false;

        var built = BuildCallOrPropertyExpr(tmpl, caller, receiver, recvThis, bindings);
        if (built is null) return false;
        callExpr = built;
        return true;
    }

    private static bool StripNegationForDeMorgan(Expression tExpr, Expression cExpr, out Expression effectiveT, out Expression effectiveC)
    {
        if (StripOuterNot(cExpr) is { } cInner)
        {
            effectiveT = tExpr;
            effectiveC = cInner;
            return true;
        }
        if (StripOuterNot(tExpr) is { } tInner)
        {
            effectiveT = tInner;
            effectiveC = Unparen(cExpr);
            return true;
        }
        effectiveT = null!;
        effectiveC = null!;
        return false;
    }

    private static void ReplaceChainPair(BinaryOperatorExpression root, ref List<Expression> chain, int pairIdx, Expression replacement)
    {
        var updated = new List<Expression>(chain.Count - 1);
        for (var i = 0; i < chain.Count; i++)
        {
            if (i == pairIdx)
            {
                updated.Add(replacement);
                i++; // skip pairIdx + 1
            }
            else
            {
                updated.Add(chain[i].Detach());
            }
        }
        var rebuilt = updated[0];
        for (var i = 1; i < updated.Count; i++)
            rebuilt = new BinaryOperatorExpression(rebuilt, root.Operator, updated[i]);
        root.ReplaceWith(rebuilt);
        chain = updated;
    }

    private static Expression? StripOuterNot(Expression e)
    {
        e = Unparen(e);
        if (e is UnaryOperatorExpression { Operator: UnaryOperatorType.Not } u)
            return Unparen(u.Expression);
        return null;
    }

    private static void FlattenLogicChain(Expression e, BinaryOperatorType op, List<Expression> dest)
    {
        while (e is ParenthesizedExpression p) e = p.Expression;
        if (e is BinaryOperatorExpression b && b.Operator == op)
        {
            FlattenLogicChain(b.Left, op, dest);
            FlattenLogicChain(b.Right, op, dest);
            return;
        }
        dest.Add(e);
    }

    // ------------------------------------------------------------------ statement-sequence outlining

    private static bool OutlineStatements(
        BlockStatement body, List<CalleeTemplate> templates,
        List<CalleeTemplate> singleIfTemplates, CallerContext caller, MatchBudget budget)
    {
        var changed = false;
        // Candidate templates for this body, computed once per call: every member
        // name in a template must occur somewhere in the body (as a member
        // reference, a bare identifier, or inside an alias definition, all of
        // which live in the body) for any run in any block to match it. This is
        // the same necessary condition FirstStatementMayMatch checks per block,
        // hoisted so the per-block sweep only walks plausible templates. Order
        // is preserved, so which template wins never changes.
        var bodyNames = new HashSet<string>(StringComparer.Ordinal);
        AstWalk.Visit<MemberReferenceExpression>(body, m => bodyNames.Add(m.MemberName));
        AstWalk.Visit<IdentifierExpression>(body, id => bodyNames.Add(id.Identifier));
        var candidates = templates
            .Where(t =>
            {
                var names = TemplateMemberNames(t);
                return names.Length == 0 || names.All(bodyNames.Contains);
            })
            .ToList();
        var singleIfCandidates = singleIfTemplates
            .Where(t =>
            {
                var names = TemplateMemberNames(t);
                return names.Length == 0 || names.All(bodyNames.Contains);
            })
            .ToList();
        // Collect deepest blocks first (bottom-up outlining).
        var blocks = new List<BlockStatement> { body };
        AstWalk.CollectInto(body, blocks);
        blocks.Reverse();

        foreach (var block in blocks)
        {
            if (!ReferenceEquals(block, body) && !AstWalk.IsAttachedTo(block, body)) continue;

            var blockProgress = true;
            while (blockProgress)
            {
                blockProgress = false;
                var stmts = block.Statements.ToList();
                var aliases = BuildEffectiveAliasesForBlock(block, body, caller);

                // First: try matching single-if trailing conjunct split (`if (A && !bullySeen) { body }` -> `if (A) { TargetBully(); }`)
                for (var i = 0; i < stmts.Count; i++)
                {
                    if (stmts[i] is IfElseStatement { FalseStatement: null } ifs
                        && TrySplitIfTailConjunctMatch(ifs, singleIfCandidates, caller, aliases, stmts, i, out var rewrittenIf))
                    {
                        ifs.ReplaceWith(rewrittenIf);
                        blockProgress = true;
                        changed = true;
                        break;
                    }
                }
                if (blockProgress) continue;

                // Second: match contiguous runs of normalized statements, trying higher-Weight templates before earlier offsets
                // so a smaller prefix helper at `i` cannot split a larger callee starting at `i + 1` (e.g., `ConfirmReset` -> `ResetToDefaults`).
                // Prefilter: a template whose first statement is an expression statement
                // mentioning member names that appear nowhere in this block cannot match
                // any run in it (member names are matched literally); skipping it here
                // keeps the quadratic sweep off hopeless templates without changing which
                // template wins. All other first-statement shapes are always tried.
                var blockMemberNames = new HashSet<string>(StringComparer.Ordinal);
                foreach (var stmt in stmts)
                {
                    AstWalk.Visit<MemberReferenceExpression>(stmt, m => blockMemberNames.Add(m.MemberName));
                    AstWalk.Visit<IdentifierExpression>(stmt, id => blockMemberNames.Add(id.Identifier));
                }
                // A template member can also match through an aliased local whose
                // defining expression lives in an outer block.
                foreach (var aliased in aliases.Values)
                {
                    AstWalk.Visit<MemberReferenceExpression>(aliased, m => blockMemberNames.Add(m.MemberName));
                    AstWalk.Visit<IdentifierExpression>(aliased, id => blockMemberNames.Add(id.Identifier));
                }
                var blockRootNames = new HashSet<string>(StringComparer.Ordinal);
                var blockKinds = new HashSet<Type>();
                foreach (var stmt in stmts)
                {
                    blockKinds.Add(stmt.GetType());
                    if (stmt is ExpressionStatement { Expression: { } rootExpr }
                        && StatementRootName(rootExpr) is { } rootName)
                        blockRootNames.Add(rootName);
                    // Embedded assignments normalize into a leading expression
                    // statement (`T v = (lhs = rhs);`, `if ((x = rhs) op k)`).
                    if (stmt is VariableDeclarationStatement decl)
                        foreach (var variable in decl.Variables)
                            if (variable.Initializer is { } init
                                && StatementRootName(init) is { } declRoot)
                                blockRootNames.Add(declRoot);
                    if (stmt is IfElseStatement { Condition: { } condition }
                        && StatementRootName(condition) is { } condRoot)
                        blockRootNames.Add(condRoot);
                }
                foreach (var tmpl in candidates.Where(t =>
                             t.Statements.Count <= stmts.Count
                             && FirstStatementMayMatch(t, blockMemberNames, blockRootNames, blockKinds)))
                {
                    if (IsSameCallee(tmpl, caller) || tmpl.Statements.Count == 0) continue;

                    for (var i = 0; i < stmts.Count; i++)
                    {
                        if (!budget.Spend()) return changed;
                        ExportProfiler.CountStmtAttempt();
                        if (TryMatchStatementRun(block, stmts, i, tmpl, caller, aliases, out var endIdx, out var callStmt, out var preservedDecls))
                        {
                            foreach (var decl in preservedDecls)
                                block.Statements.InsertBefore(stmts[i], decl);
                            block.Statements.InsertBefore(stmts[i], callStmt);
                            for (var r = i; r <= endIdx; r++)
                                stmts[r].Remove();
                            blockProgress = true;
                            changed = true;
                            break;
                        }
                    }
                    if (blockProgress) break;
                }
            }
        }
        return changed;
    }


    private static readonly System.Runtime.CompilerServices.ConditionalWeakTable<CalleeTemplate, string[]>
        FirstStatementNames = new();

    private static readonly System.Runtime.CompilerServices.ConditionalWeakTable<CalleeTemplate, string[]>
        AllStatementNames = new();

    /// <summary>Every member name mentioned anywhere in the template body.</summary>
    private static string[] TemplateMemberNames(CalleeTemplate tmpl) =>
        AllStatementNames.GetValue(tmpl, static t =>
        {
            var names = new HashSet<string>(StringComparer.Ordinal);
            foreach (var stmt in t.Statements)
                AstWalk.Visit<MemberReferenceExpression>(stmt, m => names.Add(m.MemberName));
            return names.ToArray();
        });

    /// <summary>Conservative statement-template prefilter; see OutlineStatements.</summary>
    private static bool FirstStatementMayMatch(
        CalleeTemplate tmpl, HashSet<string> blockMemberNames,
        HashSet<string> blockRootNames, HashSet<Type> blockKinds)
    {
        if (tmpl.Statements.Count == 0) return false;
        var first = tmpl.Statements[0];
        if (first is not ExpressionStatement { Expression: { } expr })
        {
            // Declaration-first templates match through hoisted/alias skipping;
            // other kinds must literally occur in the block (the if-tail split is
            // tried separately over the unfiltered template list). Either way the
            // whole-template member names must occur in the block.
            if (first is not VariableDeclarationStatement && !blockKinds.Contains(first.GetType()))
                return false;
            var declNames = TemplateMemberNames(tmpl);
            return declNames.Length == 0 || declNames.All(blockMemberNames.Contains);
        }
        // The run's first expression statement root name must occur as some
        // statement root in the block (or as the swap partner's root).
        if (StatementRootName(expr) is { } rootName && !blockRootNames.Contains(rootName))
        {
            var swapRoot = tmpl.Statements.Count > 1
                && tmpl.Statements[1] is ExpressionStatement { Expression: { } second }
                ? StatementRootName(second) : null;
            if (swapRoot is null || !blockRootNames.Contains(swapRoot))
                return false;
        }
        // No member names (parameter/identifier arithmetic): always try. Otherwise
        // every member name in the whole template must occur in the block (as a
        // member reference or a bare identifier for this-members, or through an
        // alias): MatchExpr compares member names literally and every template
        // statement must match a caller statement in this block, so a missing
        // name anywhere in the template is a proof the run cannot match here.
        var names = TemplateMemberNames(tmpl);
        return names.Length == 0 || names.All(blockMemberNames.Contains);
    }

    private static bool TrySplitIfTailConjunctMatch(
        IfElseStatement callerIf,
        List<CalleeTemplate> templates,
        CallerContext caller,
        Dictionary<string, Expression> aliases,
        List<Statement> stmts,
        int stmtIdx,
        out Statement rewrittenIf)
    {
        rewrittenIf = null!;
        var condRoot = Unparen(callerIf.Condition);
        if (condRoot is not BinaryOperatorExpression { Operator: BinaryOperatorType.ConditionalAnd or BinaryOperatorType.BitwiseAnd } topBin)
            return false;

        Expression prefixCond;
        Expression tailCond;
        if (topBin.Operator == BinaryOperatorType.ConditionalAnd)
        {
            var conjuncts = new List<Expression>();
            FlattenLogicChain(topBin, BinaryOperatorType.ConditionalAnd, conjuncts);
            if (conjuncts.Count < 2) return false;
            tailCond = Unparen(conjuncts[^1]);
            if (HasSideEffects(tailCond)) return false;
            prefixCond = Unparen(conjuncts[0]).Clone();
            for (var c = 1; c < conjuncts.Count - 1; c++)
                prefixCond = new BinaryOperatorExpression(prefixCond, BinaryOperatorType.ConditionalAnd, Unparen(conjuncts[c]).Clone());
        }
        else
        {
            prefixCond = Unparen(topBin.Left).Clone();
            tailCond = Unparen(topBin.Right);
            if (HasSideEffects(tailCond))
                return false;
        }
        var synthIf = new IfElseStatement(tailCond.Clone(), (Statement)callerIf.TrueStatement.Clone());

        var synthNames = new HashSet<string>(StringComparer.Ordinal);
        AstWalk.Visit<MemberReferenceExpression>(synthIf, m => synthNames.Add(m.MemberName));
        AstWalk.Visit<IdentifierExpression>(synthIf, id => synthNames.Add(id.Identifier));
        foreach (var aliased in aliases.Values)
        {
            AstWalk.Visit<MemberReferenceExpression>(aliased, m => synthNames.Add(m.MemberName));
            AstWalk.Visit<IdentifierExpression>(aliased, id => synthNames.Add(id.Identifier));
        }
        foreach (var tmpl in templates)
        {
            if (IsSameCallee(tmpl, caller) || tmpl.Statements.Count != 1) continue;
            if (tmpl.Statements[0] is not IfElseStatement { FalseStatement: null }) continue;
            var tmplNames = TemplateMemberNames(tmpl);
            if (tmplNames.Length > 0 && !tmplNames.All(synthNames.Contains)) continue;

            var bindings = new MatchBindings();
            Expression? receiver = null;
            var recvThis = false;
            var tempAliases = new Dictionary<string, Expression>(aliases, StringComparer.Ordinal);
            var ctx = new MatchContext(tmpl, caller, tempAliases, bindings, stmts, stmtIdx, stmtIdx);
            if (!MatchStatement(tmpl.Statements[0], synthIf, ctx, ref receiver, ref recvThis))
                continue;
            if (!CheckAccessibilityAndThreshold(tmpl, caller, receiver, recvThis, isExpr: false))
                continue;
            if (!ValidateStatementArgBindings(tmpl, bindings, receiver))
                continue;

            var callStmt = BuildCallStatement(tmpl, caller, receiver, recvThis, bindings);
            if (callStmt is null) continue;

            rewrittenIf = new IfElseStatement(prefixCond, new BlockStatement { Statements = { callStmt } });
            return true;
        }
        return false;
    }


    /// <summary>
    /// Cheap first-statement reject for statement runs, before any alias/binding
    /// allocation: statement kinds must be compatible (allowing the known
    /// normalizations: hoisted/alias declarations, embedded-assign if-split), and
    /// expression-statement root member names must agree (allowing the adjacent
    /// field-assign swap). Anything unrecognised is always tried.
    /// </summary>
    private static bool FirstRunMayMatch(
        IReadOnlyList<Statement> tStmts, List<Statement> stmts, int startIdx)
    {
        var t0 = tStmts[0];
        var c0 = stmts[startIdx];
        // Hoisted default declarations and alias declarations are skipped inside a run.
        if (c0 is VariableDeclarationStatement) return true;
        if (t0 is VariableDeclarationStatement) return true;
        if (t0.GetType() != c0.GetType())
        {
            // Embedded-assign normalization: caller if-statement splits into two
            // statements matching the template's first two.
            if (c0 is IfElseStatement && tStmts.Count > 1) return true;
            return false;
        }
        if (t0 is ExpressionStatement { Expression: { } tExpr }
            && c0 is ExpressionStatement { Expression: { } cExpr })
        {
            var tRoot = StatementRootName(tExpr);
            var cRoot = StatementRootName(cExpr);
            if (tRoot is null || cRoot is null || tRoot == cRoot) return true;
            // Adjacent independent field-assign swap.
            if (tStmts.Count > 1 && startIdx + 1 < stmts.Count
                && tStmts[1] is ExpressionStatement { Expression: { } t1Expr }
                && stmts[startIdx + 1] is ExpressionStatement { Expression: { } c1Expr })
                return StatementRootName(t1Expr) == cRoot && StatementRootName(c1Expr) == tRoot;
            return false;
        }
        return true;
    }

    private static string? StatementRootName(Expression expr) => Unparen(expr) switch
    {
        InvocationExpression { Target: MemberReferenceExpression m } => m.MemberName,
        AssignmentExpression { Left: MemberReferenceExpression m } => m.MemberName,
        AssignmentExpression { Left: IdentifierExpression id } => id.Identifier,
        MemberReferenceExpression m => m.MemberName,
        UnaryOperatorExpression u => StatementRootName(u.Expression),
        _ => null,
    };

    private static bool TryMatchStatementRun(
        BlockStatement block,
        List<Statement> stmts,
        int startIdx,
        CalleeTemplate tmpl,
        CallerContext caller,
        Dictionary<string, Expression> baseAliases,
        out int endIdx,
        out Statement callStmt,
        out List<VariableDeclarationStatement> preservedDecls)
    {
        endIdx = -1;
        callStmt = null!;
        preservedDecls = [];

        var tStmts = tmpl.Statements;
        if (startIdx + tStmts.Count > stmts.Count) return false;
        if (!FirstRunMayMatch(tStmts, stmts, startIdx)) return false;

        var bindings = new MatchBindings();
        var tempAliases = new Dictionary<string, Expression>(baseAliases, StringComparer.Ordinal);
        Expression? receiver = null;
        var recvThis = false;

        var cIdx = startIdx;
        var tIdx = 0;
        var skippedAliases = new List<(string LocalName, int StmtIdx)>();
        var candidatePreservedDecls = new List<VariableDeclarationStatement>();
        var hoistedMatchedLocals = new HashSet<string>(StringComparer.Ordinal);

        while (tIdx < tStmts.Count)
        {
            if (cIdx >= stmts.Count) return false;

            // Skip hoisted `T v = default(T);` or uninitialized `T v;` declarations encountered inside the run cleanly (preserve if used after the run).
            // A hoisted `T v;` / `T v = default(T);` at the start of a run is not part of the callee: ILSpy lifts locals
            // to the caller's body. It must stay out of the removed range whenever something after the run reads it,
            // even when the template's own first statement is a declaration (the callee's local of the same shape).
            if (stmts[cIdx] is VariableDeclarationStatement { Variables.Count: 1 } defaultDecl
                && defaultDecl.Variables.Single() is { Initializer: DefaultValueExpression } or { Initializer: null })
            {
                candidatePreservedDecls.Add(defaultDecl);
                cIdx++;
                continue;
            }

            // Allow skipping harmless single-use alias declarations or single-use dead spill assignments inside a run,
            // as long as the assigned variable isn't read after the run.
            if (TryConsumeInRunAlias(stmts, block, cIdx, tempAliases, caller, out var aliasLocal, out var aliasRhs))
            {
                // First try matching directly WITHOUT skipping (e.g. if the template itself declares a local like `AudioClip audioClip = audioQueue[i]`).
                var probeBindings = bindings.Clone();
                var probeReceiver = receiver;
                var probeRecvThis = recvThis;
                var probeCtx = new MatchContext(tmpl, caller, new Dictionary<string, Expression>(tempAliases, StringComparer.Ordinal), probeBindings, stmts, startIdx, cIdx, hoistedMatchedLocals);
                if (!MatchStatement(tStmts[tIdx], stmts[cIdx], probeCtx, ref probeReceiver, ref probeRecvThis))
                {
                    tempAliases[aliasLocal] = aliasRhs;
                    skippedAliases.Add((aliasLocal, cIdx));
                    cIdx++;
                    continue;
                }
            }

            // Try 2-statement adjacent independent field assignment swap (`a.f1 = e1; a.f2 = e2;` <-> `a.f2 = e2; a.f1 = e1;`).
            if (tIdx + 1 < tStmts.Count && cIdx + 1 < stmts.Count
                && AreSwappableFieldAssigns(tStmts[tIdx], tStmts[tIdx + 1])
                && AreSwappableFieldAssigns(stmts[cIdx], stmts[cIdx + 1]))
            {
                var swapBindings = bindings.Clone();
                var swapReceiver = receiver;
                var swapRecvThis = recvThis;
                var swapCtx = new MatchContext(tmpl, caller, new Dictionary<string, Expression>(tempAliases, StringComparer.Ordinal), swapBindings, stmts, startIdx, cIdx + 1, hoistedMatchedLocals);
                if (MatchStatement(tStmts[tIdx], stmts[cIdx + 1], swapCtx, ref swapReceiver, ref swapRecvThis)
                    && MatchStatement(tStmts[tIdx + 1], stmts[cIdx], swapCtx, ref swapReceiver, ref swapRecvThis))
                {
                    bindings = swapBindings;
                    receiver = swapReceiver;
                    recvThis = swapRecvThis;
                    tIdx += 2;
                    cIdx += 2;
                    continue;
                }
            }

            // Try normalized embedded-assign condition split (`if ((x = rhs) op k)` -> `x = rhs; if (x op k)`).
            if (stmts[cIdx] is IfElseStatement callerIf && tIdx + 1 < tStmts.Count)
            {
                var norm = new List<Statement>();
                TemplateExtractor.NormalizeStatementInto((Statement)callerIf.Clone(), norm);
                if (norm.Count == 2)
                {
                    var normBindings = bindings.Clone();
                    var normReceiver = receiver;
                    var normRecvThis = recvThis;
                    var normCtx = new MatchContext(tmpl, caller, new Dictionary<string, Expression>(tempAliases, StringComparer.Ordinal), normBindings, stmts, startIdx, cIdx, hoistedMatchedLocals);
                    if (MatchStatement(tStmts[tIdx], norm[0], normCtx, ref normReceiver, ref normRecvThis)
                        && MatchStatement(tStmts[tIdx + 1], norm[1], normCtx, ref normReceiver, ref normRecvThis))
                    {
                        bindings = normBindings;
                        receiver = normReceiver;
                        recvThis = normRecvThis;
                        tIdx += 2;
                        cIdx++;
                        continue;
                    }
                }
            }

            // Handle `T v = (lhs = rhs);` where caller aliases an embedded assignment (`float num = (baldiScript.baldiAnger = value + ...)`).
            if (stmts[cIdx] is VariableDeclarationStatement { Variables.Count: 1 } embeddedVd
                && embeddedVd.Variables.Single() is { Initializer: {} rawInit } embeddedVar
                && Unparen(rawInit) is AssignmentExpression { Operator: AssignmentOperatorType.Assign } embeddedAssign)
            {
                var embBindings = bindings.Clone();
                var embReceiver = receiver;
                var embRecvThis = recvThis;
                var embCtx = new MatchContext(tmpl, caller, new Dictionary<string, Expression>(tempAliases, StringComparer.Ordinal), embBindings, stmts, startIdx, cIdx, hoistedMatchedLocals);
                if (MatchStatement(tStmts[tIdx], new ExpressionStatement((Expression)embeddedAssign.Clone()), embCtx, ref embReceiver, ref embRecvThis))
                {
                    bindings = embBindings;
                    receiver = embReceiver;
                    recvThis = embRecvThis;
                    tempAliases[embeddedVar.Name] = ResolveThroughAliases(embeddedAssign.Left, tempAliases);
                    skippedAliases.Add((embeddedVar.Name, cIdx));
                    tIdx++;
                    cIdx++;
                    continue;
                }
            }

            // Normal 1:1 statement match (including single-stmt normalized `T x = (a = b);`).
            var matchCtx = new MatchContext(tmpl, caller, tempAliases, bindings, stmts, startIdx, cIdx, hoistedMatchedLocals);
            if (!MatchStatement(tStmts[tIdx], stmts[cIdx], matchCtx, ref receiver, ref recvThis))
            {
                if (stmts[cIdx] is VariableDeclarationStatement)
                {
                    var norm = new List<Statement>();
                    TemplateExtractor.NormalizeStatementInto((Statement)stmts[cIdx].Clone(), norm);
                    if (norm.Count == 2 && tIdx + 1 < tStmts.Count)
                    {
                        var normBindings = bindings.Clone();
                        var normReceiver = receiver;
                        var normRecvThis = recvThis;
                        var normCtx = new MatchContext(tmpl, caller, new Dictionary<string, Expression>(tempAliases, StringComparer.Ordinal), normBindings, stmts, startIdx, cIdx, hoistedMatchedLocals);
                        if (MatchStatement(tStmts[tIdx], norm[0], normCtx, ref normReceiver, ref normRecvThis)
                            && MatchStatement(tStmts[tIdx + 1], norm[1], normCtx, ref normReceiver, ref normRecvThis))
                        {
                            bindings = normBindings;
                            receiver = normReceiver;
                            recvThis = normRecvThis;
                            tIdx += 2;
                            cIdx++;
                            continue;
                        }
                    }
                }
                return false;
            }

            tIdx++;
            cIdx++;
        }

        var lastIdx = cIdx - 1;
        // Verify no skipped local assignment inside the matched run is read anywhere after `lastIdx` in `block` without overwrite,
        // nor referenced un-inlined in the captured call receiver or arguments.
        foreach (var (aliasName, _) in skippedAliases)
        {
            if (HasReadAfter(stmts, lastIdx + 1, aliasName))
                return false;
            if (receiver is not null && ReferencesIdentifier(receiver, aliasName))
                return false;
            foreach (var arg in bindings.Args.Values)
            {
                if (ReferencesIdentifier(arg, aliasName))
                    return false;
            }
        }
        foreach (var hoistedName in hoistedMatchedLocals)
        {
            if (HasReadAfter(stmts, lastIdx + 1, hoistedName))
                return false;
        }

        // A caller declaration consumed by the run is the only declaration of that name in this scope. The IL2CPP
        // compiler allocates the inlined callee's locals in the caller's frame and later callers reuse those slots,
        // so a statement after the run can still name the local (read or written). Outlining would delete its
        // declaration and leave a use of an undeclared name behind (CS0103), so the inlined body is kept instead.
        for (var k = startIdx; k <= lastIdx; k++)
        {
            if (stmts[k] is not VariableDeclarationStatement { Variables.Count: 1 } consumed) continue;
            if (candidatePreservedDecls.Contains(consumed)) continue;
            var consumedName = consumed.Variables.Single().Name;
            if (hoistedMatchedLocals.Contains(consumedName)) continue;
            for (var u = lastIdx + 1; u < stmts.Count; u++)
            {
                if (AstWalk.HasAny(stmts[u], n => n is IdentifierExpression id && id.Identifier == consumedName
                    && !(id.Parent is MemberReferenceExpression mr && mr.MemberName == consumedName && mr.Target != id)))
                    return false;
            }
        }

        if (!CheckAccessibilityAndThreshold(tmpl, caller, receiver, recvThis, isExpr: false))
            return false;
        if (!ValidateStatementArgBindings(tmpl, bindings, receiver))
            return false;

        var built = BuildCallStatement(tmpl, caller, receiver, recvThis, bindings);
        if (built is null) return false;

        foreach (var pd in candidatePreservedDecls)
        {
            var pName = pd.Variables.Single().Name;
            var usedAfter = false;
            for (var k = lastIdx + 1; k < stmts.Count; k++)
            {
                if (AstWalk.HasAny(stmts[k], n => n is IdentifierExpression id && id.Identifier == pName
                    && !(id.Parent is MemberReferenceExpression mr && mr.MemberName == pName && mr.Target != id)))
                {
                    usedAfter = true;
                    break;
                }
            }
            if (usedAfter)
                preservedDecls.Add((VariableDeclarationStatement)pd.Clone());
        }

        endIdx = lastIdx;
        callStmt = built;
        return true;
    }

    private static bool TryConsumeInRunAlias(
        List<Statement> stmts,
        BlockStatement block,
        int idx,
        Dictionary<string, Expression> tempAliases,
        CallerContext caller,
        out string localName,
        out Expression rhs)
    {
        localName = "";
        rhs = null!;

        if (stmts[idx] is VariableDeclarationStatement { Variables.Count: 1 } vds
            && vds.Variables.Single() is { Initializer: {} init } v
            && !HasSideEffects(init)
            && !(vds.Type is ComposedType { HasRefSpecifier: true }))
        {
            localName = v.Name;
            rhs = ResolveThroughAliases(init, tempAliases);
            return caller.CallerLocalAndParamNames.Contains(localName) || !caller.OwnerMemberNames.Contains(localName);
        }

        if (stmts[idx] is ExpressionStatement
            {
                Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: IdentifierExpression lhs, Right: var r }
            }
            && caller.CallerLocalAndParamNames.Contains(lhs.Identifier)
            && !HasSideEffects(r)
            && !(r is IdentifierExpression rid0 && rid0.Identifier == lhs.Identifier)
            && !AstWalk.HasAny(r, n => n is IdentifierExpression rid && rid.Identifier == lhs.Identifier))
        {
            localName = lhs.Identifier;
            rhs = ResolveThroughAliases(r, tempAliases);
            return true;
        }
        return false;
    }

    private static Expression ResolveThroughAliases(Expression expr, Dictionary<string, Expression> aliases)
    {
        var cur = expr;
        var depth = 0;
        while (depth++ < 6 && Unparen(cur) is IdentifierExpression id && aliases.TryGetValue(id.Identifier, out var aliased))
            cur = aliased;
        return cur;
    }

    private static bool AreSwappableFieldAssigns(Statement s1, Statement s2)
    {
        if (s1 is not ExpressionStatement { Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: var l1, Right: var r1 } })
            return false;
        if (s2 is not ExpressionStatement { Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: var l2, Right: var r2 } })
            return false;
        if (!IsSimpleFieldTarget(l1) || !IsSimpleFieldTarget(l2)) return false;
        if (HasSideEffects(r1) || HasSideEffects(r2)) return false;
        var f1 = l1 is MemberReferenceExpression m1 ? m1.MemberName : ((IdentifierExpression)l1).Identifier;
        var f2 = l2 is MemberReferenceExpression m2 ? m2.MemberName : ((IdentifierExpression)l2).Identifier;
        return !string.Equals(f1, f2, StringComparison.Ordinal);
    }

    private static bool IsSimpleFieldTarget(Expression e) =>
        e is IdentifierExpression or MemberReferenceExpression;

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

    // ------------------------------------------------------------------ soundness & guards

    private static bool CheckAccessibilityAndThreshold(
        CalleeTemplate tmpl,
        CallerContext caller,
        Expression? receiver,
        bool recvThis,
        bool isExpr)
    {
        var isSameType = IsCallerSameType(tmpl, caller);
        var isDerived = IsCallerSameOrDerivedOf(tmpl, caller);

        var accessible = tmpl.Accessibility switch
        {
            Accessibility.Public or Accessibility.Internal or Accessibility.ProtectedOrInternal => true,
            Accessibility.Protected => isDerived,
            Accessibility.Private => isSameType,
            _ => isSameType,
        };
        if (!accessible) return false;

        if (!tmpl.IsStatic && receiver is null && !recvThis)
            return false;


        // Same-type cycle guard & minimum-weight threshold.
        if (isSameType && (recvThis || receiver is ThisReferenceExpression))
        {
            if (caller.CallerTotalStmtCount > 0 && !isExpr)
            {
                // Allow outlining ONLY when strictly smaller than the caller body (prevents mutual/self rewriting).
                if (tmpl.TotalStatements > caller.CallerTotalStmtCount) return false;
                if (tmpl.TotalStatements == caller.CallerTotalStmtCount && tmpl.Weight >= caller.CallerWeight)
                    return false;
            }

            if (isExpr)
                return tmpl.PureReturnExpression is not MemberReferenceExpression { Target: ThisReferenceExpression };

            // For same-class (`this`) statement calls, require >= 2 statements, control-flow stmt, or non-trivial compound 0-arg helper (`UpdateItemName()`).
            return tmpl.Statements.Count >= 2 || tmpl.ContainsControlFlow || (tmpl.Parameters.Count == 0 && tmpl.HasCompoundSingleStatement);
        }

        // Cross-class thresholds:
        if (isExpr)
            return tmpl.AccessesPrivateMembers || tmpl.Weight >= 6;

        if (tmpl.Statements.Count >= 2 || tmpl.ContainsControlFlow)
            return true;

        return tmpl.AccessesPrivateMembers || tmpl.IsUniquePublicZeroArgConstantSetter;
    }

    private static bool ValidateStatementArgBindings(CalleeTemplate tmpl, MatchBindings bindings, Expression? receiver)
    {
        if (ReferencesBoundTemplateLocal(receiver, bindings)) return false;
        if (tmpl.Parameters.Count == 0) return true;
        foreach (var p in tmpl.Parameters)
        {
            if (tmpl.FixedArgs is not null && tmpl.FixedArgs.ContainsKey(p.Index))
                continue;
            if (!bindings.Args.TryGetValue(p.Index, out var boundExpr))
                return false;

            if (ReferencesBoundTemplateLocal(boundExpr, bindings))
                return false;

            if (HasSideEffects(boundExpr))
            {
                var count = CountTemplateParamUses(tmpl.Statements, p.Name);
                if (count != 1) return false;
                if (!IsFirstSideEffectInStatements(tmpl.Statements, p.Name)) return false;
            }
        }
        return true;
    }

    private static bool ValidateArgumentBindings(CalleeTemplate tmpl, Expression bodyExpr, MatchBindings bindings, Expression? receiver)
    {
        if (ReferencesBoundTemplateLocal(receiver, bindings)) return false;
        foreach (var p in tmpl.Parameters)
        {
            if (!bindings.Args.TryGetValue(p.Index, out var boundExpr))
                return false;
            if (ReferencesBoundTemplateLocal(boundExpr, bindings))
                return false;
            if (HasSideEffects(boundExpr) && CountIdentifierOccurrences(bodyExpr, p.Name) != 1)
                return false;
        }
        return true;
    }

    private static bool ReferencesBoundTemplateLocal(Expression? expr, MatchBindings bindings) =>
        expr is not null && bindings.LocalRenames.Values.Any(name => ReferencesIdentifier(expr, name));

    private static int CountTemplateParamUses(IReadOnlyList<Statement> stmts, string paramName)
    {
        var count = 0;
        foreach (var s in stmts) count += CountIdentifierOccurrences(s, paramName);
        return count;
    }

    private static int CountIdentifierOccurrences(AstNode root, string name)
    {
        var c = 0;
        if (root is IdentifierExpression rootId && rootId.Identifier == name)
            c++;
        AstWalk.Visit<IdentifierExpression>(root, id =>
        {
            if (id.Identifier == name && !(id.Parent is MemberReferenceExpression mr && mr.MemberName == name && mr.Target != id))
                c++;
        });
        return c;
    }

    private static bool IsFirstSideEffectInStatements(IReadOnlyList<Statement> stmts, string paramName)
    {
        var sawEarlierEffect = false;
        foreach (var s in stmts)
        {
            var stack = new Stack<AstNode>();
            stack.Push(s);
            while (stack.Count > 0)
            {
                var n = stack.Pop();
                if (n is IdentifierExpression id && id.Identifier == paramName
                    && !(id.Parent is MemberReferenceExpression mr && mr.MemberName == paramName && mr.Target != id))
                    return !sawEarlierEffect;
                if (n is AssignmentExpression or InvocationExpression or ObjectCreateExpression
                    || n is UnaryOperatorExpression { Operator: UnaryOperatorType.Increment or UnaryOperatorType.Decrement or UnaryOperatorType.PostIncrement or UnaryOperatorType.PostDecrement })
                    sawEarlierEffect = true;
                var ch = n.LastChild;
                while (ch is not null) { stack.Push(ch); ch = ch.PrevSibling; }
            }
        }
        return !sawEarlierEffect;
    }

    private static Statement? BuildCallStatement(
        CalleeTemplate tmpl,
        CallerContext caller,
        Expression? receiver,
        bool recvThis,
        MatchBindings bindings)
    {
        var expr = BuildCallOrPropertyExpr(tmpl, caller, receiver, recvThis, bindings);
        return expr is null ? null : new ExpressionStatement(expr);
    }

    /// <summary>
    /// True when replacing <paramref name="node"/> with a call to <paramref name="tmpl"/> keeps its static type,
    /// or when either type cannot be determined from the tree.
    /// </summary>
    private static bool HasCompatibleResultType(CalleeTemplate tmpl, Expression node)
    {
        var returnType = tmpl.ReturnTypeFullName;
        if (string.IsNullOrEmpty(returnType) || tmpl.IsVoid) return true;
        // A numeric cast may be the only conversion consumed by the caller.
        // A template whose declared return widens that cast cannot replace it.
        if (Unparen(node) is CastExpression cast && ExpressionTypeFullName(cast) is null
            && tmpl.PureReturnExpression is CastExpression)
            return false;
        var nodeType = ExpressionTypeFullName(node);
        if (node.Parent is ReturnStatement { Parent.Parent: MethodDeclaration method }
            && method.GetSymbol() is IMethod { ReturnType: { } expected }
            && expected.IsReferenceType == false && expected.Kind != TypeKind.TypeParameter
            && expected.FullName != returnType)
            return false;
        return nodeType is null || string.Equals(nodeType, returnType, StringComparison.Ordinal);
    }

    /// <summary>
    /// Static type of an expression for the purposes of <see cref="HasCompatibleResultType"/>: the type recorded when
    /// this same expression was outlined by an earlier pass, else whatever the decompiler's symbols know.
    /// </summary>
    private static string? ExpressionTypeFullName(Expression expr)
    {
        if (OutlinedType.TryGetValue(expr, out var recorded)) return recorded;
        try
        {
            if (expr is CastExpression cast)
                return cast.Type.Annotation<TypeResolveResult>()?.Type.FullName
                    ?? cast.Annotation<ConversionResolveResult>()?.Type.FullName;
            // A member access whose own symbol is missing (the decompiler does not resolve every cross-type
            // access) can still be typed through its receiver's symbol.
            if (expr is MemberReferenceExpression mre)
            {
                var receiverType = mre.Target.GetSymbol() switch
                {
                    IType type => type,
                    IMember { ReturnType: { } rt } => rt,
                    IVariable { Type: { } vt } => vt,
                    _ => mre.Target.Annotation<TypeResolveResult>()?.Type,
                };
                if (receiverType is not null
                    && receiverType.GetMembers(m => m.Name == mre.MemberName).FirstOrDefault() is { } member)
                    return member.ReturnType.FullName;
                if (mre.Target is IdentifierExpression { Identifier: var typeName }
                    && KnownUnityStaticTypeNames.TryGetValue(typeName, out var unityType))
                    return unityType;
            }
            if (expr.GetSymbol() is IMember m) return m.ReturnType.FullName;
            if (expr.GetSymbol() is IVariable variable) return variable.Type.FullName;
            if (expr.Annotation<TypeResolveResult>() is { } tr) return tr.Type.FullName;
            if (expr.Annotation<MemberResolveResult>() is { } mr) return mr.Member.ReturnType.FullName;
            if (expr.Annotation<ConversionResolveResult>() is { } cr) return cr.Type.FullName;
        }
        catch (InvalidOperationException)
        {
            // Symbol resolution is best-effort in a tree that transforms have already edited.
        }
        return null;
    }

    /// <summary>Type each outlined expression was left with, so a later pass cannot widen it (see the guard above).</summary>
    private static readonly System.Runtime.CompilerServices.ConditionalWeakTable<AstNode, string> OutlinedType = new();

    private static readonly Dictionary<string, string> KnownUnityStaticTypeNames = new(StringComparer.Ordinal)
    {
        ["Vector2"] = "UnityEngine.Vector2",
        ["Vector3"] = "UnityEngine.Vector3",
        ["Vector4"] = "UnityEngine.Vector4",
        ["Quaternion"] = "UnityEngine.Quaternion",
        ["Color"] = "UnityEngine.Color",
        ["Color32"] = "UnityEngine.Color32",
        ["Matrix4x4"] = "UnityEngine.Matrix4x4",
    };

    private static Expression? BuildCallOrPropertyExpr(
        CalleeTemplate tmpl,
        CallerContext caller,
        Expression? receiver,
        bool recvThis,
        MatchBindings bindings)
    {
        Expression target;
        if (tmpl.IsStatic)
        {
            var type = ParseAstType(tmpl.DeclaringTypeName);
            ITypeDefinition? owner = null;
            if (caller.OwnerTypeDef?.ParentModule?.Compilation is { } compilation)
            {
                // Template full names strip arity, so FindType needs the arity candidates;
                // the caller's own declaring chain usually holds the owner definition.
                for (var o = caller.OwnerTypeDef; o is not null && owner is null; o = o.DeclaringTypeDefinition)
                    if (string.Equals(StripGenericArity(o.FullName), StripGenericArity(tmpl.DeclaringTypeFullName), StringComparison.Ordinal))
                        owner = o;
                for (var arity = 0; owner is null && arity <= 3; arity++)
                {
                    var candidate = arity == 0 ? tmpl.DeclaringTypeFullName : tmpl.DeclaringTypeFullName + "`" + arity;
                    if (compilation.FindType(new FullTypeName(candidate)).GetDefinition() is { } found)
                        owner = found;
                }
            }
            if (owner is not null)
                type.AddAnnotation(new TypeResolveResult(owner));
            if (owner is not null && owner.TypeParameters.Count > 0)
            {
                // The bare declaring name does not compile for a generic type (CS0305). Supply
                // the owner's own type parameters when the caller is nested inside the owner;
                // otherwise the spelling needs a closed instantiation this site cannot name,
                // so leave the original expression untouched.
                var nested = false;
                for (var o = caller.OwnerTypeDef; o is not null; o = o.DeclaringTypeDefinition)
                    if (o.Equals(owner)) { nested = true; break; }
                if (!nested || owner.DeclaringTypeDefinition is not null) return null;
                foreach (var tp in owner.TypeParameters)
                {
                    if (type is SimpleType simpleType) simpleType.TypeArguments.Add(new SimpleType(tp.Name));
                    else if (type is MemberType memberType) memberType.TypeArguments.Add(new SimpleType(tp.Name));
                    else return null;
                }
            }
            else if (owner is null && tmpl.DeclaringTypeFullName.Contains('`'))
                return null;
            target = new MemberReferenceExpression(new TypeReferenceExpression(type), tmpl.Name);
        }
        else if (recvThis || receiver is ThisReferenceExpression)
        {
            target = caller.CallerLocalAndParamNames.Contains(tmpl.Name)
                ? new MemberReferenceExpression(new ThisReferenceExpression(), tmpl.Name)
                : new IdentifierExpression(tmpl.Name);
        }
        else if (receiver is not null)
        {
            target = new MemberReferenceExpression((Expression)receiver.Clone(), tmpl.Name);
        }
        else
        {
            return null;
        }

        if (tmpl.IsPropertyGetter)
            return target;

        var args = new Expression[tmpl.Parameters.Count];
        for (var i = 0; i < tmpl.Parameters.Count; i++)
        {
            var p = tmpl.Parameters[i];
            if (tmpl.FixedArgs is not null && tmpl.FixedArgs.TryGetValue(p.Index, out var fixedVal))
            {
                args[i] = FormatArgExpression(p, fixedVal);
                continue;
            }
            if (!bindings.Args.TryGetValue(p.Index, out var arg))
                return null;
            args[i] = FormatArgExpression(p, arg);
        }

        var inv = new InvocationExpression(target);
        foreach (var a in args) inv.Arguments.Add(a);
        return inv;
    }

    private static Expression FormatArgExpression(TemplateParam param, Expression bound)
    {
        var clone = (Expression)bound.Clone();
        if (param.IsEnum && TryGetIntConstant(clone, out var enumVal))
        {
            if (param.EnumNames is not null && param.EnumNames.TryGetValue(enumVal, out var memberName))
                return new MemberReferenceExpression(EnumTypeExpression(param), memberName);
            return new CastExpression(ParseAstType(QualifiedTypeName(param)), new PrimitiveExpression((int)enumVal));
        }
        if (param.IsEnum && (param.IsNestedEnum || param.TypeFullName.Contains('/'))
            && clone is MemberReferenceExpression member && TryGetEnumConstantName(param, member, out var name))
            return new MemberReferenceExpression(EnumTypeExpression(param), name);
        return clone;
    }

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
