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
public static partial class InlinedCallReconstructor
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




}
