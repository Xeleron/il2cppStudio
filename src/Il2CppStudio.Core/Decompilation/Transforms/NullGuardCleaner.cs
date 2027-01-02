using System.Diagnostics.CodeAnalysis;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.TypeSystem;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>
/// Eliminates residual IL2CPP null-dereference guard patterns (<c>if ((object)x != null) { body; return; } throw null;</c>,
/// <c>if ((object)x == null) throw null;</c>) and simplifies redundant <c>(object)</c> casts in null comparisons.
/// </summary>
public static class NullGuardCleaner
{
    public static void Apply(SyntaxTree tree)
    {
        if (AstWalk.HasAny<ThrowStatement>(tree))
            UnwrapNullGuards(tree);
        CleanNullComparisonCasts(tree);
        CastNullReceivers(tree);
        RespellNullConditionalAssignments(tree);
        DeclineDuplicateSwitchCases(tree);
        CollapseObjectCastChains(tree);
        RepairArgumentSlotShapes(tree, beforeHoisting: true);
    }

    /// <summary>A duplicate case label (CS0152) means one section's label was
    /// mis-lifted; which value it held is not proven, so the later section
    /// stays visible behind a false guard instead of guessing.</summary>
    public static void DeclineDuplicateSwitchCases(SyntaxTree tree)
    {
        foreach (var sw in AstWalk.Collect<SwitchStatement>(tree))
        {
            var seen = new Dictionary<string, SwitchSection>(StringComparer.Ordinal);
            foreach (var section in sw.SwitchSections.ToList())
            {
                SwitchSection? first = null;
                foreach (var label in section.CaseLabels)
                {
                    if (label.Expression is not PrimitiveExpression primitive) continue;
                    var key = primitive.Value?.ToString() ?? "null";
                    if (seen.TryGetValue(key, out var existing)) first = existing;
                    else seen[key] = section;
                }
                if (first is null || section.CaseLabels.Count != 1) continue;
                var declinedBody = new BlockStatement();
                foreach (var s in section.Statements) declinedBody.Statements.Add(s.Clone());
                var declined = new IfElseStatement
                {
                    Condition = new PrimitiveExpression(false),
                    TrueStatement = declinedBody,
                };
                first.Statements.Add(declined);
                section.Remove();
                Diagnostics.ShapeCounters.Hit("switch:duplicate-case-declined");
            }
        }
    }

    /// <summary>An assignment whose value is a cast chain through
    /// <c>object</c> back to the slot's own type
    /// (<c>(Dictionary&lt;string,T&gt;)(object)(Dictionary&lt;string,object&gt;)(object)value</c>)
    /// is the identity conversion; the intermediate generic cast does not
    /// bind. Collapse to the inner expression when its annotated type is
    /// the slot type.</summary>
    public static void CollapseObjectCastChains(SyntaxTree tree)
    {
        foreach (var assign in AstWalk.Collect<AssignmentExpression>(tree))
        {
            if (assign.Operator != AssignmentOperatorType.Assign) continue;
            var slotType = assign.Left.Annotation<ResolveResult>()?.Type;
            var expr = assign.Right;
            var casts = 0;
            var throughObject = false;
            var castTypes = new List<IType>();
            while (expr is CastExpression or ParenthesizedExpression)
            {
                if (expr is ParenthesizedExpression paren) { expr = paren.Expression; continue; }
                var cast = (CastExpression)expr;
                casts++;
                if (cast.Type is PrimitiveType { Keyword: "object" }
                    || NormalizeTypeText(cast.Type) == "object") throughObject = true;
                if (cast.Type.Annotation<TypeResolveResult>()?.Type is { } castType)
                    castTypes.Add(castType);
                expr = cast.Expression;
            }
            if (casts < 2 || !throughObject) continue;
            // Textual slot proof when annotations are gone: the slot is a
            // field declared in the enclosing type and one cast in the chain
            // spells exactly that field's type.
            var slotName = assign.Left switch
            {
                MemberReferenceExpression slotMember => slotMember.MemberName,
                IdentifierExpression slotId => slotId.Identifier,
                _ => null,
            };
            if (slotName is not null)
            {
                FieldDeclaration? field = null;
                for (var enclosing = assign.GetParent<TypeDeclaration>();
                     enclosing is not null && field is null;
                     enclosing = enclosing.GetParent<TypeDeclaration>())
                    field = enclosing.Members.OfType<FieldDeclaration>()
                        .FirstOrDefault(f => f.Variables.Any(v => v.Name == slotName));
                if (field is not null)
                {
                    var slotText = NormalizeTypeText(field.ReturnType);
                    var matches = false;
                    if (expr is IdentifierExpression innerId)
                    {
                        // The inner identifier is a parameter spelled with
                        // exactly the slot type: identity again.
                        var parameters = assign.GetParent<MethodDeclaration>()?.Parameters
                            ?? assign.GetParent<ConstructorDeclaration>()?.Parameters;
                        matches = parameters?.Any(p => p.Name == innerId.Identifier
                            && p.Type is not null && NormalizeTypeText(p.Type) == slotText) == true
                            || innerId.Identifier == "value"
                            && assign.GetParent<PropertyDeclaration>() is { } property
                            && NormalizeTypeText(property.ReturnType) == slotText;
                    }
                    if (matches && expr is IdentifierExpression)
                    {
                        assign.Right.ReplaceWith(expr.Clone());
                        Diagnostics.ShapeCounters.Hit("cast-chain:object-identity-collapse");
                        continue;
                    }
                }
            }
            // Annotation path only for identifiers: a literal's annotation
            // can carry the expected slot type, not its own.
            if (expr is not IdentifierExpression) continue;
            var innerType = expr.Annotation<ResolveResult>()?.Type;
            if (innerType is null || slotType is null) continue;
            if (!innerType.Equals(slotType)) continue;
            assign.Right.ReplaceWith(expr.Clone());
            Diagnostics.ShapeCounters.Hit("cast-chain:object-identity-collapse");
        }
    }

    /// <summary>Argument-slot shapes whose slot type is proven syntactically
    /// by declarations in the tree: a delegate invocation argument wrapped
    /// in a reinterpretation or object cast chain back to its own declared
    /// type, an array-returning component query given the void overload's
    /// null list argument, a mismatched dictionary <c>out</c> local,
    /// and a local proven by a type-info test to hold a list while declared
    /// as a dictionary.</summary>
    public static void RepairArgumentSlotShapes(SyntaxTree tree) => RepairArgumentSlotShapes(tree, beforeHoisting: false);

    internal static void RepairArgumentSlotShapes(SyntaxTree tree, bool beforeHoisting)
    {
        // Declaration maps are per-invocation: later pipeline stages
        // materialize locals and members the early tree did not have.
        DeclaredTypeCache.Clear();
        TypeByNameCache.Clear();
        foreach (var call in AstWalk.Collect<InvocationExpression>(tree))
        {
            RepairDelegateArguments(tree, call);
            RepairComponentQuery(tree, call);
            // Like RespellVarNullOutLocals, introduce out declarations only on the
            // final tree. Ref materialization can spill them into invalid initializers
            // and dead-store pruning can erase the conversion on success.
            if (!beforeHoisting) RepairDictionaryOutLocal(call);
        }
        RepairTypeInfoListLocals(tree);
    }

    private static void RepairDelegateArguments(SyntaxTree tree, InvocationExpression call)
    {
        var targetType = DeclaredType(tree, call.Target);
        if (targetType is null) return;
        var text = NormalizeTypeText(targetType);
        var isAction = text.StartsWith("Action<", StringComparison.Ordinal) || text == "Action";
        var isFunc = text.StartsWith("Func<", StringComparison.Ordinal);
        if (!isAction && !isFunc) return;
        var slots = SplitTypeArguments(text);
        if (isFunc && slots.Count > 0) slots.RemoveAt(slots.Count - 1);
        var args = call.Arguments.ToList();
        if (args.Count != slots.Count) return;
        for (var i = 0; i < args.Count; i++)
        {
            var inner = UnwrapSlotWrapper(args[i]);
            if (inner is null || ReferenceEquals(inner, args[i])) continue;
            var innerType = DeclaredType(tree, inner);
            if (innerType is null || NormalizeTypeText(innerType) != slots[i]) continue;
            args[i].ReplaceWith(inner.Clone());
            Diagnostics.ShapeCounters.Hit("delegate-argument:slot-identity-unwrap");
        }
    }

    private static Expression? UnwrapSlotWrapper(Expression arg)
    {
        var expr = Unparen(arg);
        if (expr is InvocationExpression { Target: MemberReferenceExpression
                { MemberName: "Reinterpret", TypeArguments.Count: 1 } reinterpret }
            && callArguments(reinterpret) is { } single)
            return Unparen(single);
        var casts = 0;
        var throughObject = false;
        while (expr is CastExpression cast)
        {
            casts++;
            if (NormalizeTypeText(cast.Type) == "object") throughObject = true;
            expr = Unparen(cast.Expression);
        }
        return casts >= 2 && throughObject ? expr : null;

        static Expression? callArguments(MemberReferenceExpression member) =>
            member.Parent is InvocationExpression invocation && invocation.Arguments.Count == 1
                ? invocation.Arguments.SingleNode() : null;
    }

    private static void RepairComponentQuery(SyntaxTree tree, InvocationExpression call)
    {
        if (call.Target is not MemberReferenceExpression
                { MemberName: "GetComponentsInChildren", TypeArguments.Count: 1 } member
            || call.Arguments.Count != 2)
            return;
        var args = call.Arguments.ToList();
        if (args[0] is not NamedArgumentExpression { Name: "includeInactive" }
            || Unparen(args[1]) is not CastExpression { Expression: NullReferenceExpression } listCast
            || NormalizeTypeText(listCast.Type) != $"List<{NormalizeTypeText(member.TypeArguments.SingleNode())}>")
            return;
        var slotText = call.Parent switch
        {
            VariableInitializer initializer => initializer.Parent is VariableDeclarationStatement decl
                ? NormalizeTypeText(decl.Type) : null,
            AssignmentExpression assign => DeclaredType(tree, assign.Left) is { } slot
                ? NormalizeTypeText(slot) : null,
            _ => null,
        };
        if (slotText != $"{NormalizeTypeText(member.TypeArguments.SingleNode())}[]") return;
        args[1].Remove();
        Diagnostics.ShapeCounters.Hit("component-query:array-overload-null-list-drop");
    }

    private static void RepairDictionaryOutLocal(InvocationExpression call)
    {
        if (call.Target is not MemberReferenceExpression { MemberName: "TryGetValue", TypeArguments.Count: 0 }
            || call.Arguments.Count != 2 || call.Arguments.Last() is not DirectionExpression
                { FieldDirection: FieldDirection.Out, Expression: IdentifierExpression local } direction
            || call.GetParent<MethodDeclaration>() is not { Body: { } body } method
            || CompileFixups.FindRootDeclaration(local) is not { IsReadonly: false, Type: { } printed }
            || printed.Parent is not VariableDeclarationStatement decl)
            return;

        if (DictionaryOutCastType(call, local, printed, out var value) is not { } castType) return;
        if (SuccessBranch(call, local.Identifier) is { } branch)
        {
            var names = method.Descendants.OfType<Identifier>().Select(id => id.Name).ToHashSet(StringComparer.Ordinal);
            var n = 1;
            while (names.Contains("_dictionaryValue" + n)) n++;
            var fresh = "_dictionaryValue" + n;
            direction.ReplaceWith(new OutVarDeclarationExpression(new SimpleType("var"), fresh));
            var assign = new ExpressionStatement(new AssignmentExpression(local.Detach(),
                new CastExpression(castType, new IdentifierExpression(fresh))));
            if (branch.TrueStatement is BlockStatement block)
                block.Statements.InsertBefore(block.Statements.FirstOrDefault(), assign);
            else branch.TrueStatement = new BlockStatement { assign, branch.TrueStatement.Detach() };
            Diagnostics.ShapeCounters.Hit("dictionary-out:mismatched-slot-fresh-var");
            return;
        }

        // Outside a proven success branch we cannot unconditionally unbox a
        // missing value. Only retype a slot with no other uses and an initializer
        // that still binds unchanged.
        var binding = local.Annotation<ILVariableResolveResult>()?.Variable;
        if (value is null || binding is null || decl.Variables.Count != 1
            || !ReferenceEquals(decl.Variables.Single().Annotation<ILVariableResolveResult>()?.Variable, binding)
            || decl.Type is not PrimitiveType || binding.Type.Equals(value)
            || body.Descendants.OfType<IdentifierExpression>().Any(id => id != local
                && (id.Identifier == local.Identifier
                    || ReferenceEquals(id.Annotation<ILVariableResolveResult>()?.Variable, binding)))
            || decl.Variables.Single().Initializer is { } initializer
                && !(value.IsKnownType(KnownTypeCode.Object) && initializer is PrimitiveExpression)
            || new TypeSystemAstBuilder().ConvertType(value) is not PrimitiveType slotType)
        {
            Diagnostics.ShapeCounters.Hit("dictionary-out:decline=use");
            return;
        }
        decl.Type = slotType;
        LocalTypes(method)[local.Identifier] = decl.Type;
        Diagnostics.ShapeCounters.Hit("dictionary-out:local-retype-to-value-slot");
    }

    // A true branch proves the lookup succeeded only through parentheses and
    // positive conjunctions. A later operand must not observe the old local
    // before the copy at branch entry.
    private static IfElseStatement? SuccessBranch(InvocationExpression call, string name)
    {
        Expression condition = call;
        while (true)
        {
            switch (condition.Parent)
            {
                case ParenthesizedExpression parens:
                    condition = parens;
                    break;
                case BinaryOperatorExpression { Operator: BinaryOperatorType.ConditionalAnd } conjunction:
                    if (conjunction.Left == condition && conjunction.Right is { } right
                        && right.DescendantsAndSelf.OfType<IdentifierExpression>().Any(id => id.Identifier == name))
                        return null;
                    condition = conjunction;
                    break;
                case IfElseStatement branch when branch.Condition == condition:
                    return branch;
                default:
                    return null;
            }
        }
    }

    internal static AstType? DictionaryOutCastType(InvocationExpression call, IdentifierExpression local,
        AstType printed, out IType? value)
    {
        // The emitted primitive declaration can differ from the IL variable.
        // Compare known type codes so aliases such as int and Int32 agree.
        value = DictionaryLookups.OutSlot(call)?.Value;
        if (printed is PrimitiveType primitive)
        {
            if (value is not null)
                return value.IsKnownType(primitive.KnownTypeCode) ? null : primitive.Clone();
            if (PrintedDictionaryValue(call) is not { } slot) return null;
            var name = NormalizeTypeText(slot);
            return name == primitive.Keyword || name == primitive.KnownTypeCode.ToString() ? null : primitive.Clone();
        }

        // A non-primitive needs a real binding mismatch. A matching explicit
        // spelling wins over stale annotations on an erased generic local.
        var binding = local.Annotation<ILVariableResolveResult>()?.Variable.Type;
        if (value is null || binding is null || binding.Kind == TypeKind.Unknown || binding.Equals(value)) return null;
        var builder = new TypeSystemAstBuilder { AlwaysUseGlobal = true };
        if (printed is SimpleType { Identifier: "var" }) return builder.ConvertType(binding);
        return NormalizeTypeText(printed) == NormalizeTypeText(builder.ConvertType(value)) ? null : printed.Clone();
    }

    private static AstType? PrintedDictionaryValue(InvocationExpression call)
    {
        if (call.Target is not MemberReferenceExpression { MemberName: "TryGetValue", TypeArguments.Count: 0,
                Target: IdentifierExpression receiver }
            || call.Arguments.Count != 2 || call.Arguments.First() is NamedArgumentExpression or DirectionExpression
            || call.Annotation<InvocationResolveResult>() is not null || call.Target.Annotation<MemberResolveResult>() is not null)
            return null;
        return CompileFixups.FindRootDeclaration(receiver).Type switch
        {
            SimpleType { Identifier: "Dictionary", TypeArguments: [_, var value] } => value,
            MemberType { MemberName: "Dictionary", TypeArguments: [_, var value] } qualified
                when qualified.Target.ToString() is "System.Collections.Generic" or "global::System.Collections.Generic" => value,
            _ => null,
        };
    }

    private static void RepairTypeInfoListLocals(SyntaxTree tree)
    {
        foreach (var method in AstWalk.Collect<MethodDeclaration>(tree))
        {
            if (method.Body is null) continue;
            foreach (var decl in AstWalk.Collect<VariableDeclarationStatement>(method.Body))
            {
                if (decl.Variables.Count != 1
                    || !NormalizeTypeText(decl.Type).StartsWith("Dictionary<", StringComparison.Ordinal))
                    continue;
                var variable = decl.Variables.Single();
                if (Unparen(variable.Initializer) is not ConditionalExpression conditional
                    || conditional.TrueExpression is not NullReferenceExpression)
                    continue;
                var asm = AstWalk.Collect<InvocationExpression>(conditional.Condition)
                    .Select(c => c.Arguments.FirstOrDefault() as PrimitiveExpression)
                    .Select(p => p?.Value as string)
                    .FirstOrDefault(s => s is not null && s.Contains("_TypeInfo", StringComparison.Ordinal));
                var match = asm is null ? null
                    : System.Text.RegularExpressions.Regex.Match(asm, @"List<([A-Za-z_][A-Za-z0-9_]*)>_TypeInfo");
                if (match is not { Success: true }) continue;
                var element = match.Groups[1].Value;
                var listType = new SimpleType("List", TypeFromText(element));
                var names = new HashSet<string>(StringComparer.Ordinal) { variable.Name };
                // Aliases declared from the proven local share its type.
                foreach (var alias in AstWalk.Collect<VariableDeclarationStatement>(method.Body))
                {
                    if (alias.Variables.Count == 1
                        && NormalizeTypeText(alias.Type).StartsWith("Dictionary<", StringComparison.Ordinal)
                        && alias.Variables.Single().Initializer is IdentifierExpression source
                        && names.Contains(source.Identifier))
                        names.Add(alias.Variables.Single().Name);
                }
                var usesListShape = AstWalk.Collect<IndexerExpression>(method.Body)
                    .Any(ix => ix.Target is IdentifierExpression id && names.Contains(id.Identifier)
                        && ix.Arguments.Any(a => a is IdentifierExpression or PrimitiveExpression { Value: int }))
                    || AstWalk.Collect<MemberReferenceExpression>(method.Body)
                        .Any(m => m.MemberName == "_entries"
                            && m.Target is IdentifierExpression id && names.Contains(id.Identifier));
                if (!usesListShape) continue;
                decl.Type = (AstType)listType.Clone();
                conditional.FalseExpression.ReplaceWith(new CastExpression(
                    (AstType)listType.Clone(),
                    new CastExpression(new PrimitiveType("object"),
                        conditional.FalseExpression.Clone())));
                foreach (var alias in AstWalk.Collect<VariableDeclarationStatement>(method.Body))
                {
                    if (alias != decl && alias.Variables.Count == 1
                        && names.Contains(alias.Variables.Single().Name))
                        alias.Type = (AstType)listType.Clone();
                }
                // A list's count field replaces the dictionary entry array
                // in the bound check the reinterpretation spelled.
                foreach (var bound in AstWalk.Collect<InvocationExpression>(method.Body))
                {
                    if (bound.Target is MemberReferenceExpression
                            { MemberName: "Reinterpret", TypeArguments.Count: 1 }
                        && bound.Arguments.Count == 1
                        && Unparen(bound.Arguments.SingleNode()) is MemberReferenceExpression
                            { MemberName: "_entries", Target: IdentifierExpression owner }
                        && names.Contains(owner.Identifier))
                    {
                        bound.ReplaceWith(new MemberReferenceExpression(
                            new IdentifierExpression(owner.Identifier), "_size"));
                    }
                }
                Diagnostics.ShapeCounters.Hit("typeinfo-list:local-retype");
            }
        }
    }

    private static AstType TypeFromText(string text) => text switch
    {
        "object" or "string" or "int" or "long" or "bool" or "float" or "double"
            or "byte" or "uint" or "ulong" or "short" or "ushort" or "char" =>
            new PrimitiveType(text),
        _ => new SimpleType(text),
    };

    private static List<string> SplitTypeArguments(string text)
    {
        var open = text.IndexOf('<');
        if (open < 0 || !text.EndsWith('>')) return [];
        var inner = text[(open + 1)..^1];
        var parts = new List<string>();
        var depth = 0;
        var start = 0;
        for (var i = 0; i < inner.Length; i++)
        {
            if (inner[i] == '<') depth++;
            else if (inner[i] == '>') depth--;
            else if (inner[i] == ',' && depth == 0)
            {
                parts.Add(inner[start..i]);
                start = i + 1;
            }
        }
        parts.Add(inner[start..]);
        return parts;
    }

    // Declaration maps cached per node: huge methods make per-identifier
    // body walks quadratic.
    private static readonly System.Runtime.CompilerServices.ConditionalWeakTable<AstNode, Dictionary<string, AstType>> DeclaredTypeCache = new();
    private static readonly System.Runtime.CompilerServices.ConditionalWeakTable<SyntaxTree, Dictionary<string, TypeDeclaration>> TypeByNameCache = new();

    private static Dictionary<string, AstType> LocalTypes(MethodDeclaration method)
    {
        if (DeclaredTypeCache.TryGetValue(method, out var cached)) return cached;
        var map = new Dictionary<string, AstType>(StringComparer.Ordinal);
        foreach (var parameter in method.Parameters)
            if (parameter.Name is not null && parameter.Type is not null) map.TryAdd(parameter.Name, parameter.Type);
        if (method.Body is not null)
            foreach (var decl in AstWalk.Collect<VariableDeclarationStatement>(method.Body))
                foreach (var variable in decl.Variables)
                    map.TryAdd(variable.Name, decl.Type);
        DeclaredTypeCache.Add(method, map);
        return map;
    }

    private static Dictionary<string, AstType> MemberTypes(TypeDeclaration type)
    {
        if (DeclaredTypeCache.TryGetValue(type, out var cached)) return cached;
        var map = new Dictionary<string, AstType>(StringComparer.Ordinal);
        foreach (var field in type.Members.OfType<FieldDeclaration>())
            foreach (var variable in field.Variables)
                map.TryAdd(variable.Name, field.ReturnType);
        foreach (var property in type.Members.OfType<PropertyDeclaration>())
            map.TryAdd(property.Name, property.ReturnType);
        DeclaredTypeCache.Add(type, map);
        return map;
    }

    /// <summary>The declared type of a simple expression from declarations
    /// in the tree: parameters, locals, and fields of the enclosing type
    /// (or of a local's declared type). Null when not proven.</summary>
    private static AstType? DeclaredType(SyntaxTree tree, Expression? expr)
    {
        expr = Unparen(expr);
        switch (expr)
        {
            case IdentifierExpression id:
            {
                var method = id.GetParent<MethodDeclaration>();
                if (method is not null && LocalTypes(method).TryGetValue(id.Identifier, out var local))
                    return local;
                var parameter = id.GetParent<ConstructorDeclaration>()?.Parameters
                    .FirstOrDefault(p => p.Name == id.Identifier);
                if (parameter is not null) return parameter.Type;
                return FieldType(id.GetParent<TypeDeclaration>(), id.Identifier);
            }
            case MemberReferenceExpression member:
            {
                if (member.Target is ThisReferenceExpression)
                    return FieldType(member.GetParent<TypeDeclaration>(), member.MemberName);
                var ownerType = DeclaredType(tree, member.Target);
                if (ownerType is null) return null;
                var ownerName = NormalizeTypeText(ownerType);
                var generic = ownerName.IndexOf('<');
                if (generic >= 0) ownerName = ownerName[..generic];
                if (!TypeByNameCache.TryGetValue(tree, out var byName))
                {
                    byName = new Dictionary<string, TypeDeclaration>(StringComparer.Ordinal);
                    foreach (var td in tree.Descendants.OfType<TypeDeclaration>())
                        byName.TryAdd(td.Name, td);
                    TypeByNameCache.Add(tree, byName);
                }
                return byName.TryGetValue(ownerName, out var owner)
                    ? FieldType(owner, member.MemberName) : null;
            }
            default:
                return null;
        }

        static AstType? FieldType(TypeDeclaration? type, string name)
        {
            for (var current = type; current is not null;
                 current = current.GetParent<TypeDeclaration>())
            {
                if (MemberTypes(current).TryGetValue(name, out var memberType))
                    return memberType;
            }
            return null;
        }
    }

    private static string NormalizeTypeText(AstType type)
    {
        var text = type.ToString().Replace("global::", "", StringComparison.Ordinal);
        // Drop namespace qualification from every dotted segment, keep
        // generic arguments: System.Collections.Generic.Dictionary<string, object>
        // and Dictionary<string, object> normalize alike.
        text = System.Text.RegularExpressions.Regex.Replace(
            text, @"(?:[A-Za-z_][A-Za-z0-9_]*\.)+(?=[A-Za-z_])", "");
        return text.Replace(" ", "", StringComparison.Ordinal);
    }

    /// <summary>Null-conditional assignment (<c>a?["k"] = v</c>) is C# 14; the
    /// explicit null check is the same statement at every version. Only a
    /// side-effect-free receiver chain is duplicated.</summary>
    public static void RespellNullConditionalAssignments(SyntaxTree tree)
    {
        foreach (var statement in AstWalk.Collect<ExpressionStatement>(tree))
        {
            if (statement.Expression is not AssignmentExpression
                { Operator: AssignmentOperatorType.Assign } assign) continue;
            Expression? receiver = assign.Left switch
            {
                IndexerExpression { Target: UnaryOperatorExpression
                    { Operator: UnaryOperatorType.NullConditional } conditional } => conditional.Expression,
                MemberReferenceExpression { Target: UnaryOperatorExpression
                    { Operator: UnaryOperatorType.NullConditional } conditional } => conditional.Expression,
                _ => null,
            };
            if (receiver is null || !IsSideEffectFreeChain(receiver)) continue;
            if (statement.Parent is not BlockStatement) continue;
            var target = (Expression)assign.Left.Clone();
            switch (target)
            {
                case IndexerExpression indexer:
                    indexer.Target = ((UnaryOperatorExpression)indexer.Target!).Expression.Detach();
                    break;
                case MemberReferenceExpression member:
                    member.Target = ((UnaryOperatorExpression)member.Target!).Expression.Detach();
                    break;
            }
            var guarded = new IfElseStatement
            {
                Condition = new BinaryOperatorExpression(receiver.Clone(),
                    BinaryOperatorType.InEquality, new NullReferenceExpression()),
                TrueStatement = new BlockStatement
                {
                    new ExpressionStatement(new AssignmentExpression(target, assign.Right.Clone())),
                },
            };
            statement.ReplaceWith(guarded);
            Diagnostics.ShapeCounters.Hit("null-conditional-assignment:explicit-check");
        }
    }

    private static bool IsSideEffectFreeChain(Expression expression) => expression switch
    {
        IdentifierExpression or ThisReferenceExpression => true,
        MemberReferenceExpression member => IsSideEffectFreeChain(member.Target),
        ParenthesizedExpression paren => IsSideEffectFreeChain(paren.Expression),
        _ => false,
    };

    /// <summary><c>var x = null;</c> whose only use is an <c>out</c> argument
    /// (CS0815): the declaration moves to the call as <c>out var x</c>, which
    /// is what the source shape proves.</summary>
    public static void RespellVarNullOutLocals(SyntaxTree tree)
    {
        foreach (var decl in AstWalk.Collect<VariableDeclarationStatement>(tree))
        {
            if (decl.Type is not SimpleType { Identifier: "var" }
                || decl.Variables.Count != 1) continue;
            var variable = decl.Variables.Single();
            if (variable.Initializer is not NullReferenceExpression) continue;
            var scope = decl.GetParent<BlockStatement>();
            if (scope is null) continue;
            var uses = AstWalk.Collect<IdentifierExpression>(scope)
                .Where(id => id.Identifier == variable.Name).ToList();
            if (uses.Count != 1) continue;
            var use = uses[0];
            if (use.Parent is not DirectionExpression { FieldDirection: FieldDirection.Out } direction)
                continue;
            direction.ReplaceWith(new OutVarDeclarationExpression(
                new SimpleType("var"), variable.Name));
            decl.Remove();
            Diagnostics.ShapeCounters.Hit("var-null:out-var");
        }
    }

    /// <summary>A lost receiver spelled <c>null.member</c> does not bind (CS0023).
    /// Casting the placeholder to the member's declaring type keeps the loss
    /// visible while letting the source compile.</summary>
    public static void CastNullReceivers(SyntaxTree tree)
    {
        var typeBuilder = new TypeSystemAstBuilder { AlwaysUseGlobal = true };
        foreach (var member in AstWalk.Collect<MemberReferenceExpression>(tree,
                     static m => m.Target is NullReferenceExpression))
        {
            var declaring = member.Annotation<MemberResolveResult>()?.Member?.DeclaringType;
            if (declaring is not { IsReferenceType: true }) continue;
            member.Target.ReplaceWith(new CastExpression(
                typeBuilder.ConvertType(declaring), new NullReferenceExpression()));
            Diagnostics.ShapeCounters.Hit("null-receiver:cast-declaring-type");
        }
    }

    /// <summary>Rewrites <c>(object)x == null</c> / <c>(object)x != null</c> across the tree without disturbing UnityEngine.Object equality.</summary>
    public static void CleanNullComparisonCasts(SyntaxTree tree)
    {
        foreach (var bin in AstWalk.Collect<BinaryOperatorExpression>(tree, static b =>
            b.Operator is BinaryOperatorType.Equality or BinaryOperatorType.InEquality))
        {
            if (bin.Parent is null) continue;
            // struct == (object)nullableStruct does not bind (CS0019); the
            // lifted equality struct == nullableStruct is the same comparison.
            foreach (var (castSide, otherSide) in new[] { (bin.Left, bin.Right), (bin.Right, bin.Left) })
            {
                if (Unparen(castSide) is not CastExpression { Type: PrimitiveType { Keyword: "object" } } objectCast) continue;
                var castInnerType = objectCast.Expression.Annotation<ResolveResult>()?.Type;
                var otherType = Unparen(otherSide)?.Annotation<ResolveResult>()?.Type;
                if (castInnerType is null || otherType is null) continue;
                var nullable = NullableType.IsNullable(castInnerType) ? castInnerType
                    : NullableType.IsNullable(otherType) ? otherType : null;
                var plain = NullableType.IsNullable(castInnerType) ? otherType : castInnerType;
                if (nullable is null || nullable.TypeArguments.Count != 1 || !nullable.TypeArguments[0].Equals(plain)) continue;
                objectCast.ReplaceWith(objectCast.Expression.Detach());
                Diagnostics.ShapeCounters.Hit("equality:object-cast-nullable-struct");
                break;
            }
            CastExpression? cast;
            if (IsNullLiteral(bin.Right))
                cast = Unparen(bin.Left) as CastExpression;
            else if (IsNullLiteral(bin.Left))
                cast = Unparen(bin.Right) as CastExpression;
            else
                continue;

            if (cast is not { Type: PrimitiveType { Keyword: "object" } }) continue;

            var inner = cast.Expression;
            var innerType = inner.Annotation<ResolveResult>()?.Type;
            if (innerType?.IsReferenceType == false) continue;
            // The merged annotation can claim object while the printed
            // expression is a conditional over value-typed branches; a null
            // pattern on that does not bind (CS0037). The object cast boxes,
            // so it stays whenever a branch is proven non-nullable value.
            if (IsProvenNonNullableValue(inner)) continue;

            var rr = bin.Annotation<ResolveResult>();
            var isEq = bin.Operator == BinaryOperatorType.Equality;

            Expression replacement;
            if (innerType is not null && !HasOverloadedEquality(innerType))
            {
                var detachedInner = inner.Detach();
                replacement = new BinaryOperatorExpression(detachedInner, bin.Operator, new NullReferenceExpression());
            }
            else
            {
                var detachedInner = inner.Detach();
                Expression pattern = isEq
                    ? new NullReferenceExpression()
                    : new UnaryOperatorExpression(UnaryOperatorType.PatternNot, new NullReferenceExpression());
                replacement = new BinaryOperatorExpression(detachedInner, BinaryOperatorType.IsPattern, pattern);
            }

            if (rr is not null) replacement.AddAnnotation(rr);
            bin.ReplaceWith(replacement);
        }
    }

    /// <summary>
    /// Below C# 9, <c>x is not null</c> respells to <c>!(x is null)</c>:
    /// exact, subject evaluated once, no user-defined equality binds.
    /// </summary>
    public static void RespellNotPatterns(SyntaxTree tree, LanguageVersion languageVersion)
    {
        if (CSharpLanguageVersions.Normalize(languageVersion) >= LanguageVersion.CSharp9_0) return;
        foreach (var bin in AstWalk.Collect<BinaryOperatorExpression>(tree, static b =>
            b.Operator == BinaryOperatorType.IsPattern
            && b.Right is UnaryOperatorExpression { Operator: UnaryOperatorType.PatternNot, Expression: NullReferenceExpression }))
        {
            if (bin.Parent is null || bin.Left is not { } left) continue;
            var subject = left.Detach();
            var isNull = new BinaryOperatorExpression(subject, BinaryOperatorType.IsPattern, new NullReferenceExpression());
            bin.ReplaceWith(new UnaryOperatorExpression(UnaryOperatorType.Not,
                new ParenthesizedExpression(isNull)));
        }
    }

    /// <summary>True when the printed expression's own shape proves a non-nullable value type,
    /// whatever its merged annotation claims: a conditional with a value-typed branch, a cast to a
    /// primitive value type, a value literal, or a reinterpretation to a primitive value type.</summary>
    private static bool IsProvenNonNullableValue(Expression expr)
    {
        expr = Unparen(expr) ?? expr;
        switch (expr)
        {
            case ConditionalExpression conditional:
                return IsProvenNonNullableValue(conditional.TrueExpression)
                    || IsProvenNonNullableValue(conditional.FalseExpression);
            case CastExpression cast:
                return IsPrimitiveValueType(cast.Type);
            case PrimitiveExpression primitive:
                return primitive.Value is not null and not string;
            case InvocationExpression { Target: MemberReferenceExpression { MemberName: "Reinterpret", TypeArguments.Count: 1 } member }:
                return IsPrimitiveValueType(member.TypeArguments.SingleNode());
            case BinaryOperatorExpression binary:
                // Comparisons and logical operators always produce bool.
                return binary.Operator is BinaryOperatorType.Equality or BinaryOperatorType.InEquality
                    or BinaryOperatorType.LessThan or BinaryOperatorType.LessThanOrEqual
                    or BinaryOperatorType.GreaterThan or BinaryOperatorType.GreaterThanOrEqual
                    or BinaryOperatorType.ConditionalAnd or BinaryOperatorType.ConditionalOr
                    or BinaryOperatorType.IsPattern;
            case UnaryOperatorExpression unary:
                return unary.Operator is UnaryOperatorType.Not or UnaryOperatorType.BitNot
                    or UnaryOperatorType.Minus or UnaryOperatorType.Plus;
            default:
                var type = expr.Annotation<ResolveResult>()?.Type
                    ?? expr.Annotation<LocalResolveResult>()?.Type;
                return type is { IsReferenceType: false, Kind: not TypeKind.TypeParameter }
                    && !NullableType.IsNullable(type);
        }
    }

    private static bool IsPrimitiveValueType(AstType type) => type switch
    {
        PrimitiveType primitive => primitive.Keyword is "bool" or "byte" or "sbyte" or "char"
            or "decimal" or "double" or "float" or "int" or "uint" or "long" or "ulong"
            or "short" or "ushort" or "nint" or "nuint",
        SimpleType { TypeArguments.Count: 0 } simple => simple.Identifier is "Boolean" or "Byte"
            or "SByte" or "Char" or "Decimal" or "Double" or "Single" or "Int32" or "UInt32"
            or "Int64" or "UInt64" or "Int16" or "UInt16" or "IntPtr" or "UIntPtr",
        MemberType { TypeArguments.Count: 0 } member => member.MemberName is "Boolean" or "Byte"
            or "SByte" or "Char" or "Decimal" or "Double" or "Single" or "Int32" or "UInt32"
            or "Int64" or "UInt64" or "Int16" or "UInt16" or "IntPtr" or "UIntPtr",
        _ => false,
    };

    private static void UnwrapNullGuards(SyntaxTree tree)
    {
        var blocks = AstWalk.Collect<BlockStatement>(tree);
        foreach (var block in blocks)
        {
            if (block.Parent is null) continue;
            var changed = true;
            while (changed)
            {
                changed = false;
                var stmts = block.Statements.ToList();
                for (var i = 0; i < stmts.Count; i++)
                {
                    if (stmts[i] is not IfElseStatement ifs || ifs.Parent != block) continue;

                    // Pattern 1: if (x == null) { throw null; } [else { body }]
                    if (IsNullCheck(ifs.Condition, expectNotNull: false) && IsThrowNull(ifs.TrueStatement))
                    {
                        if (ifs.FalseStatement is null)
                        {
                            ifs.Remove();
                            changed = true;
                            break;
                        }
                        if (TryReplaceIfWithBranchStatements(block, ifs, ifs.FalseStatement, removeTrailingThrow: null))
                        {
                            changed = true;
                            break;
                        }
                    }

                    // Pattern 2: if (x != null) { body } else { throw null; }
                    if (IsNullCheck(ifs.Condition, expectNotNull: true) && IsThrowNull(ifs.FalseStatement))
                    {
                        if (TryReplaceIfWithBranchStatements(block, ifs, ifs.TrueStatement, removeTrailingThrow: null))
                        {
                            changed = true;
                            break;
                        }
                    }

                    // Pattern 3: if (x != null) { ... terminal or nested null-guard } ; throw null;
                    if (IsNullCheck(ifs.Condition, expectNotNull: true)
                        && ifs.FalseStatement is null
                        && ifs.NextSibling is ThrowStatement { Expression: NullReferenceExpression } trailingThrow
                        && i + 1 == stmts.Count - 1)
                    {
                        if (EndsWithTerminal(ifs.TrueStatement))
                        {
                            if (TryReplaceIfWithBranchStatements(block, ifs, ifs.TrueStatement, trailingThrow))
                            {
                                TrimTrailingBareReturn(block);
                                changed = true;
                                break;
                            }
                        }
                        else if (EndsWithNestedNullGuard(ifs.TrueStatement))
                        {
                            // Splice outer true-branch statements while keeping trailing `throw null;` so the next pass unwraps the inner guard.
                            if (TryReplaceIfWithBranchStatements(block, ifs, ifs.TrueStatement, removeTrailingThrow: null))
                            {
                                changed = true;
                                break;
                            }
                        }
                    }
                }
            }
        }
    }

    private static bool TryReplaceIfWithBranchStatements(
        BlockStatement enclosingBlock,
        IfElseStatement ifs,
        Statement branch,
        ThrowStatement? removeTrailingThrow)
    {
        var extracted = ExtractStatements(branch);
        if (HasLaterLocalNameConflict(enclosingBlock, ifs, extracted))
            return false;

        foreach (var s in extracted)
            enclosingBlock.Statements.InsertBefore(ifs, s.Detach());
        ifs.Remove();
        removeTrailingThrow?.Remove();
        return true;
    }

    private static void TrimTrailingBareReturn(BlockStatement block)
    {
        if (block.Parent is not (MethodDeclaration or ConstructorDeclaration or Accessor))
            return;
        if (block.Statements.LastOrDefault() is ReturnStatement ret && ret.Expression is null)
            ret.Remove();
    }

    private static List<Statement> ExtractStatements(Statement branch) =>
        branch is BlockStatement b ? [.. b.Statements] : [branch];

    private static bool HasLaterLocalNameConflict(BlockStatement enclosingBlock, IfElseStatement ifs, List<Statement> spliced)
    {
        var declared = new HashSet<string>(StringComparer.Ordinal);
        foreach (var s in spliced)
        {
            if (s is VariableDeclarationStatement d)
                foreach (var v in d.Variables) declared.Add(v.Name);
        }
        if (declared.Count == 0) return false;

        for (var cur = ifs.NextSibling; cur is not null; cur = cur.NextSibling)
        {
            if (AstWalk.HasAny(cur, n => n is VariableInitializer vi && declared.Contains(vi.Name)
                                         || n is IdentifierExpression id && declared.Contains(id.Identifier)))
                return true;
        }
        return false;
    }

    private static bool EndsWithTerminal(Statement branch)
    {
        var stmts = ExtractStatements(branch);
        if (stmts.Count == 0) return false;
        return stmts[^1] is ReturnStatement or GotoStatement or BreakStatement or ContinueStatement or ThrowStatement;
    }

    private static bool EndsWithNestedNullGuard(Statement branch)
    {
        var stmts = ExtractStatements(branch);
        if (stmts.Count == 0 || stmts[^1] is not IfElseStatement nested) return false;
        if (nested.FalseStatement is not null || !IsNullCheck(nested.Condition, expectNotNull: true)) return false;
        return EndsWithTerminal(nested.TrueStatement) || EndsWithNestedNullGuard(nested.TrueStatement);
    }

    private static bool IsThrowNull(Statement? s) => s switch
    {
        ThrowStatement { Expression: NullReferenceExpression } => true,
        BlockStatement { Statements.Count: 1 } b => b.Statements.First() is ThrowStatement { Expression: NullReferenceExpression },
        _ => false,
    };

    internal static bool IsNullCheckPublic(Expression cond, bool expectNotNull) => IsNullCheck(cond, expectNotNull);

    private static bool IsNullCheck(Expression cond, bool expectNotNull)
    {
        cond = Unparen(cond);
        if (!EmptyIfRemover.IsPure(cond)) return false;
        if (cond is BinaryOperatorExpression { Operator: BinaryOperatorType.IsPattern } ip)
        {
            return expectNotNull
                ? ip.Right is UnaryOperatorExpression { Operator: UnaryOperatorType.PatternNot, Expression: NullReferenceExpression }
                : ip.Right is NullReferenceExpression;
        }
        if (cond is BinaryOperatorExpression bin
            && ((expectNotNull && bin.Operator == BinaryOperatorType.InEquality)
                || (!expectNotNull && bin.Operator == BinaryOperatorType.Equality)))
        {
            return IsNullLiteral(bin.Right) || IsNullLiteral(bin.Left);
        }
        return false;
    }

    private static bool IsNullLiteral(Expression? e) => Unparen(e) is NullReferenceExpression;

    [return: NotNullIfNotNull(nameof(e))]
    private static Expression? Unparen(Expression? e)
    {
        while (e is ParenthesizedExpression p) e = p.Expression;
        return e;
    }

    private static bool HasOverloadedEquality(IType type)
    {
        if (type.IsKnownType(KnownTypeCode.String) || type.IsKnownType(KnownTypeCode.Object))
            return false;
        return type.GetMethods(m => m.IsOperator && m.Name is "op_Equality" or "op_Inequality").Any();
    }
}
