using System.Diagnostics.CodeAnalysis;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>
/// Patterns left after the larger rewrites: identifier-shaped pointer types, abstract constructions, null casts, ref
/// returns and arguments, string internals, BCL member references and boolean/static initializers. Each group is
/// independent, so they run in one ordered pass over the collected nodes.
/// </summary>
internal static class CompilePatterns
{
    [return: NotNullIfNotNull(nameof(e))]
    internal static Expression? UnwrapParens(Expression? e) =>
        e is ParenthesizedExpression p ? UnwrapParens(p.Expression) : e;

    internal static bool IsTypeNameInSet(HashSet<string> names, AstType type)
    {
        if (names.Count == 0) return false;
        var name = type switch { SimpleType s => s.Identifier, MemberType m => m.MemberName, _ => "" };
        return !string.IsNullOrEmpty(name) && names.Contains(name);
    }

    internal static bool IsStrictDerivedType(IType derived, IType baseType) =>
        !derived.Equals(baseType) && derived.GetAllBaseTypes().Any(b => b.Equals(baseType));

    internal static bool IsSystemNamespace(string ns) =>
        ns == "System" || ns.StartsWith("System.", StringComparison.Ordinal);

    internal static bool HasAnyMember(IType tType, string memberName)
    {
        if (tType.GetDefinition()?.ParentModule?.Compilation is { } comp)
            return TypeSystemCache.For(comp).GetMembers(tType).Any(mem => mem.Name == memberName);
        return tType.GetMembers(mem => mem.Name == memberName).Any();
    }

    internal static bool HasAccessibleMember(IType tType, string memberName, ITypeDefinition? enclosingTd)
    {
        if (tType.GetDefinition()?.ParentModule?.Compilation is { } comp)
        {
            foreach (var mem in TypeSystemCache.For(comp).GetMembers(tType))
            {
                if (mem.Name != memberName) continue;
                if (mem.Accessibility == Accessibility.Public) return true;
                if (mem.Accessibility is Accessibility.Protected or Accessibility.ProtectedOrInternal
                    && enclosingTd is not null && tType.GetDefinition() is { } td
                    && (enclosingTd.Equals(td) || IsStrictDerivedType(enclosingTd, td)))
                    return true;
            }
            return false;
        }
        return tType.GetMembers(mem => mem.Name == memberName
            && (mem.Accessibility == Accessibility.Public
                || (mem.Accessibility is Accessibility.Protected or Accessibility.ProtectedOrInternal
                    && enclosingTd is not null && tType.GetDefinition() is { } td
                    && (enclosingTd.Equals(td) || IsStrictDerivedType(enclosingTd, td))))).Any();
    }

    internal static IType? InferExprType(Expression? e)
    {
        var unwrapped = UnwrapParens(e);
        var direct = (e?.Annotation<ResolveResult>() ?? unwrapped?.Annotation<ResolveResult>())?.Type
            ?? (unwrapped as CastExpression)?.Type.Annotation<TypeResolveResult>()?.Type
            ?? (unwrapped as DefaultValueExpression)?.Type?.Annotation<TypeResolveResult>()?.Type
            ?? (unwrapped as TypeReferenceExpression)?.Type.Annotation<TypeResolveResult>()?.Type;
        if (direct is not null && direct.Kind != TypeKind.Unknown) return direct;
        if (unwrapped is MemberReferenceExpression innerMr && InferExprType(innerMr.Target) is { } parentT)
        {
            if (parentT.GetDefinition()?.ParentModule?.Compilation is { } pcomp)
                return TypeSystemCache.For(pcomp).TryGetMemberReturnType(parentT, innerMr.MemberName, out var rt) ? rt : null;
            return parentT.GetMembers(m => m.Name == innerMr.MemberName).FirstOrDefault()?.ReturnType;
        }
        return null;
    }

    internal static bool IsBooleanContext(Expression e) => e.Parent switch
    {
        IfElseStatement ifs when ifs.Condition == e => true,
        WhileStatement ws when ws.Condition == e => true,
        DoWhileStatement dws when dws.Condition == e => true,
        ConditionalExpression ce when ce.Condition == e => true,
        UnaryOperatorExpression uo when uo.Operator == UnaryOperatorType.Not && uo.Expression == e => true,
        BinaryOperatorExpression boe when boe.Operator is BinaryOperatorType.ConditionalAnd or BinaryOperatorType.ConditionalOr => true,
        _ => false,
    };

    internal static IType? ArgumentType(InvocationExpression inv, IMethod m, Expression arg) =>
        ArgumentType(inv.Arguments, m.Parameters, arg);

    internal static IType? ArgumentType(AstNodeCollection<Expression> arguments, IReadOnlyList<IParameter> parameters, Expression arg)
    {
        var type = ArgumentParameter(arguments, parameters, arg)?.Type;
        return type is ByReferenceType br ? br.ElementType : type;
    }

    internal static IParameter? ArgumentParameter(AstNodeCollection<Expression> arguments, IReadOnlyList<IParameter> parameters, Expression arg)
    {
        var rawArg = arg;
        if (rawArg is not NamedArgumentExpression)
        {
            foreach (var candidate in arguments)
            {
                if (candidate is NamedArgumentExpression named && ReferenceEquals(named.Expression, arg))
                {
                    rawArg = candidate;
                    break;
                }
            }
        }
        IParameter? parameter = null;
        if (rawArg is NamedArgumentExpression { Name: var name })
        {
            if (string.IsNullOrEmpty(name)) return null;
            parameter = parameters.FirstOrDefault(p => p.Name == name);
            if (parameter is null) return null;
        }
        else
        {
            var idx = arguments.TakeWhile(a => !ReferenceEquals(a, arg)).Count();
            if ((uint)idx >= (uint)parameters.Count) return null;
            parameter = parameters[idx];
        }
        return parameter;
    }
    public static void Apply(SyntaxTree tree, in TreeFlags flags, Func<IMember, bool>? visibleInReference)
    {
        var nodes = PatternNodes.Collect(tree);
        var bcl = BclNodes.Collect(tree);
        foreach (var (_, run) in Steps(nodes, bcl, tree, visibleInReference))
            run();
    }

    /// <summary>
    /// The repairs in the order they run. A repair may expose a node that a later one matches — for example a cast that
    /// becomes a member access — so the order is part of the pass contract and is pinned by a test.
    /// </summary>
    internal static IReadOnlyList<(string Name, Action Run)> Steps(
        PatternNodes nodes, BclNodes bcl, SyntaxTree tree, Func<IMember, bool>? visibleInReference) =>
    [
        (nameof(RepairPointerIdentifiers), () => RepairPointerIdentifiers(nodes.Derefs)),
        (nameof(RepairPointerTypes), () => RepairPointerTypes(nodes.Ptrs)),
        (nameof(RepairAbstractConstructions), () => RepairAbstractConstructions(nodes.AbstractTypeNames, nodes.Oces)),
        (nameof(RepairConstructorBodies), () => RepairConstructorBodies(nodes.Ctors)),
        (nameof(RepairBaseInitializers), () => RepairBaseInitializers(nodes.BaseInits)),
        (nameof(RepairNullCasts), () => RepairNullCasts(nodes.ZeroOrNullCasts)),
        (nameof(RepairAsExpressions), () => RepairAsExpressions(nodes.AsExprs)),
        (nameof(RepairReadonlyAssignments), () => RepairReadonlyAssignments(nodes.ReadonlyPropAssigns)),
        (nameof(RepairInvocations), () => RepairInvocations(nodes.Invocs)),
        (nameof(RepairRefReturns), () => RepairRefReturns(nodes.RefReturns)),
        (nameof(RepairRefArguments), () => RepairRefArguments(nodes.RefRhsAssigns)),
        (nameof(RepairStringInternals), () => RepairStringInternals(nodes.StringFieldMrs)),
        (nameof(PatternBclRepair.RepairInstanceStatements), () => PatternBclRepair.RepairInstanceStatements(bcl.AssignStatements)),
        (nameof(PatternBclRepair.RepairOpenGenericReceivers), () => PatternBclRepair.RepairOpenGenericReceivers(bcl.MemberReferences)),
        (nameof(PatternBclRepair.RepairMemberReferences), () => PatternBclRepair.RepairMemberReferences(bcl.MemberReferences, visibleInReference)),
        (nameof(PatternBclRepair.RepairStaticFieldInitializers), () => PatternBclRepair.RepairStaticFieldInitializers(bcl.StaticVarDecls)),
        (nameof(PatternBclRepair.RepairStaticDefaults), () => PatternBclRepair.RepairStaticDefaults(bcl.StaticDefaults)),
        (nameof(PatternBclRepair.RepairBitNotPatterns), () => PatternBclRepair.RepairBitNotPatterns(bcl.BitNots)),
        (nameof(PatternBclRepair.RepairBooleanCasts), () => PatternBclRepair.RepairBooleanCasts(bcl.BoolCasts)),
        (nameof(PatternBclRepair.RepairFunctionPointerDelegates), () => PatternBclRepair.RepairFunctionPointerDelegates(bcl.FunctionPointerDelegates)),
        (nameof(NormalizeSwitchLabelTypes), () => NormalizeSwitchLabelTypes(tree)),
        (nameof(RenameCollidingEventBackingFields), () => { if (bcl.HasCustomEvents) RenameCollidingEventBackingFields(tree); }),
        (nameof(RemoveBareLambdaStatements), () => RemoveBareLambdaStatements(tree)),
        (nameof(RepairInlinedHashCore), () => RepairInlinedHashCore(tree)),
    ];

    /// <summary>The nodes the repairs run over. The up-front walk keeps every later repair a single flat loop.</summary>
    internal sealed class PatternNodes
    {
        public List<UnaryOperatorExpression> Derefs { get; } = [];
        public List<ComposedType> Ptrs { get; } = [];
        public HashSet<string> AbstractTypeNames { get; } = new(StringComparer.Ordinal);
        public List<ObjectCreateExpression> Oces { get; } = [];
        public List<ConstructorDeclaration> Ctors { get; } = [];
        public List<ConstructorInitializer> BaseInits { get; } = [];
        public List<CastExpression> ZeroOrNullCasts { get; } = [];
        public List<AsExpression> AsExprs { get; } = [];
        public List<AssignmentExpression> ReadonlyPropAssigns { get; } = [];
        public List<AssignmentExpression> RefRhsAssigns { get; } = [];
        public List<InvocationExpression> Invocs { get; } = [];
        public List<VariableDeclarationStatement> VarDecls { get; } = [];
        public List<MethodDeclaration> Methods { get; } = [];
        public List<ReturnStatement> RefReturns { get; } = [];
        public List<MemberReferenceExpression> StringFieldMrs { get; } = [];

        public static PatternNodes Collect(SyntaxTree tree)
        {
            var nodes = new PatternNodes();

            AstWalk.ForEachNode(tree, n =>
            {
                switch (n)
                {
                    case TypeDeclaration td when td.Modifiers.HasFlag(Modifiers.Abstract):
                        nodes.AbstractTypeNames.Add(td.Name);
                        break;
                    case UnaryOperatorExpression { Operator: UnaryOperatorType.Dereference } u:
                        nodes.Derefs.Add(u);
                        break;
                    case ComposedType { PointerRank: > 0 } ct:
                        nodes.Ptrs.Add(ct);
                        break;
                    case ObjectCreateExpression oce:
                        nodes.Oces.Add(oce);
                        break;
                    case ConstructorDeclaration cd when !cd.Modifiers.HasFlag(Modifiers.Static) && cd.Initializer is null:
                        nodes.Ctors.Add(cd);
                        break;
                    case ConstructorInitializer ci when ci.ConstructorInitializerType == ConstructorInitializerType.Base && ci.Arguments.Count > 0:
                        nodes.BaseInits.Add(ci);
                        break;
                    case CastExpression c when c.Expression is NullReferenceExpression || UnwrapParens(c.Expression) is PrimitiveExpression { Value: 0 or 0L }:
                        nodes.ZeroOrNullCasts.Add(c);
                        break;
                    case AsExpression ae:
                        nodes.AsExprs.Add(ae);
                        break;
                    case AssignmentExpression assign:
                        if (assign.Left is MemberReferenceExpression mr && mr.Target is not BaseReferenceExpression)
                            nodes.ReadonlyPropAssigns.Add(assign);
                        if (assign.Right is DirectionExpression { FieldDirection: FieldDirection.Ref, Expression: IdentifierExpression })
                            nodes.RefRhsAssigns.Add(assign);
                        break;
                    case InvocationExpression inv:
                        nodes.Invocs.Add(inv);
                        break;
                    case VariableDeclarationStatement vds:
                        nodes.VarDecls.Add(vds);
                        break;
                    case MethodDeclaration md:
                        nodes.Methods.Add(md);
                        break;
                    case ReturnStatement { Expression: DirectionExpression { FieldDirection: FieldDirection.Ref, Expression: IdentifierExpression } } ret:
                        nodes.RefReturns.Add(ret);
                        break;
                    case MemberReferenceExpression { MemberName: "m_stringLength" or "m_firstChar" } smr:
                        nodes.StringFieldMrs.Add(smr);
                        break;
                }
            });
            return nodes;
        }
    }

    /// <summary>The nodes the BCL repairs run over.</summary>
    internal sealed class BclNodes
    {
        public List<ExpressionStatement> AssignStatements { get; } = [];
        public List<MemberReferenceExpression> MemberReferences { get; } = [];
        public List<VariableDeclarationStatement> StaticVarDecls { get; } = [];
        public List<ObjectCreateExpression> FunctionPointerDelegates { get; } = [];
        public List<DefaultValueExpression> StaticDefaults { get; } = [];
        public List<UnaryOperatorExpression> BitNots { get; } = [];
        public List<CastExpression> BoolCasts { get; } = [];
        public bool HasCustomEvents { get; set; }

        public static BclNodes Collect(SyntaxTree tree)
        {
            var nodes = new BclNodes();
            AstWalk.ForEachNode(tree, n =>
            {
                switch (n)
                {
                    case ExpressionStatement { Expression: AssignmentExpression { Left: MemberReferenceExpression } } bs:
                        nodes.AssignStatements.Add(bs);
                        break;
                    case MemberReferenceExpression mr:
                        nodes.MemberReferences.Add(mr);
                        break;
                    case VariableDeclarationStatement vds when vds.Type?.Annotation<TypeResolveResult>()?.Type.GetDefinition()?.IsStatic == true:
                        nodes.StaticVarDecls.Add(vds);
                        break;
                    case DefaultValueExpression dve when dve.Type?.Annotation<TypeResolveResult>()?.Type.GetDefinition()?.IsStatic == true:
                        nodes.StaticDefaults.Add(dve);
                        break;
                    case UnaryOperatorExpression { Operator: UnaryOperatorType.BitNot } u:
                        nodes.BitNots.Add(u);
                        break;
                    case CastExpression c when c.Expression is IndexerExpression || c.Expression.Annotation<ResolveResult>()?.Type.IsKnownType(KnownTypeCode.Boolean) == true:
                        nodes.BoolCasts.Add(c);
                        break;
                    case CustomEventDeclaration:
                        nodes.HasCustomEvents = true;
                        break;
                    case ObjectCreateExpression oce0 when IsNativeDelegateConstructor(oce0):
                        nodes.FunctionPointerDelegates.Add(oce0);
                        break;
                }
            });
            return nodes;
        }
    }

    /// <summary>
    /// The instance method named <paramref name="name"/> that an unqualified call inside <paramref name="node"/> would
    /// reach through a containing type, or null when the name belongs to the node's own scope (a local, a parameter
    /// or a field) and C# therefore already reads it correctly.
    /// </summary>
    internal static IMethod? OuterInstanceMethod(AstNode node, string name)
    {
        var typeDecl = node.GetParent<TypeDeclaration>();
        if (typeDecl?.GetSymbol() is not ITypeDefinition innermost) return null;
        if (node.Ancestors.FirstOrDefault(a => a is EntityDeclaration) is not EntityDeclaration entity) return null;

        var shadowed = false;
        if (entity is MethodDeclaration method)
            foreach (var parameter in method.Parameters) shadowed |= parameter.Name == name;
        if (entity is ConstructorDeclaration constructor)
            foreach (var parameter in constructor.Parameters) shadowed |= parameter.Name == name;
        AstWalk.Visit<VariableInitializer>(entity, v => shadowed |= v.Name == name);
        AstWalk.Visit<FieldDeclaration>(typeDecl, f =>
        {
            foreach (var v in f.Variables) shadowed |= v.Name == name;
        });
        if (shadowed) return null;

        for (var type = innermost; type is not null; type = type.DeclaringTypeDefinition)
        {
            if (type.Methods.FirstOrDefault(m => !m.IsStatic && m.Name == name) is { } declared) return declared;
            foreach (var baseType in type.GetAllBaseTypes())
                if (baseType.GetDefinition()?.Methods.FirstOrDefault(m => !m.IsStatic && m.Name == name) is { } inherited)
                    return inherited;
        }
        return null;
    }

    internal static DirectionExpression MakeRefDefaultExpr(AstType type)
    {
        var arrCreate = new ArrayCreateExpression();
        if (type is ComposedType ct)
        {
            AstType baseElem = ct.BaseType.Clone();
            if (ct.PointerRank > 0) baseElem = new ComposedType { BaseType = baseElem, PointerRank = ct.PointerRank };
            arrCreate.Type = baseElem;
            arrCreate.Arguments.Add(new PrimitiveExpression(1));
            foreach (var spec in ct.ArraySpecifiers) arrCreate.AdditionalArraySpecifiers.Add((ArraySpecifier)spec.Clone());
        }
        else
        {
            arrCreate.Type = type.Clone();
            arrCreate.Arguments.Add(new PrimitiveExpression(1));
        }
        return new DirectionExpression(FieldDirection.Ref, new IndexerExpression(arrCreate, new PrimitiveExpression(0)));
    }

    internal static bool IsStringTarget(Expression target)
    {
        var u = UnwrapParens(target);
        if ((target.Annotation<ResolveResult>() ?? u.Annotation<ResolveResult>())?.Type.IsKnownType(KnownTypeCode.String) == true)
            return true;
        if (u is CastExpression { Type: PrimitiveType { Keyword: "string" } })
            return true;
        if (u is InvocationExpression { Target: MemberReferenceExpression { MemberName: "Reinterpret" } rmr }
            && IsStringAstType(rmr.TypeArguments.FirstOrDefault()))
            return true;
        return false;
    }

    /// <summary>
    /// The lifted state dispatch narrows a 64-bit snapshot of <c>&lt;&gt;1__state</c> back to the 32-bit field, but the
    /// switch case labels keep their <c>0L</c> form (CS0266). Re-type integral labels to the switch expression's type.
    /// </summary>
    /// <summary>The <c>Delegate(object, native int)</c> IL constructor that has no C# equivalent.</summary>
    internal static bool IsNativeDelegateConstructor(ObjectCreateExpression oce)
    {
        if (oce.Arguments.Count != 2) return false;
        var type = oce.Type.Annotation<TypeResolveResult>()?.Type ?? oce.Annotation<ResolveResult>()?.Type;
        return type is { Kind: TypeKind.Delegate };
    }

    /// <summary>
    /// A named tuple element (<c>arg.cameraManager</c>) is not a member of the underlying <c>ValueTuple</c>: ILSpy
    /// names the access from the element names, and the missing-member fallbacks below would replace the whole access
    /// with a literal, taking the receiver with it (<c>0.InCamera(...)</c>). The positional field always exists, so
    /// the access is renamed to it — valid whether or not the tuple type itself is printed with names.
    /// </summary>
    internal static bool RewriteTupleElement(TupleType tuple, MemberReferenceExpression access)
    {
        var names = tuple.ElementNames;
        for (var i = 0; i < names.Length && i < 7; i++)
        {
            if (names[i] != access.MemberName) continue;
            access.MemberName = "Item" + (i + 1);
            access.RemoveAnnotations<ResolveResult>();
            return true;
        }
        return false;
    }

    /// <summary>The access already uses the underlying positional field, which exists on every tuple.</summary>
    internal static bool IsTuplePositional(TupleType tuple, string member) =>
        member.Length > 4 && member.StartsWith("Item", StringComparison.Ordinal)
        && int.TryParse(member.AsSpan(4), out var position)
        && position >= 1 && position <= tuple.Cardinality;

    internal static bool TryRemapInaccessibleBinding(InvocationExpression parentInv, MemberReferenceExpression mr, IMember member, ITypeDefinition declTd)
    {
        // The standard dispose pattern inlined into a caller prints as a call to
        // the protected Dispose(bool) with a literal true. The public
        // parameterless Dispose() is exactly that call plus finalizer
        // suppression, so respell it; Dispose(false) (finalizer path, managed
        // state must not be touched) and a non-literal argument decline.
        if (member is IMethod { Name: "Dispose", IsStatic: false } dispose
            && dispose.Parameters.Count == 1
            && dispose.Parameters[0].Type.IsKnownType(KnownTypeCode.Boolean)
            && parentInv.Arguments.Count == 1
            && UnwrapParens(parentInv.Arguments.First()) is PrimitiveExpression { Value: true }
            && declTd.GetAllBaseTypes().Append(declTd).Any(t =>
                t.GetMethods(m => m.Name == "Dispose" && m.Parameters.Count == 0
                    && m.Accessibility == Accessibility.Public).Any()))
        {
            mr.MemberName = "Dispose";
            parentInv.Arguments.Clear();
            return true;
        }

        // Dictionary.FindEntry(key) sign-tested inline is the internal
        // spelling of ContainsKey: >= 0 / > -1 / != -1 is found,
        // < 0 / == -1 / <= -1 is missing. Other comparisons decline.
        if (member is IMethod { Name: "FindEntry", IsStatic: false } findEntry
            && !EnvSwitches.IsOn(EnvSwitches.NoFindEntryWrapper)
            && declTd.Name == "Dictionary" && declTd.TypeArguments.Count == 2
            && declTd.Namespace == "System.Collections.Generic"
            && findEntry.Parameters.Count == 1
            && findEntry.ReturnType.IsKnownType(KnownTypeCode.Int32)
            && parentInv.Arguments.Count == 1
            && mr.TypeArguments.Count == 0
            && FindEntryComparison(parentInv) is { } signTest)
        {
            var (comparison, found, declToRemove) = signTest;
            var containsKey = declTd.GetMethods(m => m.Name == "ContainsKey"
                && !m.IsStatic && m.Parameters.Count == 1
                && m.ReturnType.IsKnownType(KnownTypeCode.Boolean)
                && m.Accessibility == Accessibility.Public).FirstOrDefault();
            if (containsKey is null) return false;
            if (parentInv.Arguments.First() is NamedArgumentExpression named
                && named.Name != containsKey.Parameters[0].Name)
                return false;
            mr.MemberName = "ContainsKey";
            mr.RemoveAnnotations<MemberResolveResult>();
            parentInv.RemoveAnnotations<InvocationResolveResult>();
            parentInv.Detach();
            comparison.ReplaceWith(found
                ? parentInv
                : new UnaryOperatorExpression(UnaryOperatorType.Not, parentInv));
            declToRemove?.Remove();
            Diagnostics.ShapeCounters.Hit("dictionary-wrapper:findentry-containskey");
            return true;
        }

        // Inline sign test, or an assigned local whose sole read is the
        // sign test in the immediately following statement.
        static (BinaryOperatorExpression Comparison, bool Found, Statement? Decl)? FindEntryComparison(
            InvocationExpression inv)
        {
            if (inv.Parent is BinaryOperatorExpression inline
                && SignTestPolarity(inline, inv) is { } inlineFound)
                return (inline, inlineFound, null);
            if (inv.Parent is not VariableInitializer variable
                || variable.Parent is not VariableDeclarationStatement decl
                || decl.Variables.Count != 1
                || decl.Parent is not BlockStatement block)
                return null;
            var statements = block.Statements.ToList();
            var index = statements.IndexOf(decl);
            if (index < 0 || index + 1 >= statements.Count) return null;
            var next = statements[index + 1];
            var comparisons = next.Descendants.OfType<BinaryOperatorExpression>()
                .Where(c => (c.Left is IdentifierExpression li && li.Identifier == variable.Name)
                    || (c.Right is IdentifierExpression ri && ri.Identifier == variable.Name))
                .ToList();
            if (comparisons.Count != 1) return null;
            var comparison = comparisons[0];
            var operand = comparison.Left is IdentifierExpression ? comparison.Left : comparison.Right;
            if (SignTestPolarity(comparison, operand) is not { } found) return null;
            // The call was unconditional; it must not become conditional.
            for (AstNode? n = comparison; n is not null && n != next; n = n.Parent)
            {
                if (n.Parent is BinaryOperatorExpression { Operator: BinaryOperatorType.ConditionalAnd
                        or BinaryOperatorType.ConditionalOr } conditional
                    && conditional.Right == n)
                    return null;
                if (n.Parent is ConditionalExpression conditionalExpr
                    && conditionalExpr.Condition != n)
                    return null;
            }
            // Sole read of the local in the enclosing method body.
            var methodBody = inv.GetParent<MethodDeclaration>()?.Body
                ?? inv.GetParent<ConstructorDeclaration>()?.Body;
            if (methodBody is null) return null;
            var reads = methodBody.Descendants.OfType<IdentifierExpression>()
                .Where(id => id.Identifier == variable.Name).ToList();
            if (reads.Count != 1 || reads[0] != operand) return null;
            return (comparison, found, decl);
        }

        static bool? SignTestPolarity(BinaryOperatorExpression comparison, Expression inv)
        {
            var (other, mirrored) = comparison.Left == inv
                ? (comparison.Right, false)
                : comparison.Right == inv ? (comparison.Left, true) : (null, false);
            if (other is null || UnwrapParens(other) is not PrimitiveExpression { Value: int constant })
                return null;
            var op = comparison.Operator;
            if (mirrored)
                op = op switch
                {
                    BinaryOperatorType.GreaterThan => BinaryOperatorType.LessThan,
                    BinaryOperatorType.GreaterThanOrEqual => BinaryOperatorType.LessThanOrEqual,
                    BinaryOperatorType.LessThan => BinaryOperatorType.GreaterThan,
                    BinaryOperatorType.LessThanOrEqual => BinaryOperatorType.GreaterThanOrEqual,
                    _ => op,
                };
            return (op, constant) switch
            {
                (BinaryOperatorType.GreaterThanOrEqual, 0) => true,
                (BinaryOperatorType.GreaterThan, -1) => true,
                (BinaryOperatorType.InEquality, -1) => true,
                (BinaryOperatorType.LessThan, 0) => false,
                (BinaryOperatorType.Equality, -1) => false,
                (BinaryOperatorType.LessThanOrEqual, -1) => false,
                _ => null,
            };
        }

        // Dictionary.TryInsert(key, value, behaviour) is the internal
        // spelling an inlined public wrapper leaves behind. The literal
        // behaviour is the discriminator: ThrowOnExisting is Add,
        // None is TryAdd, OverwriteExisting is the indexer setter.
        // Add and the indexer setter return void/value, so their
        // respell requires the bool result to be discarded; TryAdd
        // returns the same bool. A computed behaviour declines.
        if (member is IMethod { Name: "TryInsert", IsStatic: false } tryInsert
            && declTd.Name == "Dictionary" && declTd.TypeArguments.Count == 2
            && declTd.Namespace == "System.Collections.Generic"
            && tryInsert.Parameters.Count == 3
            && parentInv.Arguments.Count == 3
            && TryUnwrapTryInsertArguments(parentInv, tryInsert, out var insertArgs)
            && BehaviourName(UnwrapParens(insertArgs[2]), tryInsert) is { } behaviourName)
        {
            var discarded = parentInv.Parent is ExpressionStatement;
            switch (behaviourName)
            {
                case "ThrowOnExisting" when discarded
                    && declTd.GetMethods(m => m.Name == "Add" && m.Parameters.Count == 2).Any():
                    mr.MemberName = "Add";
                    mr.RemoveAnnotations<MemberResolveResult>();
                    parentInv.RemoveAnnotations<InvocationResolveResult>();
                    parentInv.Arguments.Clear();
                    parentInv.Arguments.Add(insertArgs[0].Detach());
                    parentInv.Arguments.Add(insertArgs[1].Detach());
                    return true;
                // TryAdd does not exist on older profiles; respell only
                // when the bound dictionary definition declares it.
                case "None" when declTd.GetMethods(
                    m => m.Name == "TryAdd" && m.Parameters.Count == 2).Any():
                    mr.MemberName = "TryAdd";
                    mr.RemoveAnnotations<MemberResolveResult>();
                    parentInv.RemoveAnnotations<InvocationResolveResult>();
                    parentInv.Arguments.Clear();
                    parentInv.Arguments.Add(insertArgs[0].Detach());
                    parentInv.Arguments.Add(insertArgs[1].Detach());
                    return true;
                case "OverwriteExisting" when discarded:
                    parentInv.ReplaceWith(new AssignmentExpression(
                        new IndexerExpression(mr.Target.Detach(), insertArgs[0].Detach()),
                        insertArgs[1].Detach()));
                    return true;
                default:
                    return false;
            }
        }

        // Named arguments in canonical order unwrap one layer; labels
        // must match the metadata parameter names. Reordered, nested or
        // direction-wrapped arguments decline without mutation.
        static bool TryUnwrapTryInsertArguments(InvocationExpression inv, IMethod tryInsert,
            out List<Expression> args)
        {
            args = new List<Expression>(3);
            for (var i = 0; i < 3; i++)
            {
                var arg = inv.Arguments.ElementAt(i);
                if (arg is NamedArgumentExpression named)
                {
                    if (string.IsNullOrEmpty(tryInsert.Parameters[i].Name)
                        || named.Name != tryInsert.Parameters[i].Name
                        || named.Expression is NamedArgumentExpression)
                        return false;
                    arg = named.Expression;
                }
                if (arg is DirectionExpression) return false;
                args.Add(arg);
            }
            return true;
        }

        static string? BehaviourName(Expression behaviour, IMethod tryInsert)
        {
            switch (behaviour)
            {
                case MemberReferenceExpression memberRef
                    when memberRef.MemberName is "None" or "OverwriteExisting" or "ThrowOnExisting":
                    // Verify the member's declaring type is the behaviour
                    // enum when annotated; unannotated, the target
                    // spelling must name it.
                    var annotated = memberRef.Annotation<MemberResolveResult>()?.Member
                        ?.DeclaringTypeDefinition;
                    if (annotated is not null)
                        return annotated.Equals(tryInsert.Parameters[2].Type.GetDefinition())
                            ? memberRef.MemberName
                            : null;
                    return memberRef.Target.ToString().EndsWith(
                        "InsertionBehavior", StringComparison.Ordinal)
                        ? memberRef.MemberName
                        : null;
                case CastExpression cast
                    when cast.Type.ToString().EndsWith("InsertionBehavior", StringComparison.Ordinal)
                        || cast.Type.ToString() is "int" or "long" or "System.Int32" or "System.Int64":
                    return BehaviourName(UnwrapParens(cast.Expression), tryInsert);
                case PrimitiveExpression { Value: int or long } primitive:
                    // Derive the numeric mapping from the behaviour enum's
                    // own metadata rather than hard-coding values.
                    var enumDef = tryInsert.Parameters[2].Type.GetDefinition();
                    if (enumDef is null) return null;
                    var value = Convert.ToInt64(primitive.Value);
                    foreach (var field in enumDef.GetFields())
                        if (field.IsConst && field.GetConstantValue() is int or long or uint or ulong or short or ushort or byte or sbyte
                            && Convert.ToInt64(field.GetConstantValue()) == value
                            && field.Name is "None" or "OverwriteExisting" or "ThrowOnExisting")
                            return field.Name;
                    return null;
                default:
                    return null;
            }
        }

        var name = member.Name;
        string? propName = null;
        var isSet = false;
        if (name.StartsWith("Set", StringComparison.Ordinal) && name.Length > 3) { propName = name[3..]; isSet = true; }
        else if (name.StartsWith("Get", StringComparison.Ordinal) && name.Length > 3) { propName = name[3..]; }
        else if (name.StartsWith("set_", StringComparison.Ordinal) && name.EndsWith("_Injected", StringComparison.Ordinal) && name.Length > 13)
        { propName = name[4..^9]; isSet = true; }
        else if (name.StartsWith("get_", StringComparison.Ordinal) && name.EndsWith("_Injected", StringComparison.Ordinal) && name.Length > 13)
        { propName = name[4..^9]; }
        if (propName is null) return false;

        var prop = declTd.GetProperties(p => p.Name.Equals(propName, StringComparison.OrdinalIgnoreCase)).FirstOrDefault();
        if (prop is null || prop.IsStatic) return false;

        static bool IsPointerLike(IType? t) => t is not null
            && (t.IsKnownType(KnownTypeCode.IntPtr) || t.IsKnownType(KnownTypeCode.UIntPtr)
                || t.Kind is TypeKind.NInt or TypeKind.NUInt or TypeKind.Pointer);

        var args = parentInv.Arguments.ToList();
        if (member.IsStatic)
        {
            if (member is IMethod sm && (sm.Parameters.Count == 0 || IsPointerLike(sm.Parameters[0].Type)))
                return false;
            if (args.Count > 0 && IsPointerLike(args[0].Annotation<ResolveResult>()?.Type))
                return false;
        }
        static Expression UnwrapArgument(Expression e) => e switch
        {
            NamedArgumentExpression named => UnwrapArgument(named.Expression),
            DirectionExpression dir => UnwrapArgument(dir.Expression),
            _ => e.Detach(),
        };
        static bool IsOutArgument(Expression e) => e switch
        {
            NamedArgumentExpression named => IsOutArgument(named.Expression),
            DirectionExpression dir => dir.FieldDirection == FieldDirection.Out,
            _ => false,
        };
        if (isSet && prop.CanSet && prop.Setter?.Accessibility == Accessibility.Public)
        {
            if (member is IMethod setter && setter.Parameters.Count > 0
                && IsPointerLike(setter.Parameters[^1].Type) && !IsPointerLike(prop.ReturnType)) return false;
            if (member.IsStatic && args.Count == 2)
            {
                if (IsOutArgument(args[1])) return false;
                parentInv.ReplaceWith(new AssignmentExpression(new MemberReferenceExpression(UnwrapArgument(args[0]), prop.Name), UnwrapArgument(args[1])));
                return true;
            }
            if (!member.IsStatic && args.Count == 1)
            {
                if (IsOutArgument(args[0])) return false;
                parentInv.ReplaceWith(new AssignmentExpression(new MemberReferenceExpression(mr.Target.Detach(), prop.Name), UnwrapArgument(args[0])));
                return true;
            }
        }
        else if (!isSet && prop.CanGet && prop.Getter?.Accessibility == Accessibility.Public)
        {
            if (IsPointerLike(member.ReturnType) && !IsPointerLike(prop.ReturnType))
                return false;
            if (member.IsStatic && args.Count == 1)
            {
                parentInv.ReplaceWith(new MemberReferenceExpression(UnwrapArgument(args[0]), prop.Name));
                return true;
            }
            if (!member.IsStatic && args.Count == 0)
            {
                parentInv.ReplaceWith(new MemberReferenceExpression(mr.Target.Detach(), prop.Name));
                return true;
            }
        }
        return false;
    }

    internal static bool HasOnesComplementOperator(IType type)
    {
        if (type.GetDefinition()?.ParentModule?.Compilation is { } comp)
        {
            foreach (var m in TypeSystemCache.For(comp).GetMembers(type))
                if (m is IMethod && m.Name == "op_OnesComplement") return true;
            return false;
        }
        return type.GetMethods(m => m.Name == "op_OnesComplement").Any();
    }

    internal static void NormalizeSwitchLabelTypes(SyntaxTree tree)
    {
        foreach (var sw in AstWalk.Collect<SwitchStatement>(tree))
        {
            if (sw.Expression is null || sw.Expression.Annotation<ResolveResult>()?.Type is not { Kind: not TypeKind.Unknown } exprType)
                continue;
            string? keyword = exprType.IsKnownType(KnownTypeCode.Int32) ? "int"
                : exprType.IsKnownType(KnownTypeCode.UInt32) ? "uint"
                : exprType.IsKnownType(KnownTypeCode.Int16) ? "short"
                : exprType.IsKnownType(KnownTypeCode.UInt16) ? "ushort"
                : exprType.IsKnownType(KnownTypeCode.Byte) ? "byte"
                : exprType.IsKnownType(KnownTypeCode.SByte) ? "sbyte"
                : null;
            if (keyword is null) continue;
            foreach (var sec in sw.SwitchSections)
            {
                foreach (var label in sec.CaseLabels)
                {
                    if (label.Expression is not PrimitiveExpression pe) continue;
                    var value = pe.Value is ulong ul ? unchecked((long)ul) : pe.Value;
                    if (value is not long l) continue;
                    label.Expression = new PrimitiveExpression(keyword switch
                    {
                        "int" => unchecked((int)l),
                        "uint" => unchecked((uint)l),
                        "short" => unchecked((short)l),
                        "ushort" => unchecked((ushort)l),
                        "byte" => unchecked((byte)l),
                        _ => unchecked((sbyte)l),
                    });
                }
            }
        }
    }

    internal static void RenameCollidingEventBackingFields(SyntaxTree tree)
    {
        foreach (var td in AstWalk.Collect<TypeDeclaration>(tree))
        {
            var customEvents = td.Members.OfType<CustomEventDeclaration>().Select(e => e.Name).ToHashSet(StringComparer.Ordinal);
            if (customEvents.Count == 0) continue;

            var taken = td.Members.SelectMany(m => m switch
            {
                FieldDeclaration f => f.Variables.Select(v => v.Name),
                _ => [m.Name],
            }).Where(n => !string.IsNullOrEmpty(n)).ToHashSet(StringComparer.Ordinal);

            void RewriteEventFieldRefs(string evName, string backing)
            {
                var ids = new List<IdentifierExpression>();
                var mrs = new List<MemberReferenceExpression>();
                AstWalk.ForEachNode(td, n =>
                {
                    if (n is IdentifierExpression id && id.Identifier == evName) ids.Add(id);
                    else if (n is MemberReferenceExpression mr && mr.MemberName == evName) mrs.Add(mr);
                });

                foreach (var id in ids)
                {
                    if (id.GetParent<TypeDeclaration>() != td) continue;
                    if (HasLocalOrParam(id, evName)) continue;
                    var inAccessor = id.GetParent<CustomEventDeclaration>() is { } ced && ced.Name == evName;
                    if (!inAccessor && id.Parent is AssignmentExpression ae && ae.Left == id
                        && ae.Operator is AssignmentOperatorType.Add or AssignmentOperatorType.Subtract)
                        continue;
                    id.Identifier = backing;
                }

                foreach (var mr in mrs)
                {
                    if (mr.GetParent<TypeDeclaration>() != td) continue;
                    var tdSym = td.GetSymbol() as ITypeDefinition;
                    var isOwnTarget = mr.Target is ThisReferenceExpression
                        || (mr.Target is TypeReferenceExpression tre
                            && (tre.Type is SimpleType st && st.Identifier == td.Name
                                || tre.Type is MemberType mt && mt.MemberName == td.Name))
                        || (mr.Target.Annotation<ResolveResult>()?.Type.GetDefinition() is { } tgtDef
                            && (tdSym is not null ? Equals(tgtDef, tdSym) : tgtDef.Name == td.Name));
                    if (!isOwnTarget) continue;
                    var inAccessor = mr.GetParent<CustomEventDeclaration>() is { } ced && ced.Name == evName;
                    if (!inAccessor && mr.Parent is AssignmentExpression ae && ae.Left == mr
                        && ae.Operator is AssignmentOperatorType.Add or AssignmentOperatorType.Subtract)
                        continue;
                    mr.MemberName = backing;
                }
            }

            foreach (var fd in td.Members.OfType<FieldDeclaration>().ToList())
            {
                foreach (var variable in fd.Variables)
                {
                    var name = variable.Name;
                    if (customEvents.Contains(name))
                    {
                        var backing = $"_backing_{name}";
                        while (!taken.Add(backing)) backing = "_" + backing;
                        variable.Name = backing;
                        RewriteEventFieldRefs(name, backing);
                    }
                    else if (name.StartsWith("m_", StringComparison.Ordinal) && customEvents.Contains(name[2..]))
                    {
                        RewriteEventFieldRefs(name[2..], name);
                    }
                }
            }
        }
    }

    private static bool IsStringAstType(AstType? type) => type switch
    {
        PrimitiveType { Keyword: "string" } => true,
        SimpleType { TypeArguments.Count: 0, Identifier: "String" or "string" } => true,
        MemberType { TypeArguments.Count: 0, MemberName: "String", Target: SimpleType { TypeArguments.Count: 0, Identifier: "System" or "global::System" } or MemberType { MemberName: "System", Target: SimpleType { Identifier: "global" } } } => true,
        _ => false,
    };

    private static bool HasLocalOrParam(IdentifierExpression id, string name)
    {
        for (AstNode? cur = id.Parent; cur is not null && cur is not TypeDeclaration; cur = cur.Parent)
        {
            if (cur is MethodDeclaration m && m.Parameters.Any(p => p.Name == name)) return true;
            if (cur is ConstructorDeclaration c && c.Parameters.Any(p => p.Name == name)) return true;
            if (cur is Accessor acc && name == "value") return true;
            if (cur is LambdaExpression lam && lam.Parameters.Any(p => p.Name == name)) return true;
            if (cur is AnonymousMethodExpression anon && anon.Parameters.Any(p => p.Name == name)) return true;
            if (cur is BlockStatement bs && bs.Statements.OfType<VariableDeclarationStatement>().Any(v => v.Variables.Any(vi => vi.Name == name)))
                return true;
        }
        return false;
    }

    private static void RepairPointerIdentifiers(List<UnaryOperatorExpression> derefs)
    {
        if (derefs is not null)
        {
            foreach (var u in derefs)
            {
                if (u.Parent is null || UnwrapParens(u.Expression) is not CastExpression { Type: ComposedType { PointerRank: > 0, BaseType: SimpleType bst } }) continue;
                if (string.IsNullOrEmpty(bst.Identifier) || IdentifierEscaper.Escape(bst.Identifier) == "_")
                    u.ReplaceWith(new PrimitiveExpression(0));
            }
        }
    }

    private static void RepairPointerTypes(List<ComposedType> ptrs)
    {
        if (ptrs is not null)
        {
            foreach (var ct in ptrs)
                if (ct.PointerRank > 0 && ct.BaseType is SimpleType bst && (string.IsNullOrEmpty(bst.Identifier) || IdentifierEscaper.Escape(bst.Identifier) == "_"))
                    ct.BaseType = new PrimitiveType("void");
        }
    }

    private static void RepairAbstractConstructions(HashSet<string> abstractTypeNames, List<ObjectCreateExpression> oces)
    {
        foreach (var oce in oces)
        {
            if (oce.Parent is null) continue;
            var def = oce.Annotation<ResolveResult>()?.Type.GetDefinition() ?? oce.Type.Annotation<TypeResolveResult>()?.Type.GetDefinition();
            var isAbstract = def?.IsAbstract == true || IsTypeNameInSet(abstractTypeNames, oce.Type);
            if (!isAbstract) continue;
            AstNode a = oce;
            while (a.Parent is ParenthesizedExpression paren) a = paren;
            if (a.Parent is CastExpression outerCast && oce.Arguments.Count == 0
                && outerCast.Annotation<ResolveResult>()?.Type is { } outerT
                && outerT.GetDefinition() is { IsAbstract: false }
                && outerT.GetConstructors().Any(c => !c.IsStatic && c.Accessibility != Accessibility.Private && c.Parameters.All(p => p.IsOptional)))
            {
                outerCast.ReplaceWith(new ObjectCreateExpression(outerCast.Type.Clone()));
            }
            else
            {
                oce.ReplaceWith(new InvocationExpression(
                    NativeIntrinsicsAst.ReinterpretReference(oce.Type.Clone()),
                    new ObjectCreateExpression(new PrimitiveType("object"))));
            }
        }
    }

    private static void RepairConstructorBodies(List<ConstructorDeclaration> ctors)
    {
        var astBuilder = new TypeSystemAstBuilder();
        foreach (var ctor in ctors)
        {
            if (ctor.Modifiers.HasFlag(Modifiers.Static) || ctor.Initializer is not null) continue;
            var td = ctor.GetParent<TypeDeclaration>();
            var resolvedType = td?.Annotation<TypeResolveResult>()?.Type ?? td?.GetSymbol() as IType;
            var baseType = resolvedType?.DirectBaseTypes.FirstOrDefault(b => b.Kind == TypeKind.Class && !b.IsKnownType(KnownTypeCode.Object));
            if (baseType is null) continue;
            var ctorDefs = baseType.GetConstructors().Where(c => !c.IsStatic).ToList();
            if (ctorDefs.Count == 0 || ctorDefs.Any(c => c.Accessibility != Accessibility.Private && c.Parameters.All(p => p.IsOptional))) continue;
            var chosen = ctorDefs
                .Where(c => c.Accessibility != Accessibility.Private && c.Parameters.All(p => p.ReferenceKind == ReferenceKind.None))
                .OrderBy(c => c.Parameters.Count)
                .FirstOrDefault()
                ?? ctorDefs.Where(c => c.Accessibility != Accessibility.Private).OrderBy(c => c.Parameters.Count).FirstOrDefault();
            if (chosen is null || chosen.Parameters.Count == 0) continue;
            var init = new ConstructorInitializer { ConstructorInitializerType = ConstructorInitializerType.Base };
            var ok = true;
            foreach (var p in chosen.Parameters)
            {
                if (p.ReferenceKind is ReferenceKind.Out or ReferenceKind.Ref) { ok = false; break; }
                var pt = p.Type is ByReferenceType br ? br.ElementType : p.Type;
                init.Arguments.Add(new DefaultValueExpression(astBuilder.ConvertType(pt)));
            }
            if (ok) ctor.Initializer = init;
        }
    }

    private static void RepairBaseInitializers(List<ConstructorInitializer> baseInits)
    {
        foreach (var ci in baseInits)
        {
            if (ci.Arguments.Count == 0 || ci.Parent is not ConstructorDeclaration cd) continue;
            var td = cd.GetParent<TypeDeclaration>();
            var resolvedType = td?.Annotation<TypeResolveResult>()?.Type ?? td?.GetSymbol() as IType;
            var baseType = resolvedType?.DirectBaseTypes.FirstOrDefault(b => b.Kind == TypeKind.Class && !b.IsKnownType(KnownTypeCode.Object));
            var matchingCtors = baseType?.GetConstructors()
                .Where(c => !c.IsStatic && c.Accessibility != Accessibility.Private && c.Parameters.Count == ci.Arguments.Count)
                .ToList();
            if (matchingCtors is null || matchingCtors.Count == 0) continue;
            var argsList = ci.Arguments.ToList();
            for (var i = 0; i < argsList.Count; i++)
            {
                if (argsList[i] is not CastExpression ce) continue;
                var innerT = ce.Expression.Annotation<ResolveResult>()?.Type;
                var castT = ce.Annotation<ResolveResult>()?.Type ?? ce.Type.Annotation<TypeResolveResult>()?.Type;
                if (innerT is null || castT is null || !IsStrictDerivedType(innerT, castT)) continue;
                var unwrapAll = matchingCtors.All(c =>
                {
                    var pt = c.Parameters[i].Type;
                    return (innerT.Equals(pt) || IsStrictDerivedType(innerT, pt)) && IsStrictDerivedType(pt, castT);
                });
                if (unwrapAll) ce.ReplaceWith(ce.Expression.Detach());
            }
        }
    }

    private static void RepairNullCasts(List<CastExpression> zeroOrNullCasts)
    {
        foreach (var cast in zeroOrNullCasts)
        {
            if (cast.Parent is null) continue;
            var ct = cast.Annotation<ResolveResult>()?.Type ?? cast.Type.Annotation<TypeResolveResult>()?.Type;
            if (cast.Expression is NullReferenceExpression)
            {
                var isValueTypeCast = (ct is { IsReferenceType: false } && ct.FullName != "System.Nullable" && cast.Type is not ComposedType { HasNullableSpecifier: true })
                    || cast.Type is PrimitiveType { Keyword: not ("string" or "object") } or SimpleType { Identifier: "nint" or "nuint" };
                if (isValueTypeCast)
                {
                    cast.ReplaceWith(new DefaultValueExpression(cast.Type.Clone()));
                    continue;
                }
            }
            if (UnwrapParens(cast.Expression) is PrimitiveExpression { Value: 0 or 0L }
                && ct is { Kind: TypeKind.Struct }
                && ct.GetDefinition()?.KnownTypeCode is null or KnownTypeCode.None
                && ct.FullName != "System.Nullable")
            {
                cast.ReplaceWith(new DefaultValueExpression(cast.Type.Clone()));
            }
        }
    }

    private static void RepairAsExpressions(List<AsExpression> asExprs)
    {
        foreach (var ae in asExprs)
        {
            if (ae.Parent is null) continue;
            var srcT = ae.Expression.Annotation<ResolveResult>()?.Type
                ?? (ae.Expression is ThisReferenceExpression ? ae.GetParent<TypeDeclaration>()?.GetSymbol() as IType : null);
            var dstT = ae.Type.Annotation<TypeResolveResult>()?.Type;
            if (srcT is { Kind: TypeKind.Class or TypeKind.Array } && dstT is { Kind: TypeKind.Class }
                    && !srcT.IsKnownType(KnownTypeCode.Object) && !dstT.IsKnownType(KnownTypeCode.Object)
                    && !srcT.Equals(dstT) && !IsStrictDerivedType(srcT, dstT) && !IsStrictDerivedType(dstT, srcT)
                || srcT is { Kind: TypeKind.Struct } && srcT.GetDefinition() is { IsByRefLike: false }
                    && dstT is { Kind: TypeKind.Interface } && !IsStrictDerivedType(srcT, dstT))
            {
                ae.Expression = new CastExpression(new PrimitiveType("object"), ae.Expression.Detach());
            }
        }
    }

    private static void RepairReadonlyAssignments(List<AssignmentExpression> readonlyPropAssigns)
    {
        var astBuilder = new TypeSystemAstBuilder();
        foreach (var assign in readonlyPropAssigns)
        {
            if (assign.Parent is null || assign.Left is not MemberReferenceExpression mr || mr.Target is BaseReferenceExpression) continue;
            var targetType = mr.Target.Annotation<ResolveResult>()?.Type;
            var targetTd = targetType?.GetDefinition();
            if (targetType is null || targetTd is null) continue;
            if (!targetTd.Properties.Any(p => p.Name == mr.MemberName && !p.CanSet && !p.IsStatic)) continue;
            var baseOwner = targetType.GetAllBaseTypes()
                .Where(b => b.Kind == TypeKind.Class && b.GetDefinition() is { } bd && !bd.Equals(targetTd))
                .FirstOrDefault(b => b.GetDefinition()!.Fields.Any(f => !f.IsStatic && f.Name == mr.MemberName)
                    || b.GetDefinition()!.Properties.Any(p => !p.IsStatic && p.CanSet && p.Name == mr.MemberName));
            if (baseOwner is not null)
                mr.Target = new ParenthesizedExpression(new CastExpression(astBuilder.ConvertType(baseOwner), mr.Target.Detach()));
        }
    }

    private static void RepairInvocations(List<InvocationExpression> invocs)
    {
        var astBuilder = new TypeSystemAstBuilder();
        foreach (var inv in invocs)
        {
            if (inv.Parent is null) continue;
            var isNullTarget = UnwrapParens(inv.Target) is NullReferenceExpression;
            var isNonDelegateTarget = !isNullTarget
                && inv.Target is IdentifierExpression or MemberReferenceExpression
                && inv.Annotation<InvocationResolveResult>() is null
                && inv.Target.Annotation<ResolveResult>()?.Type is { } tgtT
                && tgtT.Kind is TypeKind.Class or TypeKind.Struct or TypeKind.Enum or TypeKind.Array or TypeKind.Interface
                && tgtT.FullName is not ("System.Delegate" or "System.MulticastDelegate");
            if (isNullTarget || isNonDelegateTarget)
            {
                if (inv.Parent is ExpressionStatement es)
                    es.Remove();
                else if (inv.Annotation<ResolveResult>()?.Type is { Kind: not TypeKind.Unknown } rt && !rt.IsKnownType(KnownTypeCode.Void))
                    inv.ReplaceWith(new DefaultValueExpression(astBuilder.ConvertType(rt)));
                else if (inv.Parent is UnaryOperatorExpression { Operator: UnaryOperatorType.Not } or IfElseStatement or WhileStatement or DoWhileStatement or BinaryOperatorExpression { Operator: BinaryOperatorType.ConditionalAnd or BinaryOperatorType.ConditionalOr })
                    inv.ReplaceWith(new PrimitiveExpression(false));
                else
                    inv.ReplaceWith(new PrimitiveExpression(0));
                continue;
            }

            if (inv.Target is not IdentifierExpression id) continue;
            var im = inv.Annotation<InvocationResolveResult>()?.Member as IMethod;
            // Code inlined into a display class carries no resolve result, and a call the inlined body made on its own
            // `this` then prints unqualified — which in the display class names a member of the *outer* type instead
            // (CS0120). Resolve the name structurally in that case and repair it the same way.
            im ??= OuterInstanceMethod(inv, id.Identifier);
            if (im is not { IsStatic: false, DeclaringTypeDefinition: { } declTd }) continue;
            if (declTd.Kind == TypeKind.Delegate || im.Name != id.Identifier) continue;
            var enclosingTdDecl = inv.GetParent<TypeDeclaration>();
            var enclosingTd = enclosingTdDecl?.GetSymbol() as ITypeDefinition;
            var hasNoThis = false;
            if (enclosingTdDecl is not null)
            {
                for (AstNode? a = inv.Parent; a is not null && a != enclosingTdDecl; a = a.Parent)
                {
                    if (a is EntityDeclaration ed && (ed.Modifiers.HasFlag(Modifiers.Static) || ed is FieldDeclaration))
                    {
                        hasNoThis = true;
                        break;
                    }
                }
            }
            if (hasNoThis)
            {
                var mr2 = new MemberReferenceExpression(new DefaultValueExpression(astBuilder.ConvertType(im.DeclaringType)), id.Identifier);
                foreach (var ta in id.TypeArguments.ToList()) mr2.TypeArguments.Add(ta.Detach());
                id.ReplaceWith(mr2);
            }
            else if (enclosingTd is not null && enclosingTdDecl is not null
                && !enclosingTd.Equals(declTd) && !enclosingTd.GetAllBaseTypes().Any(b => b.GetDefinition()?.Equals(declTd) == true))
            {
                var thisFieldName = enclosingTdDecl.Members.OfType<FieldDeclaration>()
                    .SelectMany(f => f.Variables.Select(v => (f, v.Name)))
                    .Where(fv => fv.Name is "<>4__this" or "__4__this"
                        && (fv.f.ReturnType.Annotation<TypeResolveResult>()?.Type is not { } ft
                            || ft.GetDefinition()?.Equals(declTd) == true
                            || ft.GetAllBaseTypes().Any(b => b.GetDefinition()?.Equals(declTd) == true)))
                    .Select(fv => fv.Name)
                    .FirstOrDefault();
                Expression receiver = thisFieldName is not null
                    ? new IdentifierExpression(thisFieldName)
                    : new ParenthesizedExpression(new CastExpression(astBuilder.ConvertType(im.DeclaringType),
                        new CastExpression(new PrimitiveType("object"), new ThisReferenceExpression())));
                var mr2 = new MemberReferenceExpression(receiver, id.Identifier);
                foreach (var ta in id.TypeArguments.ToList()) mr2.TypeArguments.Add(ta.Detach());
                id.ReplaceWith(mr2);
            }
        }
    }

    /// <summary>
    /// A lifted delegate argument can reach the tree as a bare lambda statement
    /// (<c>(p) =&gt; { … };</c>) when the call it belonged to was inlined away or
    /// rewritten. A lambda is not a valid statement by itself (CS0201); the
    /// orphaned body has no surviving effect, so the statement is dropped.
    /// </summary>
    private static void RemoveBareLambdaStatements(SyntaxTree tree)
    {
        foreach (var stmt in AstWalk.Collect<ExpressionStatement>(tree).ToList())
        {
            if (UnwrapParens(stmt.Expression) is LambdaExpression or AnonymousMethodExpression)
                stmt.Remove();
        }
    }

    /// <summary>
    /// An inlined <c>HashAlgorithm.ComputeHash</c> reaches the tree as a <c>HashCore</c> call
    /// (inaccessible-intrinsic form with its data argument lost to the inliner, or the remapped
    /// direct form <c>((HMAC)h).HashCore(data, 0, data.Length)</c>) followed by
    /// <c>CaptureHashCodeAndReinitialize()</c> on the algorithm local — either the direct member
    /// call, or itself rewritten to the inaccessible-intrinsic form, optionally wrapped in
    /// <c>Reinterpret&lt;byte[]&gt;(…)</c> because it is used as a value. When the enclosing
    /// method has exactly one of each, the pair is one ComputeHash call whose data is the
    /// surviving identifier argument, else the method's single byte[] parameter. Multi-stage
    /// manual constructions (two HashCore/two captures, e.g. hand-rolled HMAC) are left alone.
    /// </summary>
    private static void RepairInlinedHashCore(SyntaxTree tree)
    {
        // The HashCore/capture calls reach this repair only after PatternBclRepair has
        // rewritten inaccessible bindings into CallNative form, so the node lists are
        // collected from the live tree here rather than taken from the up-front walk.
        var fresh = PatternNodes.Collect(tree);
        var invocs = fresh.Invocs;
        var varDecls = fresh.VarDecls;
        var methods = fresh.Methods;
        // (isHashCore, declaringTypeName) — the type name is the recorded HashCore declaring
        // type ("HMAC", "SHA256Managed", …), from the inaccessible string or the direct
        // form's receiver cast; null when a direct call carries no cast (decl gate then
        // relies on the annotation hierarchy alone).
        (bool Match, string? TypeName) HashCoreInfo(InvocationExpression inv)
        {
            if (inv.Target is not MemberReferenceExpression mr) return (false, null);
            if (mr.MemberName == "HashCore")
            {
                var castType = mr.Target is ParenthesizedExpression p && UnwrapParens(p.Expression) is CastExpression c
                    ? SimpleTypeName(c.Type)
                    : null;
                return (true, castType);
            }
            if (mr.MemberName != "CallNative") return (false, null);
            if (inv.Arguments.Count == 0 || UnwrapParens(inv.Arguments.First()) is not PrimitiveExpression { Value: string s }) return (false, null);
            const string prefix = "inaccessible:";
            if (!s.StartsWith(prefix, StringComparison.Ordinal)) return (false, null);
            var dot = s.LastIndexOf('.');
            if (dot <= prefix.Length || s[(dot + 1)..] != "HashCore") return (false, null);
            return (true, s[prefix.Length..dot]);
        }

        // The capture in direct form carries its receiver identifier; the inaccessible-intrinsic
        // form (bare or Reinterpret-wrapped) has lost it, so pairing falls back to the method's
        // single algorithm local below. Returns null for the intrinsic form.
        string? CaptureReceiver(InvocationExpression inv) =>
            inv.Target is MemberReferenceExpression { MemberName: "CaptureHashCodeAndReinitialize", Target: IdentifierExpression id }
                ? id.Identifier
                : null;

        (bool Match, string? TypeName) CaptureInfo(InvocationExpression inv)
        {
            if (CaptureReceiver(inv) is not null) return (true, null);
            if (inv.Target is not MemberReferenceExpression mr) return (false, null);
            // Reinterpret<T>(CallNative("inaccessible:X.CaptureHashCodeAndReinitialize", …)):
            // the capture node is the wrapper; the CallNative inside names the member.
            // A bare CallNative already wrapped by Reinterpret is matched at the wrapper (the
            // replacement must replace the whole Reinterpret node), never on its own.
            if (mr.MemberName == "CallNative"
                && inv.Parent is InvocationExpression { Target: MemberReferenceExpression { MemberName: "Reinterpret" } }
                    && UnwrapParens(inv.Parent is InvocationExpression parentInv ? parentInv.Arguments.First() : inv) == inv)
                return (false, null);
            var call = mr.MemberName == "Reinterpret" && inv.Arguments.Count == 1
                && UnwrapParens(inv.Arguments.First()) is InvocationExpression inner
                ? inner
                : inv;
            if (call.Target is not MemberReferenceExpression callMr || callMr.MemberName != "CallNative") return (false, null);
            if (call.Arguments.Count == 0 || UnwrapParens(call.Arguments.First()) is not PrimitiveExpression { Value: string s }) return (false, null);
            const string prefix = "inaccessible:";
            if (!s.StartsWith(prefix, StringComparison.Ordinal)) return (false, null);
            var dot = s.LastIndexOf('.');
            if (dot <= prefix.Length || s[(dot + 1)..] != "CaptureHashCodeAndReinitialize") return (false, null);
            return (true, s[prefix.Length..dot]);
        }

        string? SimpleTypeName(AstType? t) => t switch
        {
            SimpleType st => st.Identifier,
            MemberType mt => mt.MemberName,
            _ => null,
        };

        // The one algorithm local in the method whose declared type name equals or derives
        // from (by printed-name prefix, or annotation base type) either recorded algorithm
        // type. The inlined shape declares the algorithm twice (the local plus a same-typed
        // alias the capture receiver was read from); the alias assignment is the witness
        // that identifies the constructed instance. Null unless exactly one local
        // qualifies — ambiguity leaves the pair untouched.
        string? SingleAlgorithmLocalName(
            List<VariableDeclarationStatement> decls, MethodDeclaration owner, params string?[] algorithmTypes)
        {
            var wanted = algorithmTypes.Where(t => t is not null).Cast<string>().Distinct(StringComparer.Ordinal).ToList();
            if (wanted.Count == 0) return null;
            bool Matches(VariableDeclarationStatement v) => wanted.Any(algorithmType =>
            {
                var typeName = SimpleTypeName(v.Type);
                return typeName == algorithmType
                    || typeName is not null && typeName.StartsWith(algorithmType, StringComparison.Ordinal)
                    || v.Type.Annotation<TypeResolveResult>()?.Type is { } ann
                        && ann.GetAllBaseTypes().Any(b => b.Name == algorithmType);
            });
            var names = decls
                .Where(v => ReferenceEquals(v.GetParent<MethodDeclaration>(), owner) && Matches(v))
                .SelectMany(v => v.Variables.Select(x => x.Name))
                .Distinct()
                .ToList();
            if (names.Count == 1) return names[0];
            // Inlined ComputeHash declares the algorithm local and a same-typed alias it
            // reads the capture receiver from (`alias = local` before the capture). The
            // alias assignment is the witness: exactly one candidate is assigned from
            // another candidate, and the receiver is the assigned-from local — the
            // constructed instance the HashCore ran on. Two independently constructed
            // locals have no such assignment and stay ambiguous.
            var aliases = new List<AssignmentExpression>();
            AstWalk.Collect(owner.Body, static a => a is AssignmentExpression, aliases);
            var fromAssignments = aliases
                .Where(a => a.Left is IdentifierExpression leftId && names.Contains(leftId.Identifier)
                    && a.Right is IdentifierExpression rightId && names.Contains(rightId.Identifier)
                    && !string.Equals(leftId.Identifier, rightId.Identifier, StringComparison.Ordinal))
                .Select(a => ((IdentifierExpression)a.Right).Identifier);
            // The alias may be a declaration with an initializer (`alias = local`) rather
            // than a later assignment.
            var fromInitializers = decls
                .Where(v => ReferenceEquals(v.GetParent<MethodDeclaration>(), owner))
                .SelectMany(v => v.Variables
                    .Where(x => names.Contains(x.Name)
                        && x.Initializer is IdentifierExpression initId && names.Contains(initId.Identifier)
                        && !string.Equals(x.Name, initId.Identifier, StringComparison.Ordinal))
                    .Select(x => x.Initializer).OfType<IdentifierExpression>().Select(i => i.Identifier).OfType<string>());
            var sourceNames = fromAssignments.Concat(fromInitializers)
                .Distinct(StringComparer.Ordinal)
                .ToList();
            return sourceNames.Count == 1 ? sourceNames[0] : null;
        }

        foreach (var method in methods)
        {
            if (method.Body is null) continue;
            var hashCores = invocs.Where(i => ReferenceEquals(i.GetParent<MethodDeclaration>(), method) && HashCoreInfo(i).Match).ToList();
            if (hashCores.Count != 1) continue;
            var captures = invocs.Where(i => ReferenceEquals(i.GetParent<MethodDeclaration>(), method) && CaptureInfo(i).Match).ToList();
            if (captures.Count != 1) continue;
            var hashCore = hashCores[0];
            var capture = captures[0];
            if (hashCore.Parent is not ExpressionStatement hashCoreStatement) continue;
            var hashType = HashCoreInfo(hashCore).TypeName;
            var captureType = CaptureInfo(capture).TypeName;
            var receiverName = CaptureReceiver(capture)
                // Intrinsic capture: the receiver identifier was lost with the call. Recover it
                // as the method's single local whose declared type matches the HashCore type
                // (or the capture's recorded declaring type when the HashCore name is absent).
                ?? SingleAlgorithmLocalName(varDecls, method, hashType, captureType);
            if (receiverName is null) continue;
            // The capture receiver must be a local declared with the hashed algorithm's type
            // (or a type derived from it: HashCore is recorded against its declaring base,
            // e.g. "HMAC" for an HMACSHA256 local). With no recorded type name (direct call
            // without a cast), the annotation hierarchy must show a base of the local's type.
            var decl = varDecls.FirstOrDefault(v => ReferenceEquals(v.GetParent<MethodDeclaration>(), method)
                && v.Variables.Any(x => x.Name == receiverName));
            if (decl is null) continue;
            var declTypeName = SimpleTypeName(decl.Type);
            var declAnnotationType = decl.Type.Annotation<TypeResolveResult>()?.Type;
            var declMatches = hashType is not null
                ? declTypeName == hashType
                    || declTypeName is not null && declTypeName.StartsWith(hashType, StringComparison.Ordinal)
                    || declAnnotationType is not null && declAnnotationType.GetAllBaseTypes().Any(b => b.Name == hashType)
                : declAnnotationType is not null && declTypeName is not null
                    && declAnnotationType.GetAllBaseTypes().Any(b => declTypeName.StartsWith(b.Name, StringComparison.Ordinal));
            if (!declMatches) continue;
            var dataName = hashCore.Arguments
                .OfType<IdentifierExpression>().Select(id => id.Identifier).FirstOrDefault();
            // The upstream printer emits a PrimitiveType for byte[] parameters
            // (and the pattern pass elsewhere sees SimpleType), so accept either
            // shape, plus an annotated System.Byte base.
            bool IsByteArrayType(AstType? t) =>
                t is ComposedType { PointerRank: 0 } ct
                && ct.ArraySpecifiers.Count >= 1
                && ct.ArraySpecifiers.First().Dimensions == 1
                && (SimpleTypeName(ct.BaseType) == "byte"
                    || ct.BaseType is PrimitiveType { Keyword: "byte" }
                    || ct.BaseType.Annotation<TypeResolveResult>()?.Type is { FullName: "System.Byte" });
            if (dataName is null)
            {
                var byteArrayParams = method.Parameters.Where(p => IsByteArrayType(p.Type)).ToList();
                if (byteArrayParams.Count == 1)
                {
                    dataName = byteArrayParams[0].Name;
                }
                else if (hashCoreStatement.Parent is BlockStatement)
                {
                    // The data was produced by the statement immediately before the
                    // inlined HashCore (a byte[] local declaration or assignment):
                    // that adjacency is the witness, since a method may hold several
                    // unrelated byte[] locals. When the HashCore is the first
                    // statement of its block, climb through the statement embedding
                    // the block — no executable statement intervenes across an
                    // index-0 edge, so the first predecessor found at the level
                    // where one exists keeps the same adjacency witness. Only that
                    // first predecessor is ever tested; a non-byte[] predecessor
                    // ends the search rather than scanning further back.
                    Statement? current = hashCoreStatement;
                    string? candidate = null;
                    var crossedConditions = new List<Expression>();
                    while (current?.Parent is BlockStatement block)
                    {
                        var statements = block.Statements.ToList();
                        var index = statements.IndexOf(current);
                        if (index < 0) { candidate = null; break; }
                        if (index > 0)
                        {
                            var previous = statements[index - 1];
                            string? found = null;
                            if (previous is VariableDeclarationStatement prevDecl
                                && IsByteArrayType(prevDecl.Type) && prevDecl.Variables.Count == 1)
                                found = prevDecl.Variables.First().Name;
                            else if (previous is ExpressionStatement
                                { Expression: AssignmentExpression { Left: IdentifierExpression targetId, Right: _ } }
                                && varDecls.Any(v => ReferenceEquals(v.GetParent<MethodDeclaration>(), method)
                                    && IsByteArrayType(v.Type)
                                    && v.Variables.Any(x => x.Name == targetId.Identifier)))
                                found = targetId.Identifier;
                            // A candidate recovered across a block boundary must be
                            // witnessed by a condition on the climb path (e.g. the
                            // null check on the data local); a same-block candidate
                            // needs no such witness.
                            if (found is not null && crossedConditions.Count > 0)
                            {
                                var witnessed = false;
                                foreach (var condition in crossedConditions)
                                    AstWalk.Visit<IdentifierExpression>(condition, id =>
                                    {
                                        if (id.Identifier == found) witnessed = true;
                                    });
                                if (!witnessed) found = null;
                            }
                            if (found is null && crossedConditions.Count > 0)
                            {
                                // The statement immediately before the crossed
                                // conditional need not itself produce the data: the
                                // algorithm local is typically constructed there,
                                // after the data. In that case the data is the single
                                // byte[] declaration earlier in the same block that
                                // a crossed condition names (the null check) — the
                                // condition is the witness tying that local to this
                                // HashCore, and uniqueness keeps it unambiguous.
                                var named = new HashSet<string>(StringComparer.Ordinal);
                                foreach (var condition in crossedConditions)
                                    AstWalk.Visit<IdentifierExpression>(condition, id => named.Add(id.Identifier));
                                var witnesses = statements
                                    .OfType<VariableDeclarationStatement>()
                                    .Where(d => IsByteArrayType(d.Type) && d.Variables.Count == 1)
                                    .Select(d => d.Variables.First().Name)
                                    .Where(n => named.Contains(n))
                                    .Distinct(StringComparer.Ordinal)
                                    .ToList();
                                if (witnesses.Count == 1) found = witnesses[0];
                            }
                            candidate = found;
                            break;
                        }
                        // index == 0: climb to the statement embedding this block.
                        if (block.Parent is IfElseStatement ifs
                            && (ifs.TrueStatement == block || ifs.FalseStatement == block))
                        {
                            crossedConditions.Add(ifs.Condition);
                            current = ifs;
                        }
                        else { candidate = null; break; }
                    }
                    if (candidate is null) continue;
                    dataName = candidate;
                }
                else continue;
            }
            if (dataName is null) continue;
            var computeHash = new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression(receiverName), "ComputeHash"));
            computeHash.Arguments.Add(new IdentifierExpression(dataName));
            capture.ReplaceWith(computeHash);
            hashCoreStatement.Remove();
        }
    }

    private static void RepairRefReturns(List<ReturnStatement> refReturns)
    {
        foreach (var ret in refReturns)
        {
            if (ret.Expression is not DirectionExpression { FieldDirection: FieldDirection.Ref, Expression: IdentifierExpression id }) continue;
            AstNode? ownerFunc = null;
            for (AstNode? a = ret.Parent; a is not null; a = a.Parent)
                if (a is MethodDeclaration or LocalFunctionDeclarationStatement or Accessor or IndexerDeclaration) { ownerFunc = a; break; }
            if (ownerFunc is null) continue;
            VariableDeclarationStatement? localDecl = null;
            AstWalk.Visit<VariableDeclarationStatement>(ownerFunc, d =>
            {
                if (localDecl is null && d.Variables.Any(v => v.Name == id.Identifier))
                    localDecl = d;
            });
            if (localDecl is null || localDecl.Type is ComposedType { HasRefSpecifier: true } || localDecl.Type is SimpleType { Identifier: "var" }) continue;
            // Returning a plain local by ref does not bind, but the local is the
            // storage the native code returned. A reference to a reinterpretation
            // of it keeps that provenance visible; a freshly allocated array slot
            // would fabricate storage and lose aliasing and write-back.
            ret.Expression.ReplaceWith(new DirectionExpression(FieldDirection.Ref,
                NativeIntrinsicsAst.AsRef(localDecl.Type.Clone(), id.Detach())));
        }
    }

    private static void RepairRefArguments(List<AssignmentExpression> refRhsAssigns)
    {
        foreach (var assign in refRhsAssigns)
        {
            if (assign.Right is not DirectionExpression { FieldDirection: FieldDirection.Ref, Expression: IdentifierExpression rhsId }) continue;
            AstNode? ownerMethod = null;
            for (AstNode? a = assign.Parent; a is not null; a = a.Parent)
                if (a is MethodDeclaration or ConstructorDeclaration or IndexerDeclaration or LocalFunctionDeclarationStatement) { ownerMethod = a; break; }
            var parameters = ownerMethod switch
            {
                MethodDeclaration md => md.Parameters,
                ConstructorDeclaration cd => cd.Parameters,
                IndexerDeclaration id => id.Parameters,
                LocalFunctionDeclarationStatement lf => lf.Declaration.Parameters,
                _ => null,
            };
            if (parameters is not null && parameters.Any(p => p.Name == rhsId.Identifier))
                assign.Right.ReplaceWith(rhsId.Detach());
        }
    }

    private static void RepairStringInternals(List<MemberReferenceExpression> stringFieldMrs)
    {
        foreach (var m in stringFieldMrs)
        {
            if (m.Parent is null || m.MemberName is not ("m_stringLength" or "m_firstChar")) continue;
            if (!IsStringTarget(m.Target)) continue;
            if (m.Parent is AssignmentExpression sa && sa.Left == m && sa.Parent is ExpressionStatement ses)
            {
                ses.Remove();
                continue;
            }
            if (m.MemberName == "m_stringLength")
                m.ReplaceWith(new MemberReferenceExpression(m.Target.Detach(), "Length"));
            else
                m.ReplaceWith(new IndexerExpression(m.Target.Detach(), new PrimitiveExpression(0)));
        }
    }
}
