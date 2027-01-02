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
    private static void FixBitwiseNotOnFloatOperands(SyntaxTree tree)
    {
        foreach (var u in AstWalk.Collect<UnaryOperatorExpression>(tree))
        {
            if (u.Operator != UnaryOperatorType.BitNot) continue;
            var operand = UnwrapParens(u.Expression);
            var operandType = operand.Annotation<ResolveResult>()?.Type;
            var keyword = operandType is not null && operandType.IsKnownType(KnownTypeCode.Single) ? "int"
                : operandType is not null && operandType.IsKnownType(KnownTypeCode.Double) ? "long"
                : null;
            if (keyword is null) continue;
            u.Expression = NativeIntrinsicsAst.Reinterpret(new PrimitiveType(keyword), operand.Detach());
        }

        foreach (var b in AstWalk.Collect<BinaryOperatorExpression>(tree))
        {
            if (b.Parent is null) continue;
            if (b.Operator is not (BinaryOperatorType.BitwiseAnd or BinaryOperatorType.BitwiseOr
                or BinaryOperatorType.ExclusiveOr or BinaryOperatorType.ShiftLeft
                or BinaryOperatorType.ShiftRight or BinaryOperatorType.UnsignedShiftRight))
                continue;
            var isShift = b.Operator is BinaryOperatorType.ShiftLeft or BinaryOperatorType.ShiftRight or BinaryOperatorType.UnsignedShiftRight;
            var leftKw = FloatBitsKeyword(b.Left);
            if (leftKw is not null && UnwrapParens(b.Left) is { } leftExpr)
                b.Left = NativeIntrinsicsAst.Reinterpret(new PrimitiveType(leftKw), leftExpr.Detach());
            var rightKw = FloatBitsKeyword(b.Right);
            if (rightKw is not null && UnwrapParens(b.Right) is { } rightExpr)
            {
                Expression repl = NativeIntrinsicsAst.Reinterpret(new PrimitiveType(rightKw), rightExpr.Detach());
                if (isShift && rightKw == "long")
                    repl = new CastExpression(new PrimitiveType("int"), repl);
                b.Right = repl;
            }
        }

        static string? FloatBitsKeyword(Expression? expr)
        {
            var e = UnwrapParens(expr);
            if (e is null) return null;
            if (e is PrimitiveExpression { Value: float }) return "int";
            if (e is PrimitiveExpression { Value: double }) return "long";
            var t = e.Annotation<ResolveResult>()?.Type ?? e.Annotation<LocalResolveResult>()?.Type;
            if (t is not null && t.IsKnownType(KnownTypeCode.Single)) return "int";
            if (t is not null && t.IsKnownType(KnownTypeCode.Double)) return "long";
            return null;
        }
    }

    /// <summary>
    /// Finds the innermost statement around <paramref name="from"/> without crossing a function boundary.
    /// When the host is the body of an expression-bodied lambda, returns null and hands that lambda back
    /// so the ref temp can be declared inside a block body instead of leaking out of its scope.
    /// </summary>
    private static Statement? FindOwnScopeStatement(AstNode from, out LambdaExpression? expressionLambda)
    {
        expressionLambda = null;
        for (AstNode? node = from; node is not null; node = node.Parent)
        {
            if (node is LambdaExpression lambda && lambda.Body is Expression)
            {
                expressionLambda = lambda;
                return null;
            }
            if (node is LambdaExpression or AnonymousMethodExpression or LocalFunctionDeclarationStatement or EntityDeclaration)
                return null;
            if (node is Statement statement) return statement;
        }
        return null;
    }

    private static bool TryExpandExpressionLambdaToBlock(LambdaExpression lambda)
    {
        if (lambda.Body is not Expression body || lambda.IsAsync) return false;
        var context = FindLambdaContextType(lambda);
        if (IsExpressionTreeTarget(lambda, context)) return false;
        var annotated = lambda.Annotation<ResolveResult>()?.Type
            ?? lambda.Annotation<TypeResolveResult>()?.Type;
        var delegateType = annotated is { Kind: TypeKind.Delegate }
            ? annotated
            : context is { Kind: TypeKind.Delegate } ? context : null;
        if (delegateType?.GetDelegateInvokeMethod() is not { } invoke
            || invoke.ReturnType.Kind == TypeKind.ByReference)
            return false;
        var returnsVoid = invoke.ReturnType.IsKnownType(KnownTypeCode.Void);

        Statement bodyStatement = returnsVoid
            ? new ExpressionStatement(body.Detach())
            : new ReturnStatement(body.Detach());
        var block = new BlockStatement();
        block.Statements.Add(bodyStatement);
        lambda.Body = block;
        return true;
    }

    private static IType? FindLambdaContextType(LambdaExpression lambda)
    {
        AstNode node = lambda;
        while (node.Parent is ParenthesizedExpression or NamedArgumentExpression)
            node = node.Parent;

        return node.Parent switch
        {
            AssignmentExpression assign when assign.Right == node =>
                CompilePatterns.InferExprType(assign.Left)
                ?? (assign.Left.GetSymbol() as IMember)?.ReturnType
                ?? assign.Left.Annotation<MemberResolveResult>()?.Member.ReturnType,
            VariableInitializer vi when vi.Initializer == node && vi.Parent is VariableDeclarationStatement vds =>
                vds.Type.Annotation<TypeResolveResult>()?.Type
                ?? vds.Variables.FirstOrDefault()?.Annotation<ResolveResult>()?.Type,
            CastExpression cast when cast.Expression == node =>
                cast.Type.Annotation<TypeResolveResult>()?.Type,
            ReturnStatement ret when ret.Expression == node =>
                (ret.GetParent<EntityDeclaration>()?.GetSymbol() as IMember)?.ReturnType,
            InvocationExpression inv when node is Expression argExpr && inv.Arguments.Any(a => ReferenceEquals(a, node) || a is NamedArgumentExpression na && ReferenceEquals(na.Expression, argExpr)) =>
                LambdaArgumentType(inv, argExpr),
            ObjectCreateExpression oce when node is Expression argExpr && oce.Arguments.Any(a => ReferenceEquals(a, node) || a is NamedArgumentExpression na && ReferenceEquals(na.Expression, argExpr)) =>
                LambdaConstructorArgumentType(oce, argExpr),
            _ => null,
        };
    }

    private static bool IsExpressionTreeTarget(LambdaExpression lambda, IType? context)
    {
        static bool IsExpressionTree(IType? type) =>
            type?.GetDefinition()?.FullName == "System.Linq.Expressions.Expression"
            || type?.FullName is { } name
                && (name == "System.Linq.Expressions.Expression"
                    || name.StartsWith("System.Linq.Expressions.Expression`", StringComparison.Ordinal)
                    || name.StartsWith("System.Linq.Expressions.Expression<", StringComparison.Ordinal));
        return IsExpressionTree(lambda.Annotation<ResolveResult>()?.Type)
            || IsExpressionTree(lambda.Annotation<TypeResolveResult>()?.Type)
            || IsExpressionTree(context);
    }

    private static IType? LambdaArgumentType(InvocationExpression inv, Expression arg)
    {
        var method = (inv.Annotation<InvocationResolveResult>()?.Member
            ?? inv.Target.Annotation<MemberResolveResult>()?.Member
            ?? inv.Target.GetSymbol()) as IMethod;
        return method is null ? null : CompilePatterns.ArgumentType(inv, method, arg);
    }

    private static IType? LambdaConstructorArgumentType(ObjectCreateExpression oce, Expression arg) =>
        (oce.Annotation<InvocationResolveResult>()?.Member ?? oce.GetSymbol()) is IMethod ctor
            ? CompilePatterns.ArgumentType(oce.Arguments, ctor.Parameters, arg)
            : null;

    private static string Materialize(BlockStatement block, Statement before, DirectionExpression argument,
        HashSet<string> used, ref int seq, ICompilation? compilation = null)
    {
        string name;
        do { name = "__ref" + ++seq; } while (!used.Add(name));
        var init = argument.Expression.Detach();
        while (init is DirectionExpression nested && nested.Expression is { } nestedExpression)
            init = nestedExpression.Detach();
        AstType varType = new SimpleType("var");
        if (init is DefaultValueExpression { Type: null } dve)
        {
            var resolved = ResolveMaterializedDefaultType(argument, dve, compilation);
            varType = resolved is not null ? new TypeSystemAstBuilder().ConvertType(resolved) : new PrimitiveType("object");
            dve.Type = varType.Clone();
        }
        else if (init is NullReferenceExpression or PrimitiveExpression)
        {
            // A zeroed out-slot prints as a literal (`out 0`); materializing
            // it as `var __ref1 = 0` infers int and the by-ref argument then
            // cannot bind to the real element type. Declare the temp with
            // the resolved element type; a literal that cannot convert to
            // it is the zeroed slot, spelled as its default.
            var resolved = ResolveMaterializedDefaultType(argument, null, compilation);
            if (resolved is not null)
            {
                varType = new TypeSystemAstBuilder().ConvertType(resolved);
                var literalFits = init switch
                {
                    NullReferenceExpression => resolved.IsReferenceType == true
                        || NullableType.IsNullable(resolved),
                    PrimitiveExpression { Value: string } =>
                        resolved.IsKnownType(KnownTypeCode.String)
                        || resolved.IsKnownType(KnownTypeCode.Object),
                    PrimitiveExpression { Value: bool } =>
                        resolved.IsKnownType(KnownTypeCode.Boolean)
                        || resolved.IsKnownType(KnownTypeCode.Object),
                    PrimitiveExpression => resolved.Kind is TypeKind.Enum
                        || resolved.IsKnownType(KnownTypeCode.Object)
                        || (resolved.IsReferenceType != true
                            && resolved.GetDefinition()?.FullName?.StartsWith("System.") == true),
                    _ => false,
                };
                if (!literalFits)
                    init = new DefaultValueExpression(varType.Clone());
            }
        }
        block.Statements.InsertBefore(before, new VariableDeclarationStatement(varType, name, init));
        argument.Expression = new IdentifierExpression(name);
        return name;
    }

    private static IType? ResolveMaterializedDefaultType(DirectionExpression argument, DefaultValueExpression? dve, ICompilation? compilation)
    {
        if (dve?.Annotation<ResolveResult>()?.Type is { Kind: not TypeKind.Unknown } dt)
            return dt is ByReferenceType br0 ? br0.ElementType : dt;
        var host = argument.Parent is NamedArgumentExpression nae ? nae.Parent : argument.Parent;
        if (host is InvocationExpression inv)
        {
            var method = inv.Annotation<InvocationResolveResult>()?.Member as IMethod
                ?? (inv.Target.GetSymbol() as IMethod);
            if (method is not null && CompilePatterns.ArgumentType(inv, method, argument) is { Kind: not TypeKind.Unknown } pt)
                return pt is ByReferenceType br1 ? br1.ElementType : pt;
        }
        else if (host is ObjectCreateExpression oce)
        {
            var ctor = oce.Annotation<InvocationResolveResult>()?.Member as IMethod
                ?? (oce.GetSymbol() as IMethod);
            if (ctor is not null && CompilePatterns.ArgumentType(oce.Arguments, ctor.Parameters, argument) is { Kind: not TypeKind.Unknown } pt)
                return pt is ByReferenceType br2 ? br2.ElementType : pt;
        }
        _ = compilation;
        return null;
    }

    private static bool IsReadonlyRooted(Expression expression, ICompilation? compilation)
    {
        Expression? current = UnwrapParens(expression);
        while (true)
        {
            switch (current)
            {
                case MemberReferenceExpression mr:
                    current = UnwrapParens(mr.Target);
                    continue;
                case IndexerExpression ix:
                    current = UnwrapParens(ix.Target);
                    continue;
                case IdentifierExpression id:
                    var decl = FindRootDeclaration(id);
                    if (!decl.IsReadonly) return false;
                    var rootType = ResolveRootType(id, decl.Type, decl.SymbolType, compilation);
                    return rootType?.IsReferenceType != true;
                default:
                    return false;
            }
        }
    }

    internal static (bool IsReadonly, AstType? Type, IType? SymbolType) FindRootDeclaration(IdentifierExpression id)
    {
        var name = id.Identifier;
        AstNode child = id;
        for (var scope = child.Parent; scope is not null; child = scope, scope = scope.Parent)
        {
            switch (scope)
            {
                case BlockStatement or SwitchSection:
                    for (var previous = child.PrevSibling; previous is not null; previous = previous.PrevSibling)
                    {
                        if (previous is VariableDeclarationStatement declaration && Declares(declaration)) return Local(declaration);
                        if (previous is UsingStatement { IsEnhanced: true, ResourceAcquisition: VariableDeclarationStatement usingDecl }
                            && Declares(usingDecl)) return Local(usingDecl, resource: true);
                    }
                    break;
                case SwitchStatement selection when selection.SwitchSections.Any(section => section.Statements
                    .OfType<VariableDeclarationStatement>().Any(Declares)):
                    return default;
                case ForStatement loop when loop.Initializers.OfType<VariableDeclarationStatement>().FirstOrDefault(Declares) is { } initializer:
                    return Local(initializer);
                case ForeachStatement loop when child == loop.EmbeddedStatement
                    && loop.VariableDesignation is SingleVariableDesignation designation && designation.Identifier == name:
                    return (loop.VariableType is not ComposedType { HasRefSpecifier: true, HasReadOnlySpecifier: false },
                        BaseType(loop.VariableType), (designation.GetSymbol() as IVariable)?.Type);
                case UsingStatement { ResourceAcquisition: VariableDeclarationStatement resource } usingStatement
                    when child == usingStatement.EmbeddedStatement && Declares(resource):
                    return Local(resource, resource: true);
                case CatchClause clause when clause.VariableName == name:
                    return default;
                case LambdaExpression lambda: return Parameter(lambda.Parameters);
                case AnonymousMethodExpression anonymous: return Parameter(anonymous.Parameters);
                case LocalFunctionDeclarationStatement local: return Parameter(local.Declaration.Parameters);
                case MethodDeclaration method: return Parameter(method.Parameters);
                case ConstructorDeclaration constructor: return Parameter(constructor.Parameters);
                case OperatorDeclaration op: return Parameter(op.Parameters);
                case Accessor { Parent: IndexerDeclaration indexer }: return Parameter(indexer.Parameters);
                case EntityDeclaration: return default;
            }
        }
        return default;

        bool Declares(VariableDeclarationStatement declaration) => declaration.GetVariable(name) is {};
        static AstType BaseType(AstType type) => type is ComposedType { HasRefSpecifier: true } reference ? reference.BaseType : type;
        (bool, AstType?, IType?) Local(VariableDeclarationStatement declaration, bool resource = false) =>
            (resource || declaration.Type is ComposedType { HasRefSpecifier: true, HasReadOnlySpecifier: true },
                BaseType(declaration.Type), (declaration.GetVariable(name)?.GetSymbol() as IVariable)?.Type);
        (bool, AstType?, IType?) Parameter(IEnumerable<ParameterDeclaration> parameters) =>
            parameters.FirstOrDefault(p => p.Name == name) is { } parameter
                ? (parameter.ParameterModifier == ReferenceKind.In, parameter.Type, (parameter.GetSymbol() as IParameter)?.Type) : default;
    }

    private static IType? ResolveRootType(IdentifierExpression id, AstType? declaredType, IType? symbolType, ICompilation? compilation)
    {
        if (id.Annotation<ResolveResult>()?.Type is { Kind: not TypeKind.Unknown } resolveType) return resolveType;
        if (id.Annotation<LocalResolveResult>()?.Type is { Kind: not TypeKind.Unknown } localType) return localType;
        if (symbolType is { Kind: not TypeKind.Unknown }) return symbolType;
        if (declaredType is not null)
        {
            if (declaredType.Annotation<TypeResolveResult>()?.Type is { Kind: not TypeKind.Unknown } declaredAnnotation)
                return declaredAnnotation;
            if (compilation is not null && declaredType is not SimpleType { Identifier: "var" }
                && TypeFromPrinted(declaredType, compilation, id.GetParent<NamespaceDeclaration>()?.Name ?? "") is { Kind: not TypeKind.Unknown } printed)
                return printed;
        }
        return null;
    }

    private static bool IsAssignableVariable(Expression e) => e switch
    {
        InvocationExpression call => call.Annotation<InlinedCallReconstructor.OutlinedReference>() is not null
            || call.Annotation<ResolveResult>()?.Type.Kind == TypeKind.ByReference
            || call.Annotation<InvocationResolveResult>()?.Member.ReturnType.Kind == TypeKind.ByReference
            || (call.Target is MemberReferenceExpression { MemberName: "As", TypeArguments.Count: 2 } target
                && call.Arguments.Count == 1
                && call.Arguments.Single() is DirectionExpression { FieldDirection: FieldDirection.Ref }
                && target.Target is TypeReferenceExpression unsafeRef
                && unsafeRef.Type.ToString() is "System.Runtime.CompilerServices.Unsafe"
                    or "global::System.Runtime.CompilerServices.Unsafe"),
        IdentifierExpression id => (id.Annotation<MemberResolveResult>()?.Member ?? id.GetSymbol() as IMember)
            is not IProperty { ReturnType.Kind: not TypeKind.ByReference },
        ThisReferenceExpression self => self.GetParent<MethodDeclaration>() is { Parent: TypeDeclaration { ClassType: ClassType.Struct } owner } method
            && ((method.Modifiers | owner.Modifiers) & (Modifiers.Readonly | Modifiers.Static)) == 0,
        IndexerExpression or DeclarationExpression => true,
        MemberReferenceExpression mr => mr.Target is not TypeReferenceExpression
            && (mr.Annotation<MemberResolveResult>()?.Member ?? mr.GetSymbol() as IMember)
                is not IProperty { ReturnType.Kind: not TypeKind.ByReference },
        ParenthesizedExpression p => IsAssignableVariable(p.Expression),
        _ => false,
    };

}
