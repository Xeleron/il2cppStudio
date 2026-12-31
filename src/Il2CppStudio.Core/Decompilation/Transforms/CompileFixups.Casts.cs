using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Decompilation.Transforms.Casts;
using Il2CppStudio.Core.Decompilation.Transforms.ErasedArguments;
using Il2CppStudio.Core.Decompilation.Transforms.ExplicitInterfaces;
using Il2CppStudio.Core.Decompilation.Transforms.Iterators;
using Il2CppStudio.Core.Decompilation.Transforms.Reinterprets;
using Il2CppStudio.Core.Config;
using Il2CppStudio.Core.Workspace;
using CallInstruction = ICSharpCode.Decompiler.IL.CallInstruction;
using static Il2CppStudio.Core.Decompilation.Transforms.ErasedArguments.ErasedArgumentWitnesses;

namespace Il2CppStudio.Core.Decompilation.Transforms;

public static partial class CompileFixups
{
    /// <summary>A redundant identity cast on a value-type member receiver — <c>((S)local).Prop = v</c> —
    /// turns the local into a non-lvalue (CS0131). Unwrap the cast when it names the exact same struct type.</summary>
    internal static void DropIdentityCastMemberReceivers(SyntaxTree tree)
    {
        foreach (var mr in AstWalk.Collect<MemberReferenceExpression>(tree))
        {
            if (mr.Parent is null || UnwrapParens(mr.Target) is not CastExpression cast) continue;
            var operand = UnwrapParens(cast.Expression);
            if (operand is not (IdentifierExpression or MemberReferenceExpression or ThisReferenceExpression or IndexerExpression))
                continue;
            var castType = cast.Type.Annotation<TypeResolveResult>()?.Type
                ?? cast.Annotation<ResolveResult>()?.Type;
            var exprType = operand.Annotation<ResolveResult>()?.Type
                ?? operand.Annotation<LocalResolveResult>()?.Type;
            var sameStruct = castType is { Kind: TypeKind.Struct } && exprType is { Kind: TypeKind.Struct }
                && (castType.Equals(exprType)
                    || (!string.IsNullOrEmpty(castType.FullName) && castType.FullName == exprType.FullName));
            if (!sameStruct && mr.Parent is AssignmentExpression assign && assign.Left == mr
                && operand is IdentifierExpression id)
            {
                var castText = cast.Type.ToString();
                var declType = InScopeLocals(mr).FirstOrDefault(l => l.Name == id.Identifier).Type;
                if (declType is not null && declType.ToString() == castText)
                {
                    var resolvedDecl = declType.Annotation<TypeResolveResult>()?.Type;
                    sameStruct = resolvedDecl is { Kind: TypeKind.Struct }
                        || (resolvedDecl is null && castType is { Kind: TypeKind.Struct });
                }
            }
            if (!sameStruct) continue;
            mr.Target = operand.Detach();
        }
    }

    /// <summary>A <c>(T)null</c> cast to a type parameter does not convert when T may be a non-nullable
    /// value type (CS0037); the native default-initialised slot is <c>default(T)</c>.</summary>
    private static void FixNullCastToStructTypeParameter(SyntaxTree tree)
    {
        foreach (var cast in AstWalk.Collect<CastExpression>(tree))
        {
            if (UnwrapParens(cast.Expression) is not NullReferenceExpression) continue;
            if (cast.Type.Annotation<TypeResolveResult>()?.Type is ITypeParameter tp
                && tp.GetDefinition() is { } def)
            {
                cast.ReplaceWith(new DefaultValueExpression(new TypeSystemAstBuilder().ConvertType(def)));
                continue;
            }
            if (cast.Type is SimpleType { TypeArguments.Count: 0 } simple)
            {
                var paramNames = cast.Ancestors.OfType<TypeDeclaration>()
                    .SelectMany(td => td.TypeParameters.Select(tp2 => tp2.Name))
                    .Concat(cast.Ancestors.OfType<MethodDeclaration>()
                        .SelectMany(md => md.TypeParameters.Select(tp2 => tp2.Name)));
                if (paramNames.Contains(simple.Identifier))
                    cast.ReplaceWith(new DefaultValueExpression(simple.Clone()));
            }
        }
    }

    /// <summary>A cast to a type-parameter name no enclosing declaration declares (CS0246) — the shared
    /// generic body's open parameter leaking into a closed instantiation. In an assignment the field's own
    /// type is the cast the native store performed.</summary>
    internal static void RetargetUnboundParameterCasts(SyntaxTree tree, ICompilation? compilation = null)
    {
        var enclosingNs = AstWalk.Collect<NamespaceDeclaration>(tree).FirstOrDefault()?.Name ?? "";
        foreach (var assign in AstWalk.Collect<AssignmentExpression>(tree))
        {
            if (assign.Operator != AssignmentOperatorType.Assign) continue;
            if (UnwrapParens(assign.Right) is not CastExpression cast) continue;
            if (cast.Type is not SimpleType { TypeArguments.Count: 0 } simple) continue;
            var inScope = cast.Ancestors.OfType<TypeDeclaration>()
                .SelectMany(td => td.TypeParameters.Select(tp => tp.Name))
                .Concat(cast.Ancestors.OfType<MethodDeclaration>()
                    .SelectMany(md => md.TypeParameters.Select(tp => tp.Name)));
            if (inScope.Contains(simple.Identifier)) continue;
            // Only a leaked type parameter is retargeted: a cast whose type node resolves
            // to a real type (`(Action)delegate { … }` assigned to an object slot) is a
            // genuine conversion and must keep its cast type.
            var annotated = cast.Type.Annotation<TypeResolveResult>()?.Type;
            if (annotated is { Kind: not (TypeKind.Unknown or TypeKind.TypeParameter) }) continue;
            if (annotated is null or { Kind: TypeKind.Unknown }
                && TypeFromPrinted(simple, compilation, enclosingNs) is { Kind: not (TypeKind.Unknown or TypeKind.TypeParameter) })
                continue;
            // The field's instantiated type comes from the receiver's own generic arguments:
            // `(pair2)._Second = (U)0` inside Scheduler<Client> stores into Pair<Event, int>.U.
            IType? leftType = null;
            if (UnwrapParens(assign.Left) is MemberReferenceExpression leftMember)
            {
                var recvExpr = UnwrapParens(leftMember.Target);
                var recvType = recvExpr.Annotation<ResolveResult>()?.Type
                    ?? recvExpr.Annotation<LocalResolveResult>()?.Type;
                leftType = recvType?.GetMembers(m => m.Name == leftMember.MemberName).OfType<IField>().FirstOrDefault()?.ReturnType
                    ?? recvType?.GetMembers(m => m.Name == leftMember.MemberName).OfType<IProperty>().FirstOrDefault()?.ReturnType;
            }
            leftType ??= UnwrapParens(assign.Left).Annotation<ResolveResult>()?.Type;
            if (leftType is ByReferenceType brLeft) leftType = brLeft.ElementType;
            if (leftType is not null && leftType.Kind != TypeKind.TypeParameter)
                cast.Type = new TypeSystemAstBuilder().ConvertType(leftType);
        }
    }

    /// <summary>
    /// A cast or assignment between two distinct plain struct types has no
    /// conversion in C# (CS0030/CS0029): the native code reused one stack
    /// slot for both shapes (a position read into a rotation-typed local),
    /// or copied a span's internal by-reference carrier at a different
    /// element type. The slot reinterpretation is exactly what happened, so
    /// spell it visibly instead of leaving a conversion that cannot bind.
    /// Declines whenever a conversion could exist: primitive/enum/nullable
    /// structs, type parameters anywhere in either type, or any user-defined
    /// conversion operator declared on either side.
    /// </summary>
    internal static void RespellUnconvertibleStructConversions(SyntaxTree tree, ICompilation? compilation = null)
    {
        var enclosingNs = AstWalk.Collect<NamespaceDeclaration>(tree).FirstOrDefault()?.Name ?? "";

        IType? Printed(AstType? ast)
        {
            if (ast is null) return null;
            var annotated = ast.Annotation<TypeResolveResult>()?.Type;
            // An erased annotation can spell a dummy type parameter where
            // the printed type is concrete (a span carrier cast to the
            // object instantiation); the print is what the compiler binds.
            if (annotated is not null && MentionsTypeParameter(annotated))
                return TypeFromPrintedText(ast.ToString(), compilation, enclosingNs) ?? annotated;
            return annotated ?? TypeFromPrinted(ast, compilation, enclosingNs);
        }

        IType? ExprType(Expression expr)
        {
            var unwrapped = UnwrapParens(expr);
            // The printed declaration is what the compiler binds against;
            // the annotation on a read names the native slot's type at that
            // use, which is exactly the disagreement being repaired (a
            // rotation-typed placeholder read as a position). Prefer print.
            var printed = unwrapped switch
            {
                IdentifierExpression id => Printed(
                    InScopeLocals(id).FirstOrDefault(l => l.Name == id.Identifier).Type),
                MemberReferenceExpression mr => PrintedMemberType(mr),
                CastExpression cast => Printed(cast.Type),
                _ => null,
            };
            if (printed is { Kind: not TypeKind.Unknown }) return printed;
            var annotated = unwrapped.Annotation<ResolveResult>()?.Type
                ?? unwrapped.Annotation<LocalResolveResult>()?.Type;
            if (annotated is { Kind: not TypeKind.Unknown }) return annotated;
            return unwrapped is MemberReferenceExpression member
                ? (member.Annotation<MemberResolveResult>()?.Member
                    ?? member.GetSymbol() as IMember) switch
                {
                    IField f => f.ReturnType,
                    IProperty p => p.ReturnType,
                    _ => null,
                }
                : null;
        }

        // Field/property type as printed through the receiver's declared
        // type, with the receiver's generic arguments substituted (a span's
        // internal carrier at the span's element type, not at the erased
        // object type the annotation carries).
        IType? PrintedMemberType(MemberReferenceExpression mr)
        {
            var receiver = UnwrapParens(mr.Target);
            var receiverAst = receiver switch
            {
                IdentifierExpression id => InScopeLocals(id)
                    .FirstOrDefault(l => l.Name == id.Identifier).Type,
                CastExpression cast => cast.Type,
                TypeReferenceExpression typeRef => typeRef.Type,
                _ => null,
            };
            var receiverType = Printed(receiverAst)
                ?? receiver.Annotation<ResolveResult>()?.Type
                ?? receiver.Annotation<LocalResolveResult>()?.Type;
            if (receiverType is null || receiverType.Kind == TypeKind.Unknown) return null;
            var memberType = receiverType.GetMembers(m => m.Name == mr.MemberName)
                .Select(m => m switch
                {
                    IField f => f.ReturnType,
                    IProperty p => p.ReturnType,
                    _ => null,
                })
                .FirstOrDefault(t => t is not null);
            if (memberType is null) return null;
            var definition = receiverType.GetDefinition();
            if (definition is null || receiverType.TypeArguments.Count == 0) return memberType;
            var substitution = definition.TypeParameters
                .Select((tp, i) => (tp.Name, Arg: receiverType.TypeArguments.ElementAtOrDefault(i)))
                .Where(x => x.Arg is not null)
                .ToDictionary(x => x.Name, x => x.Arg!, StringComparer.Ordinal);
            return Substitute(memberType, substitution);

            static IType Substitute(IType type, Dictionary<string, IType> map)
            {
                if (type is ITypeParameter tp && map.TryGetValue(tp.Name, out var arg)) return arg;
                if (type.TypeArguments.Count == 0) return type;
                var args = type.TypeArguments.Select(a => Substitute(a, map)).ToArray();
                return type.GetDefinition() is { } def
                    ? new ParameterizedType(def, args)
                    : type;
            }
        }

        static bool IsPlainStruct(IType? type) =>
            type is { Kind: TypeKind.Struct }
            && type.GetDefinition()?.KnownTypeCode is null or KnownTypeCode.None
            && !(type.Namespace == "System" && type.Name == "Nullable`1")
            && !MentionsTypeParameter(type);

        static bool MentionsTypeParameter(IType type) =>
            type is ITypeParameter
            || type.TypeArguments.Any(MentionsTypeParameter)
            || type is ArrayType at && MentionsTypeParameter(at.ElementType)
            || type is ByReferenceType br && MentionsTypeParameter(br.ElementType)
            || type is PointerType pt && MentionsTypeParameter(pt.ElementType);

        // Only an operator between these two types makes the conversion
        // genuine; an unrelated conversion declared on either side (a
        // three-component vector's implicit widening to four components)
        // proves nothing about this pair.
        static bool HasConversionOperator(IType source, IType target)
        {
            static bool SameShape(IType a, IType b) =>
                a.Equals(b) || a.GetDefinition()?.FullName == b.GetDefinition()?.FullName
                    && a.TypeArguments.Count == b.TypeArguments.Count;
            bool Converts(IType owner) => owner
                .GetMethods(m => m.Name is "op_Implicit" or "op_Explicit")
                .Any(m => m.Parameters.Count == 1
                    && SameShape(m.Parameters[0].Type, source)
                    && SameShape(m.ReturnType, target));
            return Converts(source) || Converts(target);
        }

        static bool Unconvertible(IType? source, IType? target) =>
            IsPlainStruct(source) && IsPlainStruct(target)
            && !source!.Equals(target)
            && !HasConversionOperator(source, target!);

        static bool IsValueRead(Expression expr) => UnwrapParens(expr) is
            IdentifierExpression or MemberReferenceExpression or IndexerExpression
            or ThisReferenceExpression;

        // A by-reference carrier source cannot be the shim's object argument
        // (a ref struct does not box, CS1503); its single native-pointer leaf
        // is exactly the address being reinterpreted and it boxes.
        static Expression ReinterpretArgument(Expression expr, IType? sourceType)
        {
            if (sourceType?.Name is "ByReference" or "ByReference`1")
            {
                var fields = sourceType.GetDefinition()?.Fields.Where(f => !f.IsStatic).ToArray();
                return new MemberReferenceExpression(
                    expr.Detach(), fields is { Length: 1 } ? fields[0].Name : "_value");
            }
            return expr.Detach();
        }

        foreach (var cast in AstWalk.Collect<CastExpression>(tree))
        {
            if (cast.Parent is null || !IsValueRead(cast.Expression)) continue;
            var sourceType = ExprType(cast.Expression);
            if (!Unconvertible(sourceType, Printed(cast.Type))) continue;
            cast.ReplaceWith(NativeIntrinsicsAst.Reinterpret(
                cast.Type.Clone(), ReinterpretArgument(cast.Expression, sourceType)));
        }

        foreach (var assign in AstWalk.Collect<AssignmentExpression>(tree))
        {
            if (assign.Parent is null || assign.Operator != AssignmentOperatorType.Assign) continue;
            if (!IsValueRead(assign.Right)) continue;
            var leftType = ExprType(assign.Left);
            var sourceType = ExprType(assign.Right);
            if (!Unconvertible(sourceType, leftType)) continue;
            var leftAst = UnwrapParens(assign.Left) is IdentifierExpression leftId
                ? InScopeLocals(leftId).FirstOrDefault(l => l.Name == leftId.Identifier).Type?.Clone()
                : null;
            leftAst ??= new TypeSystemAstBuilder { AlwaysUseGlobal = true }.ConvertType(leftType!);
            assign.Right = NativeIntrinsicsAst.Reinterpret(
                leftAst, ReinterpretArgument(assign.Right, sourceType));
        }

        foreach (var vds in AstWalk.Collect<VariableDeclarationStatement>(tree))
        {
            if (vds.Parent is null) continue;
            var declaredType = Printed(vds.Type);
            if (!IsPlainStruct(declaredType)) continue;
            foreach (var variable in vds.Variables)
            {
                if (variable.Initializer is not { } initializer || !IsValueRead(initializer)) continue;
                var sourceType = ExprType(initializer);
                if (!Unconvertible(sourceType, declaredType)) continue;
                variable.Initializer = NativeIntrinsicsAst.Reinterpret(
                    vds.Type.Clone(), ReinterpretArgument(initializer, sourceType));
            }
        }
    }

    /// <summary>Pointer arithmetic spelled on the pointer's static type — <c>0 - inStr</c> over a char array
    /// (CS0019). Native code computes on the address bits, so reinterpret both sides as long.</summary>
    private static void RepairPointerSubtraction(SyntaxTree tree)
    {
        foreach (var b in AstWalk.Collect<BinaryOperatorExpression>(tree))
        {
            if (b.Operator is not (BinaryOperatorType.Subtract or BinaryOperatorType.Add)) continue;
            if (b.Left is not { } ptrLeft || b.Right is not { } ptrRight) continue;
            var leftType = UnwrapParens(ptrLeft).Annotation<ResolveResult>()?.Type;
            var rightType = UnwrapParens(ptrRight).Annotation<ResolveResult>()?.Type;
            if (!((IsPointerLike(leftType) && IsIntegralType(leftType) == false && IsIntegralType(rightType))
                || (IsIntegralType(leftType) && IsPointerLike(rightType))))
                continue;
            Expression ReinterpretLong(Expression e) =>
                NativeIntrinsicsAst.Reinterpret(new PrimitiveType("long"), UnwrapParens(e).Clone());
            ptrLeft.ReplaceWith(ReinterpretLong(ptrLeft));
            ptrRight.ReplaceWith(ReinterpretLong(ptrRight));
        }

        static bool IsPointerLike(IType? t) => t is not null
            && t.Kind is TypeKind.Array or TypeKind.Pointer;
        static bool IsIntegralType(IType? t) => t is not null
            && (t.IsKnownType(KnownTypeCode.SByte) || t.IsKnownType(KnownTypeCode.Byte)
                || t.IsKnownType(KnownTypeCode.Int16) || t.IsKnownType(KnownTypeCode.UInt16)
                || t.IsKnownType(KnownTypeCode.Int32) || t.IsKnownType(KnownTypeCode.UInt32)
                || t.IsKnownType(KnownTypeCode.Int64) || t.IsKnownType(KnownTypeCode.UInt64)
                || t.IsKnownType(KnownTypeCode.Char));
    }

    /// <summary>An assignment whose right side's static type the erased shared code left as <c>object</c> (or an
    /// integral/float type the source spelled differently) does not convert to the left's type (CS0266).
    /// The native move carried the same bits, so cast to the left type.</summary>
    // A throw whose operand's proven type is not an exception type does not bind
    // (CS0029). The operand is preserved under a visible reinterpretation: inventing
    // an exception type or message, or dropping a getter's side effects, would
    // fabricate what was thrown. An operand of unknown type stays as written.
    private static void WrapThrowOperands(SyntaxTree tree)
    {
        foreach (var ts in AstWalk.Collect<ThrowStatement>(tree))
        {
            if (ts.Expression is null) continue;
            var operand = UnwrapParens(ts.Expression);
            var type = operand.Annotation<ResolveResult>()?.Type
                ?? operand.Annotation<LocalResolveResult>()?.Type
                ?? (operand as MemberReferenceExpression)?.GetSymbol() switch
                {
                    IField f => f.ReturnType,
                    IProperty p => p.ReturnType,
                    _ => null,
                };
            var provenException = type is not null
                && (type.FullName == "System.Exception"
                    || type.GetAllBaseTypes().Any(bt => bt.FullName == "System.Exception"));
            if (provenException) continue;
            // An illegal operand after a proven native throw is never
            // evaluated: respelling it to null keeps the statement and
            // invents nothing. A reachable throw keeps its operand.
            if (!EnvSwitches.IsOn(EnvSwitches.NoThrowNullRespell)
                && IsUnreachableAfterNativeThrow(ts)
                && IsIllegalThrowOperand(operand, type)
                && !operand.Descendants.OfType<OutVarDeclarationExpression>().Any())
            {
                ts.Expression = new NullReferenceExpression();
                Diagnostics.ShapeCounters.Hit("throw-null:unreachable-illegal-operand");
                continue;
            }
            if (type is null) continue;
            var exceptionType = new MemberType(new SimpleType("System"), "Exception");
            ts.Expression = NativeIntrinsicsAst.Reinterpret(exceptionType, ts.Expression.Detach());
        }
    }

    private static bool IsUnreachableAfterNativeThrow(ThrowStatement ts)
    {
        if (ts.Parent is not BlockStatement block) return false;
        var statements = block.Statements.ToList();
        var index = statements.IndexOf(ts);
        if (index <= 0) return false;
        return statements[index - 1] switch
        {
            ExpressionStatement { Expression: InvocationExpression inv }
                when inv.Target is MemberReferenceExpression { MemberName: "CallNative" } mr
                    && IsNativeIntrinsicsTarget(mr.Target)
                    && inv.Arguments.FirstOrNull() is PrimitiveExpression { Value: string fn }
                    && fn.StartsWith("sub_", StringComparison.Ordinal) => true,
            _ => false,
        };

        static bool IsNativeIntrinsicsTarget(Expression target) => target switch
        {
            IdentifierExpression { Identifier: "NativeIntrinsics" } => true,
            MemberReferenceExpression { MemberName: "NativeIntrinsics" } => true,
            TypeReferenceExpression { Type: SimpleType { Identifier: "NativeIntrinsics" } } => true,
            TypeReferenceExpression { Type: MemberType { MemberName: "NativeIntrinsics" } } => true,
            _ => false,
        };
    }

    private static bool IsIllegalThrowOperand(Expression operand, IType? type)
    {
        if (type is not null) return true;
        // A cast to a type not spelled as an exception cannot bind as a
        // throw operand; a cast to an exception type stays untouched.
        if (operand is CastExpression cast)
        {
            var name = cast.Type switch
            {
                SimpleType simple => simple.Identifier,
                MemberType member => member.MemberName,
                PrimitiveType primitive => primitive.Keyword,
                _ => null,
            };
            return name is not null && !name.EndsWith("Exception", StringComparison.Ordinal);
        }
        return false;
    }

    // `0L as Widget` / `(Widget)0L`: no reference conversion exists from a numeric
    // literal (CS0039), and `(int)null` does not bind either (CS0037). Both keep the
    // operand under a visible reinterpretation instead of being replaced with a
    // fabricated default. Identity and otherwise known-compatible casts (a string
    // literal cast to string, a boxed value cast to an interface it implements)
    // are genuine conversions and stay untouched.
    internal static void FixNumericReferenceCasts(SyntaxTree tree, ICompilation? compilation = null)
    {
        string? enclosingNs = null;
        var sites = new List<(AstNode Node, AstType Type, Expression Operand)>();
        var relational = new List<BinaryOperatorExpression>();
        AstWalk.ForEachNode(tree, n =>
        {
            switch (n)
            {
                case NamespaceDeclaration ns when enclosingNs is null:
                    enclosingNs = ns.Name ?? "";
                    break;
                case CastExpression cast:
                    sites.Add((cast, cast.Type, cast.Expression));
                    break;
                case AsExpression asexpr:
                    sites.Add((asexpr, asexpr.Type, asexpr.Expression));
                    break;
                case BinaryOperatorExpression bin when bin.Operator is BinaryOperatorType.LessThan or BinaryOperatorType.LessThanOrEqual
                    or BinaryOperatorType.GreaterThan or BinaryOperatorType.GreaterThanOrEqual:
                    relational.Add(bin);
                    break;
            }
        });
        enclosingNs ??= "";
        foreach (var bin in relational)
        {
            if (bin.Parent is null) continue;
            if (bin.Left is { } binLeft && UnwrapParens(binLeft) is CastExpression { Type: PrimitiveType { Keyword: "object" } } leftCast)
                binLeft.ReplaceWith(leftCast.Expression.Detach());
            if (bin.Right is { } binRight && UnwrapParens(binRight) is CastExpression { Type: PrimitiveType { Keyword: "object" } } rightCast)
                binRight.ReplaceWith(rightCast.Expression.Detach());
        }
        foreach (var (node, typeNode, rawOperand) in sites)
        {
            if (node.Parent is null) continue;
            var operand = UnwrapParens(rawOperand);
            // `(T)/*OpCode not supported: LdMemberToken*/`: the operand is an ILSpy
            // ErrorExpression placeholder (ldtoken has no C# spelling here). Keep the
            // failure visible as the delegate-placeholder shape instead of emitting
            // an empty cast, which does not bind (CS0119).
            if (operand is ErrorExpression)
            {
                node.ReplaceWith(NativeIntrinsicsAst.Reinterpret(
                    typeNode.Clone(), new PrimitiveExpression("unresolved member token")));
                continue;
            }
            // `(uint)(0 | int.MinValue)`: a constant int.MinValue cast to uint does not
            // bind (CS0221); the value spells exactly as the uint literal.
            if (typeNode is PrimitiveType { Keyword: "uint" } && IsIntMinValueConstant(operand))
            {
                node.ReplaceWith(new PrimitiveExpression(2147483648u));
                continue;
            }
            var target = typeNode.Annotation<TypeResolveResult>()?.Type
                ?? node.Annotation<ConversionResolveResult>()?.Type
                ?? node.Annotation<ResolveResult>()?.Type
                ?? TypeFromPrinted(typeNode, compilation, enclosingNs);
            if (node is AsExpression && IsReferenceTarget(target, typeNode)
                && (IsValueEscapeOperand(operand) || IsProvablyUnconvertible(operand, target)))
            {
                node.ReplaceWith(NativeIntrinsicsAst.Reinterpret(typeNode.Clone(), rawOperand.Detach()));
                continue;
            }
            if (operand is PrimitiveExpression or DefaultValueExpression)
            {
                // `object` is exempt: a numeric operand boxes legally, it is not null.
                if (target is null || target.Kind is not (TypeKind.Class or TypeKind.Interface or TypeKind.Delegate or TypeKind.Array)
                    || target.IsKnownType(KnownTypeCode.Object)) continue;
                if (operand is PrimitiveExpression { Value: null }) continue;
                if (operand is DefaultValueExpression { Type: null }) continue;
                if (IsKnownCompatibleOperand(operand, target, typeNode, compilation)) continue;
                node.ReplaceWith(NativeIntrinsicsAst.Reinterpret(typeNode.Clone(), rawOperand.Detach()));
            }
            else if (operand is NullReferenceExpression && !IsNullableTarget(target))
            {
                // PrimitiveType also spells the reference keywords object/string/dynamic.
                if (typeNode is PrimitiveType { Keyword: not ("object" or "string" or "dynamic") })
                {
                    node.ReplaceWith(NativeIntrinsicsAst.Reinterpret(typeNode.Clone(), rawOperand.Detach()));
                    continue;
                }
                if (target is null || target.Kind is not (TypeKind.Struct or TypeKind.Enum)) continue;
                node.ReplaceWith(NativeIntrinsicsAst.Reinterpret(typeNode.Clone(), rawOperand.Detach()));
            }
        }

        static bool IsReferenceTarget(IType? target, AstType printedType) =>
            target is not null
                ? target.Kind is TypeKind.Class or TypeKind.Interface or TypeKind.Delegate or TypeKind.Array
                    || target.IsKnownType(KnownTypeCode.Object)
                : printedType is not PrimitiveType;

        // Identity and known-compatible conversions are genuine casts: a string
        // literal cast to string (or to a base/interface of string), a numeric
        // literal boxed to an interface its type implements, and a default of the
        // target type itself. Anything not proven compatible stays residue.
        static bool IsKnownCompatibleOperand(Expression operand, IType target, AstType typeNode,
            ICompilation? compilation)
        {
            if (operand is DefaultValueExpression { Type: { } defaultType }
                && defaultType.ToString() == typeNode.ToString())
                return true;
            var source = operand.Annotation<ResolveResult>()?.Type
                ?? operand.Annotation<LocalResolveResult>()?.Type
                ?? (operand is DefaultValueExpression { Type: { } printed }
                    ? printed.Annotation<TypeResolveResult>()?.Type
                    : null)
                ?? PrimitiveLiteralType(operand, compilation);
            if (source is null || source.Kind is TypeKind.Unknown or TypeKind.TypeParameter)
                return false;
            return source.Equals(target)
                || source.GetAllBaseTypes().Any(b => b.Equals(target));
        }

        static IType? PrimitiveLiteralType(Expression operand, ICompilation? compilation)
        {
            if (compilation is null || operand is not PrimitiveExpression primitive) return null;
            var code = primitive.Value switch
            {
                string => KnownTypeCode.String,
                bool => KnownTypeCode.Boolean,
                char => KnownTypeCode.Char,
                sbyte => KnownTypeCode.SByte,
                byte => KnownTypeCode.Byte,
                short => KnownTypeCode.Int16,
                ushort => KnownTypeCode.UInt16,
                int => KnownTypeCode.Int32,
                uint => KnownTypeCode.UInt32,
                long => KnownTypeCode.Int64,
                ulong => KnownTypeCode.UInt64,
                float => KnownTypeCode.Single,
                double => KnownTypeCode.Double,
                decimal => KnownTypeCode.Decimal,
                _ => KnownTypeCode.None,
            };
            return code == KnownTypeCode.None ? null : compilation.FindType(code);
        }

        // A resolved source type that cannot convert to the target at all makes the
        // `as` a CS0039 (a value boxed to object, then `as` an interface it does not
        // implement): reinterpret is the compile-honest spelling. Guarded strictly on
        // annotations so genuine casts are untouched; an `(object)` cast operand is
        // resolved through to its inner type, since the boxing proves nothing.
        static bool IsProvablyUnconvertible(Expression operand, IType? target)
        {
            if (target is null) return false;
            var sourceExpr = operand is CastExpression { Type: PrimitiveType { Keyword: "object" } } objCast
                ? UnwrapParens(objCast.Expression) : operand;
            if (sourceExpr.Annotation<ResolveResult>()?.Type is not { } source) return false;
            if (source.Kind is TypeKind.Unknown or TypeKind.TypeParameter
                || target.Kind is TypeKind.Unknown or TypeKind.TypeParameter) return false;
            if (source.IsKnownType(KnownTypeCode.Object) || target.IsKnownType(KnownTypeCode.Object)) return false;
            if (source.Equals(target)) return false;
            if (source.GetAllBaseTypes().Any(b => b.Equals(target))
                || target.GetAllBaseTypes().Any(b => b.Equals(source))) return false;
            return !Equals(source.GetDefinition(), target.GetDefinition());
        }

        static bool IsValueEscapeOperand(Expression operand) => operand switch
        {
            InvocationExpression { Target: MemberReferenceExpression { MemberName: "Asm" or "CallNative" } } => true,
            InvocationExpression { Target: MemberReferenceExpression { MemberName: "Reinterpret", TypeArguments.Count: 1 } rw } =>
                rw.TypeArguments.SingleNode() is PrimitiveType { Keyword: "bool" or "char" or "sbyte" or "byte" or "short" or "ushort"
                    or "int" or "uint" or "long" or "ulong" or "float" or "double" } pr && pr.Keyword is not "string",
            CastExpression { Type: PrimitiveType { Keyword: "bool" or "char" or "sbyte" or "byte" or "short" or "ushort"
                or "int" or "uint" or "long" or "ulong" or "float" or "double" } } => true,
            _ => false,
        };

        static bool IsNullableTarget(IType? target) =>
            target is not null && target.Kind == TypeKind.Struct
            && target.Namespace == "System" && target.Name == "Nullable`1";
    }

}
