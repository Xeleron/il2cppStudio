using System.Diagnostics.CodeAnalysis;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using CallInstruction = ICSharpCode.Decompiler.IL.CallInstruction;

using Il2CppStudio.Core.Decompilation.Transforms;
namespace Il2CppStudio.Core.Decompilation.Transforms.Casts;

/// <summary>
/// Recovers the cast that stands behind object-typed placeholders: a boxed delegate construction, an object-valued
/// assignment or return, a struct or enum value cast whose operand is another value type.
/// </summary>
internal static class CastFixups
{
    [return: NotNullIfNotNull(nameof(e))]
    private static Expression? UnwrapParens(Expression? e) =>
        e is ParenthesizedExpression { Expression: { } inner } ? UnwrapParens(inner) : e;

    /// <summary>
    /// A shared generic body records a delegate argument at an all-<c>object</c> instantiation of the same delegate
    /// type — <c>(Action&lt;object&gt;)(Action&lt;T&gt;)x</c> — because the native code specialised the type argument
    /// away. C# then infers the type parameter as <c>object</c>, which can violate the parameter's constraints
    /// (CS0311). Dropping the cast lets inference use the precise delegate type the operand already has.
    /// </summary>
    public static void StripObjectDelegateCasts(SyntaxTree tree)
    {
        foreach (var cast in AstWalk.Collect<CastExpression>(tree))
        {
            if (cast.Parent is not InvocationExpression invocation) continue;
            if (invocation.Annotation<InvocationResolveResult>()?.Member is not IMethod method) continue;
            if (method.TypeParameters.Count == 0) continue;
            var index = invocation.Arguments.TakeWhile(a => a != cast).Count();
            if ((uint)index >= (uint)method.Parameters.Count) continue;
            var parameterType = method.Parameters[index].Type;
            if (parameterType is ByReferenceType byRef) parameterType = byRef.ElementType;
            if (parameterType is not ParameterizedType target || !AllObjectArguments(target)) continue;

            if (cast.Expression is null) continue;
            var operand = UnwrapParens(cast.Expression);
            var innerType = operand switch
            {
                CastExpression innerCast => innerCast.Type.Annotation<TypeResolveResult>()?.Type,
                ObjectCreateExpression create => create.Annotation<ResolveResult>()?.Type
                    ?? create.Type.Annotation<TypeResolveResult>()?.Type,
                _ => null,
            };
            if (innerType is null || innerType.Kind != TypeKind.Delegate) continue;
            if (AllObjectArguments(innerType)) continue;
            if (cast.Type.Annotation<TypeResolveResult>()?.Type is not { } outerCastType
                || !string.Equals(outerCastType.GetDefinition()?.FullName, target.GetDefinition()?.FullName, StringComparison.Ordinal)
                || !string.Equals(innerType.GetDefinition()?.FullName, target.GetDefinition()?.FullName, StringComparison.Ordinal))
                continue;

            cast.ReplaceWith(cast.Expression.Detach());
        }
    }

    /// <summary>
    /// <c>x = (object)value</c> where <c>x</c> is a class or interface: the boxing cast hides the very conversion the
    /// assignment needs, and assigning the value itself is the conversion the original code had.
    /// </summary>
    public static void StripObjectAssignmentCasts(SyntaxTree tree)
    {
        foreach (var cast in AstWalk.Collect<CastExpression>(tree))
        {
            if (cast.Parent is null) continue;
            if (cast.Type is not PrimitiveType { Keyword: "object" }) continue;
            var node = (AstNode)cast;
            while (node.Parent is ParenthesizedExpression) node = node.Parent;
            if (node.Parent is not AssignmentExpression { Operator: AssignmentOperatorType.Assign } assign || assign.Right != node)
                continue;
            // Whatever accepts the boxed object accepts the value itself: boxing is implicit at every such target.
            cast.ReplaceWith(cast.Expression.Detach());
        }
    }

    /// <summary>A store into <c>this</c> has no C# form (CS1604): the IL copies a value over its own <c>this</c>, and the
    /// fields it means are the ones the value already has.</summary>
    /// <summary>
    /// `null is T x` — a type test whose subject the lift lost, so it stands on the null literal. The pattern itself
    /// (`is T x`, CS8117 "value required, but found '<null>'") needs an expression, and a boxed null is exactly the
    /// subject semantics of the test: it is never of type T, and the designation stays definitely assigned as it was.
    /// </summary>
    /// <summary>A type parameter named <c>_</c> is legal in declarations and type
    /// arguments, but <c>x is _ value</c> parses as a discard pattern and fails.
    /// Rename only that parameter and its scoped type uses; nested owners that
    /// redeclare <c>_</c> keep their own binding.</summary>
    public static void RenameDiscardTypeParameters(SyntaxTree tree)
    {
        foreach (var declaration in AstWalk.Collect<TypeParameterDeclaration>(tree)
                     .Where(d => d.Name == "_")
                     .OrderByDescending(d => d.Ancestors.Count()).ToArray())
        {
            var owner = declaration.Parent;
            if (owner is null) continue;
            var taken = owner.Descendants.OfType<TypeParameterDeclaration>()
                .Select(d => d.Name).ToHashSet(StringComparer.Ordinal);
            var name = "_T";
            for (var i = 2; taken.Contains(name); i++) name = $"_T{i}";
            var constraints = owner.Descendants.OfType<Constraint>()
                .Where(c => c.TypeParameter.Identifier == "_"
                    && ReferenceEquals(NearestTypeParameterOwner(c), owner)).ToArray();
            var simples = owner.Descendants.OfType<SimpleType>()
                .Where(s => s.Identifier == "_"
                    && ReferenceEquals(NearestTypeParameterOwner(s), owner)).ToArray();
            declaration.Name = name;
            foreach (var constraint in constraints)
                constraint.TypeParameter.Identifier = name;
            foreach (var simple in simples)
                simple.Identifier = name;
            Diagnostics.ShapeCounters.Hit("discard-type-parameter:renamed");
        }

        // A leaked shared-generic parameter can also appear with no declaration
        // in scope. Its identity is already lost; object keeps the null/type
        // test shape legal without inventing a concrete type.
        foreach (var simple in AstWalk.Collect<SimpleType>(tree)
                     .Where(s => s.Identifier == "_" && NearestTypeParameterOwner(s) is null
                         && s.Parent is DeclarationExpression or VariableDeclarationStatement
                             or AsExpression or CastExpression).ToArray())
        {
            simple.ReplaceWith(new PrimitiveType("object"));
            Diagnostics.ShapeCounters.Hit("discard-type-parameter:unbound-object");
        }

        static AstNode? NearestTypeParameterOwner(AstNode node)
        {
            for (var parent = node.Parent; parent is not null; parent = parent.Parent)
            {
                var parameters = parent switch
                {
                    TypeDeclaration type => type.TypeParameters,
                    MethodDeclaration method => method.TypeParameters,
                    DelegateDeclaration del => del.TypeParameters,
                    _ => null,
                };
                if (parameters?.Any(p => p.Name == "_") == true)
                    return parent;
            }
            return null;
        }
    }

    public static void WrapNullPatternOperands(SyntaxTree tree)
    {
        foreach (var test in AstWalk.Collect<BinaryOperatorExpression>(tree, b => b.Operator == BinaryOperatorType.IsPattern))
        {
            if (test.Left is not NullReferenceExpression || test.Parent is null) continue;
            test.Left.ReplaceWith(new CastExpression(new PrimitiveType("object"), new NullReferenceExpression()));
        }
    }

    /// <summary>
    /// A cast of a value the lifter could not resolve — a raw-bits <c>NativeIntrinsics.Asm</c>/<c>Reinterpret</c> chain, or
    /// the <c>default(T).Member</c> placeholder written for a member no stub declares — has no conversion C# can prove:
    /// <c>(IEnumerable&lt;T&gt;)</c> of a value whose static type is unrelated fails (CS0030). Keep the native provenance
    /// and reinterpret instead, the same model the lifter uses for every other raw-bit move.
    /// </summary>
    public static void RetargetOpaqueCasts(SyntaxTree tree)
    {
        foreach (var cast in AstWalk.Collect<CastExpression>(tree))
        {
            if (cast.Parent is null || cast.Type is PrimitiveType { Keyword: "object" }) continue;
            // A pointer or void target cannot be a generic type argument, so those casts stay as they are.
            if (cast.Type is ComposedType { PointerRank: > 0 } or PrimitiveType { Keyword: "void" or "dynamic" }) continue;
            if (AstWalk.HasAny(cast.Type, static t => t is ComposedType { PointerRank: > 0 })) continue;
            // An integral cast of the raw long is provable by C# itself and already denotes the same bits.
            if (NativeEscapeSanitizer.IsIntegralPrimitive(cast.Type)
                && NativeEscapeSanitizer.IsAsmCall(UnwrapParens(cast.Expression), out _)) continue;
            if (!IsOpaqueLiftedValue(cast.Expression)) continue;
            cast.ReplaceWith(new InvocationExpression(
                NativeIntrinsicsAst.ReinterpretReference(cast.Type.Clone()),
                cast.Expression.Detach()));
        }
    }

    /// <summary>
    /// An inlined collection constructor stores an erased <c>object[]</c> into a typed array field through a double
    /// cast — <c>(list)._items = (object[])(object)items;</c> — which does not convert (CS0029). The native store
    /// is a plain pointer write, so reinterpret the erased array as the field's array type instead.
    /// </summary>
    public static void RetargetArrayStoreCasts(SyntaxTree tree)
    {
        foreach (var assign in AstWalk.Collect<AssignmentExpression>(tree))
        {
            if (assign.Operator != AssignmentOperatorType.Assign) continue;
            var left = UnwrapParens(assign.Left);
            var right = UnwrapParens(assign.Right);
            if (right is InvocationExpression
                {
                    Target: MemberReferenceExpression { MemberName: "Reinterpret", TypeArguments.Count: 1 } reintMr,
                    Arguments.Count: 1,
                }
                && reintMr.TypeArguments.Single() is ComposedType { BaseType: PrimitiveType { Keyword: "object" }, ArraySpecifiers.Count: > 0 } objArrType
                && left is MemberReferenceExpression { MemberName: "_items" } itemsMr
                && UnwrapParens(itemsMr.Target) is IdentifierExpression itemsRecv
                && FindDeclaredSingleGenericArg(itemsRecv) is { } itemsElemArg)
            {
                var arrayAst = new ComposedType { BaseType = itemsElemArg.Clone() };
                foreach (var spec in objArrType.ArraySpecifiers)
                    arrayAst.ArraySpecifiers.Add((ArraySpecifier)spec.Clone());
                reintMr.TypeArguments.Single().ReplaceWith(arrayAst);
                continue;
            }
            if (left.Annotation<ResolveResult>()?.Type is not { } leftType || leftType.Kind != TypeKind.Array) continue;
            if (right is not CastExpression outer) continue;
            var inner = UnwrapParens(outer.Expression);
            if (inner is not CastExpression innerCast || innerCast.Type is not PrimitiveType { Keyword: "object" }) continue;
            var operand = UnwrapParens(innerCast.Expression);
            if (operand.Annotation<ResolveResult>()?.Type is { } operandType && operandType.Equals(leftType))
            {
                assign.Right.ReplaceWith(operand.Detach());
                continue;
            }
            // The field annotation may resolve against the erased shared spec (object[]); the
            // receiver variable's declared instantiation carries the real field/element type.
            AstType astType;
            var leftMember = left as MemberReferenceExpression;
            var receiver = leftMember is not null
                ? UnwrapParens(leftMember.Target) as IdentifierExpression
                : null;
            var receiverType = receiver?.Annotation<ResolveResult>()?.Type
                ?? receiver?.Annotation<LocalResolveResult>()?.Type;
            var declaredArg = receiver is not null ? FindDeclaredSingleGenericArg(receiver) : null;
            var specializedFieldType = leftMember is not null
                ? receiverType?.GetFields(f => f.Name == leftMember.MemberName).FirstOrDefault()?.ReturnType
                : null;
            if (specializedFieldType is { Kind: TypeKind.Array } && leftType is ArrayType leftArr0 && !IsObjectArray(specializedFieldType))
                astType = new TypeSystemAstBuilder().ConvertType(specializedFieldType);
            else if (declaredArg is not null && leftType is ArrayType leftArrDecl && leftArrDecl.ElementType.IsKnownType(KnownTypeCode.Object))
            {
                var elemAst = declaredArg.Clone();
                if (elemAst is ComposedType existing && existing.PointerRank == 0 && !existing.HasNullableSpecifier)
                {
                    existing.ArraySpecifiers.InsertAfter(null, new ArraySpecifier(leftArrDecl.Dimensions));
                    astType = existing;
                }
                else
                {
                    var arrayAst = new ComposedType { BaseType = elemAst };
                    arrayAst.ArraySpecifiers.Add(new ArraySpecifier(leftArrDecl.Dimensions));
                    astType = arrayAst;
                }
            }
            else if (specializedFieldType is { Kind: TypeKind.Array })
                astType = new TypeSystemAstBuilder().ConvertType(specializedFieldType);
            else if (receiverType is ParameterizedType pt && pt.TypeArguments.Count == 1
                && leftType is ArrayType leftArr && leftArr.ElementType.IsKnownType(KnownTypeCode.Object))
            {
                var elemAst = new TypeSystemAstBuilder().ConvertType(pt.TypeArguments[0]);
                if (elemAst is ComposedType existing && existing.PointerRank == 0 && !existing.HasNullableSpecifier)
                {
                    existing.ArraySpecifiers.InsertAfter(null, new ArraySpecifier(leftArr.Dimensions));
                    astType = existing;
                }
                else
                {
                    var arrayAst = new ComposedType { BaseType = elemAst };
                    arrayAst.ArraySpecifiers.Add(new ArraySpecifier(leftArr.Dimensions));
                    astType = arrayAst;
                }
            }
            else
                astType = new TypeSystemAstBuilder().ConvertType(leftType);
            assign.Right.ReplaceWith(new InvocationExpression(
                NativeIntrinsicsAst.ReinterpretReference(astType),
                operand.Detach()));
        }

    }

    /// <summary>True for expressions built entirely from native fallbacks (see <see cref="RetargetOpaqueCasts"/>).</summary>
    private static bool IsOpaqueLiftedValue(Expression e, bool underMember = false)
    {
        e = UnwrapParens(e);
        switch (e)
        {
            case MemberReferenceExpression mr:
                return IsOpaqueLiftedValue(mr.Target, underMember: true);
            case DefaultValueExpression:
                return underMember;   // default(T).Member — the unresolvable-member placeholder, not a real default value
            case InvocationExpression { Target: MemberReferenceExpression { MemberName: "Asm" or "Reinterpret" } }:
                return true;
            default:
                return false;
        }
    }

    /// <summary>
    /// Removes or materializes unbound generic casts emitted by shared-generic recovery
    /// (e.g. <c>((Dictionary&lt;, &gt;)(object)dict).Count</c> or <c>((List&lt;&gt;)(object)other)._size</c>)
    /// that would fail to compile with CS7003.
    /// </summary>
    internal static void RepairUnboundGenericCasts(SyntaxTree tree, ICompilation? compilation)
    {
        var enclosingNs = AstWalk.Collect<NamespaceDeclaration>(tree).FirstOrDefault()?.Name ?? "";
        foreach (var cast in AstWalk.Collect<CastExpression>(tree))
        {
            if (!AstWalk.IsAttachedTo(cast, tree) || cast.Expression is null || cast.Type is null) continue;
            if (!TryFindUnboundGenericNode(cast.Type, out var castName, out var typeArgs)) continue;

            var castArity = typeArgs.Count;
            var raw = UnwrapParens(cast.Expression);
            var inner = raw is CastExpression { Type: PrimitiveType { Keyword: "object" }, Expression: { } innerRaw }
                ? UnwrapParens(innerRaw)
                : raw;
            if (inner is null) continue;

            var innerType = inner.Annotation<ResolveResult>()?.Type
                ?? inner.Annotation<LocalResolveResult>()?.Type
                ?? (inner as MemberReferenceExpression)?.GetSymbol() switch
                {
                    IField f => f.ReturnType,
                    IProperty p => p.ReturnType,
                    _ => null,
                }
                ?? FindDeclaredMemberOrLocalType(inner, compilation, enclosingNs);

            if (innerType is not null
                && innerType.Name == castName
                && innerType.TypeArguments.Count == castArity)
            {
                var replacement = inner.Detach();
                if (cast.Parent is ParenthesizedExpression paren
                    && replacement is IdentifierExpression or MemberReferenceExpression)
                {
                    paren.ReplaceWith(replacement);
                }
                else
                {
                    cast.ReplaceWith(replacement);
                }
                continue;
            }

            foreach (var ta in typeArgs.ToList())
            {
                if (ta is SimpleType { Identifier: null or "" })
                    ta.ReplaceWith(new PrimitiveType("object"));
            }
        }

        // Align Unsafe.As<Foo<T>, Foo<>>(ref x) -> Unsafe.As<Foo<T>, Foo<T>>(ref x) when the
        // destination type is an unbound generic with the same definition name and arity as the source.
        foreach (var inv in AstWalk.Collect<InvocationExpression>(tree))
        {
            if (!AstWalk.IsAttachedTo(inv, tree)) continue;
            if (inv.Target is not MemberReferenceExpression { MemberName: "As", TypeArguments.Count: 2 } target) continue;
            if (target.Target is not (IdentifierExpression { Identifier: "Unsafe" }
                or MemberReferenceExpression { MemberName: "Unsafe" }
                or TypeReferenceExpression { Type: SimpleType { Identifier: "Unsafe" } or MemberType { MemberName: "Unsafe" } }))
                continue;
            var fromType = target.TypeArguments.ElementAt(0);
            var toType = target.TypeArguments.ElementAt(1);
            if (!TryFindUnboundGenericNode(toType, out var toName, out var toArgs)) continue;
            if (TryFindUnboundGenericNode(fromType, out _, out _)) continue;
            var (fromName, fromArity) = fromType switch
            {
                SimpleType st => (st.Identifier ?? "", st.TypeArguments.Count),
                MemberType mt => (mt.MemberName ?? "", mt.TypeArguments.Count),
                _ => ("", -1),
            };
            if (fromName == toName && fromArity == toArgs.Count)
                toType.ReplaceWith(fromType.Clone());
        }

        // Materialize any remaining unbound generic type arguments outside typeof(...).
        foreach (var typeNode in AstWalk.Collect<AstType>(tree))
        {
            if (!AstWalk.IsAttachedTo(typeNode, tree)) continue;
            if (typeNode.Ancestors.Any(static a => a is TypeOfExpression)) continue;
            AstNodeCollection<AstType>? args = typeNode switch
            {
                SimpleType { TypeArguments.Count: > 0 } st => st.TypeArguments,
                MemberType { TypeArguments.Count: > 0 } mt => mt.TypeArguments,
                _ => null,
            };
            if (args is null) continue;
            if (!args.Any(static a => a is SimpleType { Identifier: null or "", TypeArguments.Count: 0 })) continue;
            var def = typeNode.Annotation<TypeResolveResult>()?.Type?.GetDefinition();
            var idx = 0;
            foreach (var ta in args.ToList())
            {
                if (ta is SimpleType { Identifier: null or "", TypeArguments.Count: 0 })
                {
                    var isValueType = def is not null && idx < def.TypeParameters.Count && def.TypeParameters[idx].HasValueTypeConstraint;
                    ta.ReplaceWith(new PrimitiveType(isValueType ? "int" : "object"));
                }
                idx++;
            }
        }

    }

    public static void RetargetInvalidValueCasts(SyntaxTree tree, ICompilation? compilation = null)
    {
        var enclosingNs = AstWalk.Collect<NamespaceDeclaration>(tree).FirstOrDefault()?.Name ?? "";
        foreach (var cast in AstWalk.Collect<CastExpression>(tree))
        {
            if (!AstWalk.IsAttachedTo(cast, tree)) continue;
            if (cast.Annotations.OfType<CallInstruction>().Any(call => call.Method is { IsOperator: true, Name: "op_Implicit" or "op_Explicit" }))
                continue;
            if (cast.Type is null or ComposedType) continue;
            if (cast.Expression is null) continue;
            var operand = UnwrapParens(cast.Expression);
            if (operand is null) continue;
            var target = cast.Type.Annotation<TypeResolveResult>()?.Type is { Kind: not TypeKind.Unknown } tt
                ? tt
                : CompileFixups.TypeFromPrinted(cast.Type, compilation, enclosingNs);
            var source = operand.Annotation<ResolveResult>()?.Type
                ?? operand.Annotation<LocalResolveResult>()?.Type
                ?? (operand as MemberReferenceExpression)?.GetSymbol() switch
                {
                    IField f => f.ReturnType,
                    IProperty p => p.ReturnType,
                    _ => null,
                }
                ?? (operand is DefaultValueExpression { Type: { } dveType }
                    ? dveType.Annotation<TypeResolveResult>()?.Type ?? CompileFixups.TypeFromPrinted(dveType, compilation, enclosingNs)
                    : null)
                ?? (operand is PrimitiveExpression pe ? ResolvePrimitiveLiteralType(pe.Value, compilation) : null)
                ?? (operand is CastExpression ce ? ResolveCastTargetType(ce.Type, compilation, enclosingNs) : null)
                ?? FindDeclaredMemberOrLocalType(operand, compilation, enclosingNs);
            if (operand is ConditionalExpression condExpr)
            {
                var isNullMix = condExpr.TrueExpression is NullReferenceExpression or DefaultValueExpression
                    || condExpr.FalseExpression is NullReferenceExpression or DefaultValueExpression;
                var branch = UnwrapParens(
                    condExpr.TrueExpression is NullReferenceExpression or DefaultValueExpression
                        ? condExpr.FalseExpression
                        : condExpr.TrueExpression);
                // A null-mixed conditional's C# type is the non-null branch's type; prefer the declared local
                // type over a stale conditional annotation (which can name a base type and hide CS0030).
                var branchType = isNullMix ? ResolveBranchType(branch, compilation, enclosingNs) : null;
                if (branchType is { Kind: not (TypeKind.Unknown or TypeKind.TypeParameter) })
                    source = branchType;
                else if (source is null)
                    source = branch.Annotation<ResolveResult>()?.Type
                        ?? branch.Annotation<LocalResolveResult>()?.Type
                        ?? (branch as MemberReferenceExpression)?.GetSymbol() switch
                        {
                            IField bf => bf.ReturnType,
                            IProperty bp => bp.ReturnType,
                            _ => null,
                        }
                        ?? FindDeclaredMemberOrLocalType(branch, compilation, enclosingNs);
            }
            if (operand is InvocationExpression
                && (source is null || source.IsKnownType(KnownTypeCode.Object) || source.Kind is TypeKind.Unknown or TypeKind.TypeParameter)
                && ResolveInvocationReturnType(operand, compilation, enclosingNs) is { Kind: not TypeKind.Unknown } invokedSource)
            {
                source = invokedSource;
            }

            // Round-trip `(string)(int)(stringExpr)` -> `stringExpr`: native code passed the managed string pointer
            // through a 32-bit int slot and cast back to string.
            var roundTripOp = operand is UncheckedExpression uoe ? UnwrapParens(uoe.Expression) : operand;
            if ((cast.Type is PrimitiveType { Keyword: "string" } || target?.IsKnownType(KnownTypeCode.String) == true)
                && roundTripOp is CastExpression innerCast
                && innerCast.Type is PrimitiveType { Keyword: "sbyte" or "byte" or "short" or "ushort" or "int" or "uint" or "long" or "ulong" or "nint" or "nuint" })
            {
                var innerExpr = UnwrapParens(innerCast.Expression);
                var innerType = innerExpr.Annotation<ResolveResult>()?.Type ?? innerExpr.Annotation<LocalResolveResult>()?.Type;
                if (innerType?.IsKnownType(KnownTypeCode.String) == true || IsKnownStringExpr(innerExpr) || IsStringAddition(innerExpr))
                {
                    cast.ReplaceWith(innerExpr.Detach());
                    continue;
                }
            }

            // Cast from a concrete non-object class (e.g. `(KeyCode)this`, `(int)(text + ch)`) to a value/enum/primitive
            // has no C# conversion (CS0030). Wait until object/ValueType/Enum are excluded (unboxing is legal).
            var targetIsScalarOrValue = target is { Kind: TypeKind.Struct or TypeKind.Enum }
                && !(target.Namespace == "System" && target.Name == "Nullable`1")
                || cast.Type is PrimitiveType { Keyword: not ("object" or "string" or "dynamic" or "void") };

            // Casting a ValueTuple<T1, ...> to a scalar/enum/primitive (e.g. `(int)(userRank)` on `(int, int)`)
            // comes from reading the low register of a register-returned tuple: recover `operand.Item1`.
            if (targetIsScalarOrValue
                && TryGetRegisterTupleFirstElement(source, target, out var firstTupleElem)
                && IsScalarOrEnum(firstTupleElem))
            {
                var receiver = operand is IdentifierExpression or MemberReferenceExpression or InvocationExpression
                    or IndexerExpression or ThisReferenceExpression
                    ? operand.Detach()
                    : new ParenthesizedExpression(operand.Detach());
                var item1 = new MemberReferenceExpression(receiver, "Item1");
                var samePrimitive = cast.Type is PrimitiveType pt && firstTupleElem.GetDefinition()?.KnownTypeCode == pt.Keyword switch
                {
                    "bool" => KnownTypeCode.Boolean,
                    "sbyte" => KnownTypeCode.SByte,
                    "byte" => KnownTypeCode.Byte,
                    "short" => KnownTypeCode.Int16,
                    "ushort" => KnownTypeCode.UInt16,
                    "int" => KnownTypeCode.Int32,
                    "uint" => KnownTypeCode.UInt32,
                    "long" => KnownTypeCode.Int64,
                    "ulong" => KnownTypeCode.UInt64,
                    "float" => KnownTypeCode.Single,
                    "double" => KnownTypeCode.Double,
                    "char" => KnownTypeCode.Char,
                    _ => KnownTypeCode.None,
                };
                if ((target is not null && firstTupleElem.Equals(target)) || samePrimitive)
                    cast.ReplaceWith(item1);
                else
                    cast.ReplaceWith(new CastExpression(cast.Type.Clone(), item1));
                continue;
            }

            if (targetIsScalarOrValue
                && source is { IsReferenceType: true, Kind: TypeKind.Class or TypeKind.Array or TypeKind.Delegate or TypeKind.Interface }
                && !source.IsKnownType(KnownTypeCode.Object)
                && source.FullName is not ("System.ValueType" or "System.Enum")
                && !HasUserConversion(source, target))
            {
                cast.ReplaceWith(new InvocationExpression(
                    NativeIntrinsicsAst.ReinterpretReference(cast.Type.Clone()), cast.Expression.Detach()));
                continue;
            }

            // Cast from a non-literal primitive scalar/integer to a concrete non-object reference type (e.g. `(TMP_TextSelector_B)num10`):
            // literals are handled as null/default by FixNumericReferenceCasts, while non-literal raw bits must Reinterpret.
            if (target is { IsReferenceType: true, Kind: TypeKind.Class or TypeKind.Interface or TypeKind.Delegate }
                && !target.IsKnownType(KnownTypeCode.Object)
                && operand is not (PrimitiveExpression or DefaultValueExpression or NullReferenceExpression)
                && source is not null
                && source.Kind is TypeKind.Struct or TypeKind.Enum
                && (source.FullName is "System.IntPtr" or "System.UIntPtr" || source.GetDefinition()?.KnownTypeCode is >= KnownTypeCode.Boolean and <= KnownTypeCode.Double)
                && !HasUserConversion(source, target))
            {
                cast.ReplaceWith(new InvocationExpression(
                    NativeIntrinsicsAst.ReinterpretReference(cast.Type.Clone()), cast.Expression.Detach()));
                continue;
            }

            // Out-of-scope type parameter leaked from a generic member (e.g. `(U)(object)0`):
            // drop the unbindable cast and keep the boxed/object representation.
            if (target is ITypeParameter leakedTp
                && !(cast.Ancestors.OfType<TypeDeclaration>()
                        .SelectMany(td => td.TypeParameters.Select(tp => tp.Name))
                        .Concat(cast.Ancestors.OfType<MethodDeclaration>()
                            .SelectMany(md => md.TypeParameters.Select(tp => tp.Name))))
                    .Contains(leakedTp.Name))
            {
                if (operand is CastExpression { Type: PrimitiveType { Keyword: "object" } })
                    cast.ReplaceWith(cast.Expression.Detach());
                else
                    cast.ReplaceWith(new CastExpression(new PrimitiveType("object"), cast.Expression.Detach()));
                continue;
            }

            // Cast to a generic type parameter from a concrete class/struct (`(T)enum.ToString()`):
            // C# only allows explicit conversion to T from object, T itself or its constraints (CS0030).
            // The IL unboxes through object, so spell the boxing intermediary.
            var targetIsTypeParameter = target is { Kind: TypeKind.TypeParameter }
                || (target is null && cast.Type is SimpleType { TypeArguments.Count: 0 } typeParamAst
                    && (cast.Ancestors.OfType<TypeDeclaration>()
                            .SelectMany(td => td.TypeParameters.Select(tp => tp.Name))
                            .Concat(cast.Ancestors.OfType<MethodDeclaration>()
                                .SelectMany(md => md.TypeParameters.Select(tp => tp.Name))))
                        .Contains(typeParamAst.Identifier));
            if (targetIsTypeParameter
                && source is { Kind: not (TypeKind.Unknown or TypeKind.TypeParameter or TypeKind.Null or TypeKind.Interface) }
                && !source.IsKnownType(KnownTypeCode.Object)
                && operand is not CastExpression { Type: PrimitiveType { Keyword: "object" } })
            {
                // A by-ref-like value cannot be boxed; a numeric target takes its address bits.
                if (IsByRefLike(source))
                    cast.ReplaceWith(new CastExpression(cast.Type.Clone(), cast.Expression.Detach()));
                else
                    cast.ReplaceWith(new CastExpression((AstType)cast.Type.Clone(),
                        new CastExpression(new PrimitiveType("object"), cast.Expression.Detach())));
                continue;
            }

            // Boxing a value type to a class it does not derive from (`(Enum)pair`) is CS0030; boxing
            // through object is the conversion the IL performed (box + castclass).
            if (source is { Kind: TypeKind.Struct or TypeKind.Enum }
                && target is { Kind: TypeKind.Class } && !target.IsKnownType(KnownTypeCode.Object)
                && !source.GetAllBaseTypes().Any(b => b.Equals(target) || b.FullName == target.FullName)
                && !HasUserConversion(source, target))
            {
                // A by-ref-like value cannot be boxed; a numeric target takes its address bits.
                if (IsByRefLike(source))
                    cast.ReplaceWith(new CastExpression(cast.Type.Clone(), cast.Expression.Detach()));
                else
                    cast.ReplaceWith(new CastExpression((AstType)cast.Type.Clone(),
                        new CastExpression(new PrimitiveType("object"), cast.Expression.Detach())));
                continue;
            }

            // Disjoint concrete classes / delegates (e.g. `(TMP_TextSelector_B)rectTransform`) cannot convert directly in C# (CS0030).
            if (target is { Kind: TypeKind.Class or TypeKind.Delegate } && !target.IsKnownType(KnownTypeCode.Object)
                && source is { Kind: TypeKind.Class or TypeKind.Delegate } && !source.IsKnownType(KnownTypeCode.Object)
                && target.TypeArguments.Count == 0 && source.TypeArguments.Count == 0
                && !source.GetAllBaseTypes().Any(b => b.Equals(target) || b.FullName == target.FullName)
                && !target.GetAllBaseTypes().Any(b => b.Equals(source) || b.FullName == source.FullName)
                && !HasUserConversion(source, target))
            {
                cast.ReplaceWith(new InvocationExpression(
                    NativeIntrinsicsAst.ReinterpretReference(cast.Type.Clone()), cast.Expression.Detach()));
                continue;
            }

            // Non-primitive struct <-> numeric/bool primitive cast has no built-in C# conversion (CS0030).
            if (IsNonPrimitiveStruct(source)
                && (cast.Type is PrimitiveType { Keyword: not ("object" or "string" or "dynamic" or "void") } || IsNumericOrBoolPrimitive(target))
                && !HasUserConversion(source, target))
            {
                cast.ReplaceWith(new InvocationExpression(
                    NativeIntrinsicsAst.ReinterpretReference(cast.Type.Clone()), cast.Expression.Detach()));
                continue;
            }
            if (IsNonPrimitiveStruct(target) && IsNumericOrBoolPrimitive(source) && !HasUserConversion(source, target))
            {
                if (IsZeroLiteral(operand))
                    cast.ReplaceWith(new DefaultValueExpression(cast.Type.Clone()));
                else
                    cast.ReplaceWith(new InvocationExpression(
                        NativeIntrinsicsAst.ReinterpretReference(cast.Type.Clone()), cast.Expression.Detach()));
                continue;
            }

            if (cast.Type is PrimitiveType) continue;
            if (target is null || target.Kind is not (TypeKind.Struct or TypeKind.Enum)) continue;
            if (source is null || source.Kind is not (TypeKind.Struct or TypeKind.TypeParameter)) continue;
            if (target.Kind == TypeKind.Enum || source.Kind == TypeKind.Enum) continue;
            if (source.TypeArguments.Count > 0 || target.TypeArguments.Count > 0) continue;
            if (source.GetDefinition() is { } sourceDef && target.GetDefinition() is { } targetDef && sourceDef == targetDef) continue;
            if (HasUserConversion(source, target)) continue;
            var repl = new InvocationExpression(
                NativeIntrinsicsAst.ReinterpretReference(cast.Type.Clone()), cast.Expression.Detach());
            cast.ReplaceWith(repl);
        }

    }

    private static IType? FindDeclaredMemberOrLocalType(Expression expr, ICompilation? comp, string ns)
    {
        if (expr is ThisReferenceExpression)
        {
            if (expr.GetParent<TypeDeclaration>() is { } enclosingTd)
            {
                if (enclosingTd.GetSymbol() is IType enclosingType && enclosingType.Kind != TypeKind.Unknown)
                    return enclosingType;
                return CompileFixups.TypeFromPrinted(new SimpleType(enclosingTd.Name), comp, ns);
            }
            return null;
        }
        if (expr is not IdentifierExpression id) return null;
        AstType? astType = null;
        if (expr.GetParent<MethodDeclaration>() is { } md)
        {
            astType = md.Parameters.FirstOrDefault(p => p.Name == id.Identifier)?.Type
                ?? md.Body?.Descendants.OfType<VariableDeclarationStatement>()
                    .FirstOrDefault(v => v.Variables.Any(vi => vi.Name == id.Identifier))?.Type;
        }
        if (astType is null && expr.GetParent<TypeDeclaration>() is { } td)
        {
            astType = td.Members.OfType<FieldDeclaration>()
                    .FirstOrDefault(f => f.Variables.Any(v => v.Name == id.Identifier))?.ReturnType
                ?? td.Members.OfType<PropertyDeclaration>()
                    .FirstOrDefault(p => p.Name == id.Identifier)?.ReturnType;
        }
        return astType is null ? null
            : astType.Annotation<TypeResolveResult>()?.Type
              ?? CompileFixups.TypeFromPrinted(astType, comp, ns);
    }

    // Only a two-element tuple whose elements fit one register can be the
    // low-register read this respell recovers; wider tuples are memory
    // returned, and a widening cast would sign-extend Item1 instead of
    // preserving the packed bits. Both decline visibly.
    private static bool TryGetRegisterTupleFirstElement(IType? type, IType? target, out IType first)
    {
        IReadOnlyList<IType>? elements = type switch
        {
            TupleType tt => tt.ElementTypes,
            ParameterizedType { Namespace: "System", Name: "ValueTuple" } vt => vt.TypeArguments,
            _ => null,
        };
        first = SpecialType.UnknownType;
        if (elements is not { Count: 2 }) return false;
        if (!elements.All(IsScalarOrEnum)) return false;
        if (elements.Sum(ScalarWidth) > 8) return false;
        if (target is not null && ScalarWidth(target) > ScalarWidth(elements[0])) return false;
        first = elements[0];
        return true;
    }

    private static int ScalarWidth(IType t) => t.GetDefinition()?.KnownTypeCode switch
    {
        KnownTypeCode.Boolean or KnownTypeCode.SByte or KnownTypeCode.Byte => 1,
        KnownTypeCode.Int16 or KnownTypeCode.UInt16 or KnownTypeCode.Char => 2,
        KnownTypeCode.Int32 or KnownTypeCode.UInt32 or KnownTypeCode.Single => 4,
        KnownTypeCode.Int64 or KnownTypeCode.UInt64 or KnownTypeCode.Double => 8,
        _ => t.FullName is "System.IntPtr" or "System.UIntPtr" ? 8 : 8,
    };

    private static bool IsScalarOrEnum(IType t) =>
        t.Kind == TypeKind.Enum
        || t.Kind == TypeKind.Struct && (t.FullName is "System.IntPtr" or "System.UIntPtr"
            || t.GetDefinition()?.KnownTypeCode is >= KnownTypeCode.Boolean and <= KnownTypeCode.Double);

    /// <summary>
    /// A cast of a struct value to its own pointer type has no conversion (<c>(Struct*)structValue</c> is CS0030):
    /// the value already is the struct, so spell the raw-bits move as the Reinterpret shim the lifter uses for
    /// every other unresolved move. Pointer casts of integral operands are legal and stay untouched.
    /// </summary>
    public static void RetargetStructPointerCasts(SyntaxTree tree)
    {
        foreach (var cast in AstWalk.Collect<CastExpression>(tree))
        {
            if (cast.Parent is null) continue;
            if (cast.Type is ComposedType) continue;
            if (UnwrapParens(cast.Expression) is not UnaryOperatorExpression { Operator: UnaryOperatorType.AddressOf, Expression: var addressInner })
                continue;
            var innerType = addressInner.Annotation<ResolveResult>()?.Type
                ?? addressInner.Annotation<LocalResolveResult>()?.Type;
            var castType = cast.Type.Annotation<TypeResolveResult>()?.Type;
            var matches = castType is { Kind: TypeKind.Struct } && castType.Equals(innerType);
            if (!matches) continue;
            cast.ReplaceWith(addressInner.Detach());
        }
        foreach (var cast in AstWalk.Collect<CastExpression>(tree))
        {
            if (cast.Parent is null) continue;
            if (cast.Type is not ComposedType { PointerRank: 1, ArraySpecifiers.Count: 0 } pointer) continue;
            if (cast.Annotations.OfType<CallInstruction>().Any(call => call.Method is { IsOperator: true, Name: "op_Implicit" or "op_Explicit" })) continue;
            // Only the dereferenced-member shape is invalid: a bare cast to a pointer is a legal
            // address reinterpretation when the operand holds an address (e.g. an int local).
            var parent = cast.Parent;
            while (parent is ParenthesizedExpression) parent = parent.Parent;
            var parentPtrRef = parent as PointerReferenceExpression;
            var parentDeref = parent is UnaryOperatorExpression { Operator: UnaryOperatorType.Dereference } derefNode ? derefNode : null;
            if (parentPtrRef is null && parentDeref is null) continue;
            if (cast.Expression is null) continue;
            var operand = UnwrapParens(cast.Expression);
            if (parentDeref is not null
                && operand is UnaryOperatorExpression { Operator: UnaryOperatorType.Dereference, Expression: var innerPtr })
            {
                var innerUnwrapped = UnwrapParens(innerPtr);
                AstType? innerBaseAst = innerUnwrapped switch
                {
                    CastExpression { Type: ComposedType { PointerRank: 1, ArraySpecifiers.Count: 0 } innerPtrType } => innerPtrType.BaseType,
                    InvocationExpression { Target: MemberReferenceExpression { MemberName: "AsPointer", TypeArguments.Count: 1 } asPtrMr } => asPtrMr.TypeArguments.First(),
                    _ => null,
                };
                if (innerBaseAst is not null)
                {
                    var outerBase = pointer.BaseType.Annotation<TypeResolveResult>()?.Type;
                    var innerBase = innerBaseAst.Annotation<TypeResolveResult>()?.Type;
                    var sameBase = outerBase is not null && innerBase is not null
                        ? outerBase.GetDefinition() is { } outerDef && innerBase.GetDefinition() is { } innerDef && outerDef.Equals(innerDef)
                        : pointer.BaseType.ToString() == innerBaseAst.ToString();
                    if (sameBase)
                    {
                        parentDeref.ReplaceWith(operand.Detach());
                        continue;
                    }
                }
            }
            var source = operand.Annotation<ResolveResult>()?.Type ?? operand.Annotation<LocalResolveResult>()?.Type;
            if (source is null || source.Kind != TypeKind.Struct) continue;
            // Primitive types are also Struct-kind in this type system; their pointer casts are legal.
            if (source.IsKnownType(KnownTypeCode.Boolean) || source.IsKnownType(KnownTypeCode.Char)
                || source.IsKnownType(KnownTypeCode.SByte) || source.IsKnownType(KnownTypeCode.Byte)
                || source.IsKnownType(KnownTypeCode.Int16) || source.IsKnownType(KnownTypeCode.UInt16)
                || source.IsKnownType(KnownTypeCode.Int32) || source.IsKnownType(KnownTypeCode.UInt32)
                || source.IsKnownType(KnownTypeCode.Int64) || source.IsKnownType(KnownTypeCode.UInt64)
                || source.IsKnownType(KnownTypeCode.IntPtr) || source.IsKnownType(KnownTypeCode.UIntPtr)
                || source.IsKnownType(KnownTypeCode.Single) || source.IsKnownType(KnownTypeCode.Double)
                || source.IsKnownType(KnownTypeCode.Decimal)) continue;
            var target = pointer.BaseType.Annotation<TypeResolveResult>()?.Type;
            var sourceDef = source.GetDefinition();
            var matches = target is not null
                ? sourceDef is not null && target.GetDefinition() is { } targetDef && sourceDef.Equals(targetDef)
                : pointer.BaseType.ToString() == source.Name
                    || pointer.BaseType.ToString() == new TypeSystemAstBuilder().ConvertType(source).ToString();
            if (parentDeref is not null)
            {
                if (matches)
                    parentDeref.ReplaceWith(operand.Detach());
                else
                    parentDeref.ReplaceWith(new InvocationExpression(
                        NativeIntrinsicsAst.ReinterpretReference(pointer.BaseType.Clone()),
                        operand.Detach()));
                continue;
            }
            if (!matches) continue;
            var repl = new InvocationExpression(
                NativeIntrinsicsAst.ReinterpretReference(pointer.BaseType.Clone()),
                operand.Detach());
            cast.ReplaceWith(repl);
            if (parentPtrRef is not null)
            {
                repl.Detach();
                var memberRef = new MemberReferenceExpression(repl, parentPtrRef.MemberName);
                foreach (var ta in parentPtrRef.TypeArguments)
                    memberRef.TypeArguments.Add((AstType)ta.Clone());
                parentPtrRef.ReplaceWith(memberRef);
            }
        }
    }

    /// <summary>
    /// <c>(SomeType)value</c> where <c>value</c> is typed by a generic parameter (CS0030: a type parameter converts only to
    /// <c>object</c> and to its constraints). The cast is what a runtime conversion would do, so it goes through
    /// <c>object</c>, which is legal for every type argument.
    /// </summary>
    public static void InsertObjectCastsFromTypeParameters(SyntaxTree tree)
    {
        foreach (var cast in AstWalk.Collect<CastExpression>(tree))
        {
            if (cast.Parent is null || cast.Type is ComposedType) continue;
            // An outer cast to object already boxes; wrapping again only doubles it.
            if (cast.Type is PrimitiveType { Keyword: "object" }) continue;
            if (cast.Expression is null) continue;
            var operand = UnwrapParens(cast.Expression);
            if (operand is CastExpression or ParenthesizedExpression) continue;
            if (operand.Annotation<ResolveResult>()?.Type is not { Kind: TypeKind.TypeParameter }) continue;
            // A by-ref-like value cannot be boxed; a numeric target takes its address bits.
            Expression replacement;
            try
            {
                replacement = operand.Annotation<ResolveResult>()?.Type is { } operandType
                    && operandType.GetDefinition()?.IsByRefLike == true
                    ? new CastExpression(cast.Type.Clone(), cast.Expression.Detach())
                    : new CastExpression((AstType)cast.Type.Clone(),
                        new CastExpression(new PrimitiveType("object"), cast.Expression.Detach()));
            }
            catch (InvalidOperationException)
            {
                replacement = new CastExpression((AstType)cast.Type.Clone(),
                    new CastExpression(new PrimitiveType("object"), cast.Expression.Detach()));
            }
            cast.ReplaceWith(replacement);
        }
    }

    /// <summary>
    /// Shared-generic delegate lambdas can erase their explicit parameter type to <c>object</c>
    /// inside a cast to the closed/generic delegate (<c>(Action&lt;T&gt;)((object v) =&gt; …)</c>,
    /// CS1661/CS1678). Retargets erased <c>object</c> parameters to the matching parameter type
    /// declared by the enclosing standard generic delegate cast when the parameter is not mutated.
    /// </summary>
    internal static void RetargetDelegateCastLambdaParameters(SyntaxTree tree)
    {
        foreach (var cast in AstWalk.Collect<CastExpression>(tree))
        {
            if (!TryGetStandardDelegateParameterTypes(cast.Type, out var delegateParams)) continue;

            AstNode? body;
            AstNodeCollection<ParameterDeclaration> lambdaParams;
            switch (UnwrapParens(cast.Expression))
            {
                case LambdaExpression lambda:
                    lambdaParams = lambda.Parameters;
                    body = lambda.Body;
                    break;
                case AnonymousMethodExpression anon:
                    lambdaParams = anon.Parameters;
                    body = anon.Body;
                    break;
                default:
                    continue;
            }

            if (lambdaParams.Count != delegateParams.Count || body is null) continue;

            var paramList = lambdaParams.ToList();
            for (var i = 0; i < paramList.Count; i++)
            {
                var param = paramList[i];
                if (param.ParameterModifier != ReferenceKind.None) continue;
                if (!IsErasedObjectType(param.Type)) continue;
                var targetType = delegateParams[i];
                if (targetType is null || IsErasedObjectType(targetType)) continue;
                if (IsParameterMutated(body, param.Name)) continue;
                param.Type = targetType.Clone();
            }
        }
    }

    private static bool TryGetStandardDelegateParameterTypes(AstType type, out List<AstType> paramTypes)
    {
        paramTypes = [];
        string? name;
        AstNodeCollection<AstType> typeArgs;
        switch (type)
        {
            case SimpleType { TypeArguments.Count: > 0 } st:
                name = st.Identifier;
                typeArgs = st.TypeArguments;
                break;
            case MemberType { TypeArguments.Count: > 0, Target: SimpleType { Identifier: "System" } or MemberType { MemberName: "System" } } mt:
                name = mt.MemberName;
                typeArgs = mt.TypeArguments;
                break;
            default:
                return false;
        }

        var args = typeArgs.ToList();
        switch (name)
        {
            case "Action":
                paramTypes = args;
                return true;
            case "Func" when args.Count >= 2:
                paramTypes = args.GetRange(0, args.Count - 1);
                return true;
            case "Predicate" when args.Count == 1:
                paramTypes = [args[0]];
                return true;
            case "Comparison" when args.Count == 1:
                paramTypes = [args[0], args[0]];
                return true;
            case "Converter" when args.Count == 2:
                paramTypes = [args[0]];
                return true;
            default:
                return false;
        }
    }

    private static bool IsErasedObjectType(AstType? type) => type switch
    {
        PrimitiveType { Keyword: "object" } => true,
        SimpleType { Identifier: "Object", TypeArguments.Count: 0 } => true,
        MemberType { MemberName: "Object", TypeArguments.Count: 0, Target: SimpleType { Identifier: "System" } or MemberType { MemberName: "System" } } => true,
        _ => false,
    };

    private static bool IsParameterMutated(AstNode body, string? name) =>
        AstWalk.HasAny(body, n => n switch
        {
            AssignmentExpression { Left: IdentifierExpression id } when id.Identifier == name => true,
            UnaryOperatorExpression { Operator: UnaryOperatorType.Increment or UnaryOperatorType.Decrement or UnaryOperatorType.PostIncrement or UnaryOperatorType.PostDecrement, Expression: IdentifierExpression id } when id.Identifier == name => true,
            DirectionExpression { Expression: IdentifierExpression id } when id.Identifier == name => true,
            _ => false,
        });

    private static bool AllObjectArguments(IType type) =>
        type.TypeArguments.Count > 0 && type.TypeArguments.All(a => a.IsKnownType(KnownTypeCode.Object));

    /// <summary>
    /// Unconstrained type-parameter equality against a cast null literal (<c>field == (T)(object)null</c>)
    /// is illegal in C# (CS0019). Rewrites it to <c>(object)field == null</c> when <c>T</c> has no
    /// reference-type (<c>class</c>) or concrete class base constraint.
    /// </summary>
    internal static void RepairUnconstrainedTypeParameterNullComparisons(SyntaxTree tree)
    {
        foreach (var bin in AstWalk.Collect<BinaryOperatorExpression>(tree))
        {
            if (bin.Operator is not (BinaryOperatorType.Equality or BinaryOperatorType.InEquality)) continue;
            if (bin.Parent is null) continue;
            if (bin.Right is { } rightSide && TryMatchNullCastToTypeParam(rightSide) is { } rightTp && IsUnconstrainedTypeParameter(bin, rightTp))
            {
                rightSide.ReplaceWith(new NullReferenceExpression());
                if (bin.Left is { } leftSide && UnwrapParens(leftSide) is not CastExpression { Type: PrimitiveType { Keyword: "object" } })
                    bin.Left = new CastExpression(new PrimitiveType("object"), leftSide.Detach());
            }
            else if (bin.Left is { } leftSide2 && TryMatchNullCastToTypeParam(leftSide2) is { } leftTp && IsUnconstrainedTypeParameter(bin, leftTp))
            {
                leftSide2.ReplaceWith(new NullReferenceExpression());
                if (bin.Right is { } rightSide2 && UnwrapParens(rightSide2) is not CastExpression { Type: PrimitiveType { Keyword: "object" } })
                    bin.Right = new CastExpression(new PrimitiveType("object"), rightSide2.Detach());
            }
        }

    }

    private static bool IsObjectArray(IType t) =>
        t is ArrayType arr && arr.ElementType.IsKnownType(KnownTypeCode.Object);

    private static AstType? FindDeclaredSingleGenericArg(IdentifierExpression id)
    {
        var body = id.GetParent<BlockStatement>();
        if (body is null) return null;
        for (var cur = id.Parent; cur is not null; cur = cur.Parent)
        {
            if (cur is BlockStatement block)
            {
                foreach (var vds in block.Statements.OfType<VariableDeclarationStatement>())
                {
                    if (!vds.Variables.Any(v => v.Name == id.Identifier)) continue;
                    var args = vds.Type switch
                    {
                        SimpleType { TypeArguments.Count: 1 } st => st.TypeArguments,
                        MemberType { TypeArguments.Count: 1 } mt => mt.TypeArguments,
                        _ => null,
                    };
                    if (args is null) return null;
                    var arg = args.Single();
                    if (arg is PrimitiveType { Keyword: "object" } or SimpleType { Identifier: "Object", TypeArguments.Count: 0 })
                        return null;
                    return arg;
                }
            }
            if (cur is EntityDeclaration) break;
        }
        return null;
    }

    private static bool TryFindUnboundGenericNode(AstType type, out string name, out AstNodeCollection<AstType> typeArgs)
    {
        switch (type)
        {
            case SimpleType st when st.TypeArguments.Count > 0
                && st.TypeArguments.Any(static a => a is SimpleType { Identifier: null or "" }):
                name = st.Identifier ?? "";
                typeArgs = st.TypeArguments;
                return true;
            case MemberType mt when mt.TypeArguments.Count > 0
                && mt.TypeArguments.Any(static a => a is SimpleType { Identifier: null or "" }):
                name = mt.MemberName ?? "";
                typeArgs = mt.TypeArguments;
                return true;
            case MemberType mt when mt.Target is not null:
                return TryFindUnboundGenericNode(mt.Target, out name, out typeArgs);
            default:
                name = "";
                typeArgs = null!;
                return false;
        }
    }

    private static bool IsStringAddition(Expression? e) => UnwrapParens(e) is BinaryOperatorExpression { Operator: BinaryOperatorType.Add } b
        && (IsKnownStringExpr(b.Left) || IsKnownStringExpr(b.Right));

    private static bool IsKnownStringExpr(Expression? e) => UnwrapParens(e) switch
    {
        PrimitiveExpression { Value: string } => true,
        null => false,
        var other => (other.Annotation<ResolveResult>()?.Type ?? other.Annotation<LocalResolveResult>()?.Type)?.IsKnownType(KnownTypeCode.String) == true,
    };

    private static bool HasUserConversion(IType? source, IType? target)
    {
        if (source is null || target is null) return false;
        static bool MatchesType(IType a, IType b) =>
            a.Equals(b)
            || (a.Kind != TypeKind.TypeParameter && b.Kind != TypeKind.TypeParameter
                && !string.IsNullOrEmpty(a.FullName) && a.FullName == b.FullName);
        static bool DeclaresConversion(IType owner, IType from, IType to)
        {
            var candidates = owner.GetMembers(m => m.Name is "op_Implicit" or "op_Explicit").OfType<IMethod>();
            if (owner.GetDefinition() is { } def)
                candidates = candidates.Concat(def.Methods.Where(m => m.Name is "op_Implicit" or "op_Explicit"));
            return candidates.Any(op =>
                (op.IsOperator || (op.IsStatic && op.Accessibility == Accessibility.Public))
                && op.Parameters.Count == 1
                && (MatchesType(op.Parameters[0].Type, from) || from.GetAllBaseTypes().Any(b => MatchesType(b, op.Parameters[0].Type)))
                && (MatchesType(op.ReturnType, to) || op.ReturnType.GetAllBaseTypes().Any(b => MatchesType(b, to))));
        }
        return DeclaresConversion(source, source, target) || DeclaresConversion(target, source, target);
    }

    private static bool IsByRefLike(IType? t)
    {
        if (t is null) return false;
        try { if (t.GetDefinition()?.IsByRefLike == true) return true; }
        catch (InvalidOperationException) { /* fall through to the structural check */ }
        return t.Kind == TypeKind.Struct && t.GetDefinition()?.Fields.Any(f =>
            f.ReturnType.Kind == TypeKind.ByReference
            || f.ReturnType.Name is "ByReference" or "Span" or "ReadOnlySpan") == true;
    }

    private static bool IsNonPrimitiveStruct(IType? t) =>
        t is { Kind: TypeKind.Struct }
        && t.TypeArguments.Count == 0
        && !(t.Namespace == "System" && t.Name == "Nullable`1")
        && t.FullName is not ("System.IntPtr" or "System.UIntPtr")
        && t.GetDefinition()?.KnownTypeCode is not (>= KnownTypeCode.Boolean and <= KnownTypeCode.Decimal);

    private static bool IsNumericOrBoolPrimitive(IType? t) =>
        t is not null && t.GetDefinition()?.KnownTypeCode is >= KnownTypeCode.Boolean and <= KnownTypeCode.Double;

    private static bool IsZeroLiteral(Expression? e) => e switch
    {
        DefaultValueExpression => true,
        PrimitiveExpression { Value: 0 or 0L or 0u or 0UL or 0f or 0d or false or (byte)0 or (sbyte)0 or (short)0 or (ushort)0 } => true,
        _ => false,
    };

    private static IType? ResolveBranchType(Expression branch, ICompilation? comp, string ns)
    {
        branch = UnwrapParens(branch);
        if (FindDeclaredMemberOrLocalType(branch, comp, ns) is { } declared) return declared;
        if (branch.Annotation<ResolveResult>()?.Type is { } resolved && resolved.Kind is not (TypeKind.Unknown or TypeKind.TypeParameter))
            return resolved;
        if (branch.Annotation<LocalResolveResult>()?.Type is { } local && local.Kind is not (TypeKind.Unknown or TypeKind.TypeParameter))
            return local;
        return (branch as MemberReferenceExpression)?.GetSymbol() switch
        {
            IField bf => bf.ReturnType,
            IProperty bp => bp.ReturnType,
            _ => null,
        }
        ?? (branch is CastExpression bce ? ResolveCastTargetType(bce.Type, comp, ns) : null);
    }

    private static IType? ResolveCastTargetType(AstType astType, ICompilation? comp, string ns)
    {
        if (astType.Annotation<TypeResolveResult>()?.Type is { Kind: not TypeKind.Unknown } annotated) return annotated;
        if (astType is PrimitiveType pt && comp is not null)
        {
            return pt.Keyword switch
            {
                "bool" => comp.FindType(KnownTypeCode.Boolean),
                "char" => comp.FindType(KnownTypeCode.Char),
                "sbyte" => comp.FindType(KnownTypeCode.SByte),
                "byte" => comp.FindType(KnownTypeCode.Byte),
                "short" => comp.FindType(KnownTypeCode.Int16),
                "ushort" => comp.FindType(KnownTypeCode.UInt16),
                "int" => comp.FindType(KnownTypeCode.Int32),
                "uint" => comp.FindType(KnownTypeCode.UInt32),
                "long" => comp.FindType(KnownTypeCode.Int64),
                "ulong" => comp.FindType(KnownTypeCode.UInt64),
                "float" => comp.FindType(KnownTypeCode.Single),
                "double" => comp.FindType(KnownTypeCode.Double),
                "decimal" => comp.FindType(KnownTypeCode.Decimal),
                "string" => comp.FindType(KnownTypeCode.String),
                _ => null,
            };
        }
        return CompileFixups.TypeFromPrinted(astType, comp, ns);
    }

    private static IType? ResolvePrimitiveLiteralType(object? value, ICompilation? comp) => comp is null ? null : value switch
    {
        bool => comp.FindType(KnownTypeCode.Boolean),
        char => comp.FindType(KnownTypeCode.Char),
        sbyte => comp.FindType(KnownTypeCode.SByte),
        byte => comp.FindType(KnownTypeCode.Byte),
        short => comp.FindType(KnownTypeCode.Int16),
        ushort => comp.FindType(KnownTypeCode.UInt16),
        int => comp.FindType(KnownTypeCode.Int32),
        uint => comp.FindType(KnownTypeCode.UInt32),
        long => comp.FindType(KnownTypeCode.Int64),
        ulong => comp.FindType(KnownTypeCode.UInt64),
        float => comp.FindType(KnownTypeCode.Single),
        double => comp.FindType(KnownTypeCode.Double),
        decimal => comp.FindType(KnownTypeCode.Decimal),
        string => comp.FindType(KnownTypeCode.String),
        _ => null,
    };

    private static IType? ResolveInvocationReturnType(Expression expr, ICompilation? comp, string ns)
    {
        if (expr is not InvocationExpression inv) return null;
        var method = (inv.Target.GetSymbol() as IMethod)
            ?? (inv.Annotation<InvocationResolveResult>()?.Member as IMethod);
        if (inv.Target is MemberReferenceExpression { TypeArguments.Count: > 0 } mr
            && (method?.MemberDefinition as IMethod)?.ReturnType is ITypeParameter rtp
            && rtp.Owner is IMethod
            && rtp.Index < mr.TypeArguments.Count)
        {
            var argTypeAst = mr.TypeArguments.ElementAt(rtp.Index);
            var mapped = argTypeAst.Annotation<TypeResolveResult>()?.Type is { Kind: not TypeKind.Unknown } at
                ? at
                : CompileFixups.TypeFromPrinted(argTypeAst, comp, ns);
            if (mapped is { Kind: not TypeKind.Unknown })
                return mapped;
        }
        var ret = method?.ReturnType;
        if ((ret is null || ret.Kind is TypeKind.TypeParameter or TypeKind.Unknown || ret.IsKnownType(KnownTypeCode.Object))
            && inv.Target is MemberReferenceExpression
            {
                MemberName: "AddComponent" or "GetComponent" or "GetComponentInChildren" or "GetComponentInParent",
                TypeArguments.Count: 1
            } gm)
        {
            var argTypeAst = gm.TypeArguments.First();
            ret = argTypeAst.Annotation<TypeResolveResult>()?.Type is { Kind: not TypeKind.Unknown } at
                ? at
                : CompileFixups.TypeFromPrinted(argTypeAst, comp, ns);
        }
        return ret;
    }

    private static string? TryMatchNullCastToTypeParam(Expression? expr) => UnwrapParens(expr) switch
    {
        CastExpression
        {
            Type: SimpleType { TypeArguments.Count: 0 } tpAst,
            Expression: CastExpression { Type: PrimitiveType { Keyword: "object" }, Expression: NullReferenceExpression },
        } when !string.IsNullOrEmpty(tpAst.Identifier) => tpAst.Identifier,
        CastExpression
        {
            Type: SimpleType { TypeArguments.Count: 0 } tpAst,
            Expression: NullReferenceExpression,
        } when !string.IsNullOrEmpty(tpAst.Identifier) => tpAst.Identifier,
        _ => null,
    };

    private static bool IsUnconstrainedTypeParameter(AstNode node, string name)
    {
        for (var n = node.Parent; n is not null; n = n.Parent)
        {
            if (n is MethodDeclaration md && md.TypeParameters.Any(p => p.Name == name))
                return !HasReferenceConstraint(md.Constraints, name, (md.GetSymbol() as IMethod)?.TypeParameters);
            if (n is TypeDeclaration td && td.TypeParameters.Any(p => p.Name == name))
                return !HasReferenceConstraint(td.Constraints, name, (td.GetSymbol() as ITypeDefinition)?.TypeParameters);
        }
        return false;
    }

    private static bool HasReferenceConstraint(AstNodeCollection<Constraint> constraints, string name, IReadOnlyList<ITypeParameter>? symbols)
    {
        if (symbols?.FirstOrDefault(tp => tp.Name == name) is { } sym)
        {
            if (sym.HasReferenceTypeConstraint) return true;
            if (sym.DirectBaseTypes.Any(b => b.Kind == TypeKind.Class && !b.IsKnownType(KnownTypeCode.Object))) return true;
        }
        foreach (var c in constraints)
        {
            if (c.TypeParameter?.Identifier != name) continue;
            foreach (var bt in c.BaseTypes)
            {
                if (bt is PrimitiveType { Keyword: "class" }) return true;
                if (bt is SimpleType { Identifier: "class" }) return true;
                if (bt.Annotation<TypeResolveResult>()?.Type is { Kind: TypeKind.Class } cls
                    && !cls.IsKnownType(KnownTypeCode.Object))
                    return true;
            }
        }
        return false;
    }
}
