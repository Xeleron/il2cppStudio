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
    private static Expression UnwrapParens(Expression e) =>
        e is ParenthesizedExpression p ? UnwrapParens(p.Expression) : e;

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
            if (left.Annotation<ResolveResult>()?.Type is not { } leftType || leftType.Kind != TypeKind.Array) continue;
            var right = UnwrapParens(assign.Right);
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
            var specializedFieldType = leftMember is not null
                ? receiverType?.GetFields(f => f.Name == leftMember.MemberName).FirstOrDefault()?.ReturnType
                : null;
            if (specializedFieldType is { Kind: TypeKind.Array })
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

    public static void RetargetInvalidValueCasts(SyntaxTree tree, ICompilation? compilation = null)
    {
        var enclosingNs = AstWalk.Collect<NamespaceDeclaration>(tree).FirstOrDefault()?.Name ?? "";
        foreach (var cast in AstWalk.Collect<CastExpression>(tree))
        {
            if (cast.Parent is null) continue;
            if (cast.Annotations.OfType<CallInstruction>().Any(call => call.Method is { IsOperator: true, Name: "op_Implicit" or "op_Explicit" }))
                continue;
            if (cast.Type is ComposedType) continue;
            if (cast.Expression is null) continue;
            var operand = UnwrapParens(cast.Expression);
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
                ?? (operand is DefaultValueExpression dve
                    ? dve.Type.Annotation<TypeResolveResult>()?.Type ?? CompileFixups.TypeFromPrinted(dve.Type, compilation, enclosingNs)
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
                && TryGetTupleFirstElement(source, out var firstTupleElem)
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
                && source is { IsReferenceType: true, Kind: TypeKind.Class or TypeKind.Array or TypeKind.Delegate }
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
            var repl = new InvocationExpression(
                NativeIntrinsicsAst.ReinterpretReference(cast.Type.Clone()), cast.Expression.Detach());
            cast.ReplaceWith(repl);
        }

        static bool IsStringAddition(Expression e) => UnwrapParens(e) is BinaryOperatorExpression { Operator: BinaryOperatorType.Add } b
            && (IsKnownStringExpr(b.Left) || IsKnownStringExpr(b.Right));

        static bool IsKnownStringExpr(Expression e) => UnwrapParens(e) switch
        {
            PrimitiveExpression { Value: string } => true,
            var other => (other.Annotation<ResolveResult>()?.Type ?? other.Annotation<LocalResolveResult>()?.Type)?.IsKnownType(KnownTypeCode.String) == true,
        };

        static bool HasUserConversion(IType? source, IType? target)
        {
            if (source is null || target is null) return false;
            static bool DeclaresConversion(IType owner, IType other) => owner.GetMembers(m => m.Name is "op_Implicit" or "op_Explicit")
                .OfType<IMethod>().Any(op => op.IsOperator && op.Parameters.Count == 1
                    && (op.Parameters[0].Type.Equals(owner) || op.Parameters[0].Type.Equals(other))
                    && (op.ReturnType.Equals(owner) || op.ReturnType.Equals(other)));
            return DeclaresConversion(source, target) || DeclaresConversion(target, source);
        }

        static bool IsByRefLike(IType? t)
        {
            if (t is null) return false;
            try { if (t.GetDefinition()?.IsByRefLike == true) return true; }
            catch (InvalidOperationException) { /* fall through to the structural check */ }
            return t.Kind == TypeKind.Struct && t.GetDefinition()?.Fields.Any(f =>
                f.ReturnType.Kind == TypeKind.ByReference
                || f.ReturnType.Name is "ByReference" or "Span" or "ReadOnlySpan") == true;
        }

        static bool IsNonPrimitiveStruct(IType? t) =>
            t is { Kind: TypeKind.Struct }
            && t.TypeArguments.Count == 0
            && !(t.Namespace == "System" && t.Name == "Nullable`1")
            && t.FullName is not ("System.IntPtr" or "System.UIntPtr")
            && t.GetDefinition()?.KnownTypeCode is not (>= KnownTypeCode.Boolean and <= KnownTypeCode.Decimal);

        static bool IsNumericOrBoolPrimitive(IType? t) =>
            t is not null && t.GetDefinition()?.KnownTypeCode is >= KnownTypeCode.Boolean and <= KnownTypeCode.Double;

        static bool IsZeroLiteral(Expression e) => e switch
        {
            DefaultValueExpression => true,
            PrimitiveExpression { Value: 0 or 0L or 0u or 0UL or 0f or 0d or false or (byte)0 or (sbyte)0 or (short)0 or (ushort)0 } => true,
            _ => false,
        };

        static IType? ResolveBranchType(Expression branch, ICompilation? comp, string ns)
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

        static IType? ResolveCastTargetType(AstType astType, ICompilation? comp, string ns)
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

        static IType? ResolvePrimitiveLiteralType(object? value, ICompilation? comp) => comp is null ? null : value switch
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

        static IType? ResolveInvocationReturnType(Expression expr, ICompilation? comp, string ns)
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

        static IType? FindDeclaredMemberOrLocalType(Expression expr, ICompilation? comp, string ns)
        {
            if (expr is not IdentifierExpression id) return null;
            AstType? astType = null;
            if (expr.GetParent<MethodDeclaration>() is { } md)
            {
                astType = md.Parameters.FirstOrDefault(p => p.Name == id.Identifier)?.Type
                    ?? md.Body.Descendants.OfType<VariableDeclarationStatement>()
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

        static bool TryGetTupleFirstElement(IType? type, out IType first)
        {
            if (type is TupleType { ElementTypes.Length: >= 1 } tt)
            {
                first = tt.ElementTypes[0];
                return true;
            }
            if (type is ParameterizedType { Namespace: "System", Name: "ValueTuple", TypeArguments.Count: >= 1 } vt)
            {
                first = vt.TypeArguments[0];
                return true;
            }
            first = SpecialType.UnknownType;
            return false;
        }

        static bool IsScalarOrEnum(IType t) =>
            t.Kind == TypeKind.Enum
            || t.Kind == TypeKind.Struct && (t.FullName is "System.IntPtr" or "System.UIntPtr"
                || t.GetDefinition()?.KnownTypeCode is >= KnownTypeCode.Boolean and <= KnownTypeCode.Double);
    }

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
            if (parent is not PointerReferenceExpression) continue;
            if (cast.Expression is null) continue;
            var operand = UnwrapParens(cast.Expression);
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
            if (!matches) continue;
            var repl = new InvocationExpression(
                NativeIntrinsicsAst.ReinterpretReference(pointer.BaseType.Clone()),
                operand.Detach());
            cast.ReplaceWith(repl);
            if (parent is PointerReferenceExpression ptrRef)
            {
                repl.Detach();
                var memberRef = new MemberReferenceExpression(repl, ptrRef.MemberName);
                foreach (var ta in ptrRef.TypeArguments)
                    memberRef.TypeArguments.Add((AstType)ta.Clone());
                ptrRef.ReplaceWith(memberRef);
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

    private static bool IsErasedObjectType(AstType type) => type switch
    {
        PrimitiveType { Keyword: "object" } => true,
        SimpleType { Identifier: "Object", TypeArguments.Count: 0 } => true,
        MemberType { MemberName: "Object", TypeArguments.Count: 0, Target: SimpleType { Identifier: "System" } or MemberType { MemberName: "System" } } => true,
        _ => false,
    };

    private static bool IsParameterMutated(AstNode body, string name) =>
        AstWalk.HasAny(body, n => n switch
        {
            AssignmentExpression { Left: IdentifierExpression id } when id.Identifier == name => true,
            UnaryOperatorExpression { Operator: UnaryOperatorType.Increment or UnaryOperatorType.Decrement or UnaryOperatorType.PostIncrement or UnaryOperatorType.PostDecrement, Expression: IdentifierExpression id } when id.Identifier == name => true,
            DirectionExpression { Expression: IdentifierExpression id } when id.Identifier == name => true,
            _ => false,
        });

    private static bool AllObjectArguments(IType type) =>
        type.TypeArguments.Count > 0 && type.TypeArguments.All(a => a.IsKnownType(KnownTypeCode.Object));
}
