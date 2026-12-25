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

    /// <summary>Pointer arithmetic spelled on the pointer's static type — <c>0 - inStr</c> over a char array
    /// (CS0019). Native code computes on the address bits, so reinterpret both sides as long.</summary>
    private static void RepairPointerSubtraction(SyntaxTree tree)
    {
        foreach (var b in AstWalk.Collect<BinaryOperatorExpression>(tree))
        {
            if (b.Operator is not (BinaryOperatorType.Subtract or BinaryOperatorType.Add)) continue;
            var leftType = UnwrapParens(b.Left).Annotation<ResolveResult>()?.Type;
            var rightType = UnwrapParens(b.Right).Annotation<ResolveResult>()?.Type;
            if (!((IsPointerLike(leftType) && IsIntegralType(leftType) == false && IsIntegralType(rightType))
                || (IsIntegralType(leftType) && IsPointerLike(rightType))))
                continue;
            Expression ReinterpretLong(Expression e) =>
                NativeIntrinsicsAst.Reinterpret(new PrimitiveType("long"), UnwrapParens(e).Clone());
            b.Left.ReplaceWith(ReinterpretLong(b.Left));
            b.Right.ReplaceWith(ReinterpretLong(b.Right));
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
            if (type is null) continue;
            if (type.FullName == "System.Exception"
                || type.GetAllBaseTypes().Any(bt => bt.FullName == "System.Exception"))
                continue;
            var exceptionType = new MemberType(new SimpleType("System"), "Exception");
            ts.Expression = NativeIntrinsicsAst.Reinterpret(exceptionType, ts.Expression.Detach());
        }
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
            if (UnwrapParens(bin.Left) is CastExpression { Type: PrimitiveType { Keyword: "object" } } leftCast)
                bin.Left.ReplaceWith(leftCast.Expression.Detach());
            if (UnwrapParens(bin.Right) is CastExpression { Type: PrimitiveType { Keyword: "object" } } rightCast)
                bin.Right.ReplaceWith(rightCast.Expression.Detach());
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
                rw.TypeArguments.First() is PrimitiveType { Keyword: "bool" or "char" or "sbyte" or "byte" or "short" or "ushort"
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
