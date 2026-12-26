using System.Diagnostics.CodeAnalysis;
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
    private static Expression UnwrapLdftn(Expression e) => e switch
    {
        InvocationExpression { Target: IdentifierExpression { Identifier: "__ldftn" }, Arguments.Count: 1 } i => i.Arguments.Single(),
        CastExpression c => UnwrapLdftn(c.Expression),
        ParenthesizedExpression p => UnwrapLdftn(p.Expression),
        _ => e,
    };

    private static Expression Unwrap(Expression e) => e switch
    {
        ParenthesizedExpression p => Unwrap(p.Expression),
        CastExpression c => Unwrap(c.Expression),
        _ => e,
    };

    [return: NotNullIfNotNull(nameof(e))]
    internal static Expression? UnwrapParens(Expression? e) => e is ParenthesizedExpression p ? UnwrapParens(p.Expression) : e;

    private static bool IsAddressOfCastChain(Expression e) => UnwrapParens(e) switch
    {
        UnaryOperatorExpression { Operator: UnaryOperatorType.AddressOf } => true,
        CastExpression c => IsAddressOfCastChain(c.Expression),
        _ => false,
    };

    private static void RewriteUnresolvedDelegateCreations(IEnumerable<ObjectCreateExpression> delegOces)
    {
        foreach (var oce in delegOces)
        {
            if (oce.Parent is null || oce.Arguments.Count != 2) continue;
            var last = oce.Arguments.Last();
            if (TryGetAsmDelegateTarget(last, out var asmTarget))
            {
                oce.ReplaceWith(NativeIntrinsicsAst.Reinterpret(oce.Type.Clone(), asmTarget.Detach()));
                continue;
            }
            if (IsUnresolvedDelegatePtr(oce.Arguments.First(), last))
                oce.ReplaceWith(new InvocationExpression(
                    NativeIntrinsicsAst.ReinterpretReference(oce.Type.Clone()),
                    new PrimitiveExpression("unresolved delegate target")));
        }
    }

    private static bool TryGetAsmDelegateTarget(Expression last, out Expression target)
    {
        var core = UnwrapParens(last);
        if (core is CastExpression cast && IsNintAstType(cast.Type) && IsAsmInvocation(Unwrap(cast.Expression)))
        {
            target = cast;
            return true;
        }
        if (core is InvocationExpression { Target: MemberReferenceExpression { MemberName: "Reinterpret" } mr, Arguments.Count: 1 } reint
            && IsNintAstType(mr.TypeArguments.FirstOrDefault())
            && IsAsmInvocation(Unwrap(reint.Arguments.Single())))
        {
            target = reint;
            return true;
        }
        if (IsAsmInvocation(core))
        {
            target = core;
            return true;
        }
        target = core;
        return false;
    }

    private static bool IsAsmInvocation(Expression e) => e is InvocationExpression inv && inv.Target switch
    {
        IdentifierExpression { Identifier: "Asm" } => true,
        MemberReferenceExpression { MemberName: "Asm" } => true,
        _ => false,
    };

    private static bool IsUnresolvedDelegatePtr(Expression first, Expression last) => last switch
    {
        DefaultValueExpression d => IsNintAstType(d.Type),
        CastExpression c when UnwrapParens(c.Expression) is InvocationExpression { Target: IdentifierExpression { Identifier: "__ldftn" } } => true,
        CastExpression c when IsAddressOfCastChain(c) => true,
        CastExpression { Expression: PrimitiveExpression { Value: 0 } } c =>
            IsNintAstType(c.Type) || first is NullReferenceExpression,
        InvocationExpression { Target: MemberReferenceExpression { MemberName: "Reinterpret" } mr } =>
            IsNintAstType(mr.TypeArguments.FirstOrDefault()),
        InvocationExpression { Target: IdentifierExpression { Identifier: "__ldftn" } } => true,
        _ => false,
    };

    internal static bool IsNintAstType(AstType? type) => type switch
    {
        PrimitiveType { Keyword: "nint" } => true,
        SimpleType { TypeArguments.Count: 0, Identifier: "nint" or "IntPtr" } => true,
        MemberType { TypeArguments.Count: 0, MemberName: "IntPtr", Target: SimpleType { TypeArguments.Count: 0, Identifier: "System" or "global::System" } or MemberType { MemberName: "System", Target: SimpleType { Identifier: "global" } } } => true,
        _ => false,
    };

    private static bool IsSingleAstType(AstType? type) => type switch
    {
        PrimitiveType { Keyword: "float" } => true,
        SimpleType { TypeArguments.Count: 0, Identifier: "Single" or "float" } => true,
        MemberType { TypeArguments.Count: 0, MemberName: "Single", Target: SimpleType { TypeArguments.Count: 0, Identifier: "System" or "global::System" } or MemberType { MemberName: "System", Target: SimpleType { Identifier: "global" } } } => true,
        _ => false,
    };

    private static bool IsDoubleAstType(AstType? type) => type switch
    {
        PrimitiveType { Keyword: "double" } => true,
        SimpleType { TypeArguments.Count: 0, Identifier: "Double" or "double" } => true,
        MemberType { TypeArguments.Count: 0, MemberName: "Double", Target: SimpleType { TypeArguments.Count: 0, Identifier: "System" or "global::System" } or MemberType { MemberName: "System", Target: SimpleType { Identifier: "global" } } } => true,
        _ => false,
    };

    internal static bool IsUnsafeTarget(Expression expr) => expr switch
    {
        TypeReferenceExpression { Type: SimpleType { TypeArguments.Count: 0, Identifier: var id } } => id.EndsWith("Unsafe", StringComparison.Ordinal),
        TypeReferenceExpression { Type: MemberType { TypeArguments.Count: 0, MemberName: var mn } } => mn.EndsWith("Unsafe", StringComparison.Ordinal),
        IdentifierExpression { TypeArguments.Count: 0, Identifier: var id } => id.EndsWith("Unsafe", StringComparison.Ordinal),
        MemberReferenceExpression { TypeArguments.Count: 0, MemberName: var mn } => mn.EndsWith("Unsafe", StringComparison.Ordinal),
        _ => expr.ToString().EndsWith("Unsafe", StringComparison.Ordinal),
    };

    private static bool IsReinterpretCall(Expression e) => e is InvocationExpression { Target: MemberReferenceExpression { MemberName: "Reinterpret" } };

    private static bool IsPrimitive(Expression e) =>
        e.Annotation<ResolveResult>()?.Type is { } t && t.GetDefinition()?.KnownTypeCode is >= KnownTypeCode.Boolean and <= KnownTypeCode.Double;

    private static bool IsAccessor(InvocationExpression call) =>
        call.Annotation<InvocationResolveResult>()?.Member is IMethod { IsAccessor: true } or null;

    /// <summary>
    /// The receiver to spell after an accessor call is sugared into a member access. An accessor of an explicit
    /// interface implementation is only reachable through its interface, so the receiver keeps that cast — dropping it
    /// produces <c>obj.Prop</c> on a type that does not declare the property (CS1061).
    /// </summary>
    private static Expression AccessorTarget(InvocationExpression call, MemberReferenceExpression target)
    {
        var receiver = target.Target.Detach();
        if (call.Annotation<InvocationResolveResult>()?.Member is not IMethod { IsAccessor: true } accessor) return receiver;
        var owner = accessor.AccessorOwner as IMember ?? accessor;
        if (!owner.IsExplicitInterfaceImplementation && !accessor.IsExplicitInterfaceImplementation) return receiver;
        if (owner.DeclaringTypeDefinition is not { } declaring) return receiver;
        var simpleName = target.MemberName[(target.MemberName.IndexOf('_') + 1)..];
        foreach (var baseType in declaring.DirectBaseTypes)
        {
            if (baseType.Kind != TypeKind.Interface) continue;
            if (!baseType.GetMembers(m => m.Name == simpleName).Any()) continue;
            return new CastExpression(new TypeSystemAstBuilder().ConvertType(baseType), receiver);
        }
        return receiver;
    }

    private static bool SameGenericDefinition(AstType a, AstType b) =>
        a is SimpleType sa && b is SimpleType sb && sa.Identifier == sb.Identifier && sa.TypeArguments.Count == sb.TypeArguments.Count && sa.TypeArguments.Count > 0
        || a is MemberType ma && b is MemberType mb && ma.MemberName == mb.MemberName && ma.TypeArguments.Count == mb.TypeArguments.Count && ma.TypeArguments.Count > 0;

}
