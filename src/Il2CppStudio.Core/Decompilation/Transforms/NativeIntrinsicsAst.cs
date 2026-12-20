using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>
/// Single construction point for references to the stub type <c>Il2CppStudio.Native.NativeIntrinsics</c>.
/// Transforms emit <c>Reinterpret&lt;T&gt;</c>, <c>AsRef&lt;T&gt;</c>, <c>AsPointer&lt;T&gt;</c>,
/// <c>CallNative</c> and <c>Asm</c> through these helpers so the emitted qualification and member
/// spelling are defined once.
/// </summary>
internal static class NativeIntrinsicsAst
{
    public static bool IsTarget(Expression target)
    {
        if (target.Annotation<TypeResolveResult>() is { } resolved)
            return resolved.Type.FullName == "Il2CppStudio.Native.NativeIntrinsics";
        return target switch
        {
            IdentifierExpression { Identifier: "NativeIntrinsics" } => true,
            TypeReferenceExpression { Type: SimpleType { Identifier: "NativeIntrinsics" } } => true,
            TypeReferenceExpression { Type: MemberType
                { MemberName: "NativeIntrinsics", Target: MemberType { MemberName: "Native", Target: SimpleType { Identifier: "Il2CppStudio" } } } } => true,
            MemberReferenceExpression { MemberName: "NativeIntrinsics", Target: MemberReferenceExpression
                { MemberName: "Native", Target: IdentifierExpression { Identifier: "Il2CppStudio" } } } => true,
            _ => false,
        };
    }

    public static TypeReferenceExpression TypeReference() =>
        new(new MemberType(new MemberType(new SimpleType("Il2CppStudio"), "Native"), "NativeIntrinsics"));

    public static MemberReferenceExpression Member(string name, AstType? typeArgument = null)
    {
        var member = new MemberReferenceExpression(TypeReference(), name);
        if (typeArgument is not null) member.TypeArguments.Add(typeArgument);
        return member;
    }

    public static MemberReferenceExpression ReinterpretReference(AstType targetType) =>
        Member("Reinterpret", targetType);

    /// <summary>Rebuilds a <c>Reinterpret&lt;T&gt;</c> reference on an existing target expression
    /// (detached), preserving whatever qualification the incoming node carried instead of
    /// canonicalizing it. For rewrites that retarget an already-emitted intrinsic call.</summary>
    public static MemberReferenceExpression ReinterpretReferenceOn(Expression target, AstType targetType)
    {
        var member = new MemberReferenceExpression(target, "Reinterpret");
        member.TypeArguments.Add(targetType);
        return member;
    }

    public static InvocationExpression Reinterpret(AstType targetType, Expression argument) =>
        new(ReinterpretReference(targetType), argument);

    public static MemberReferenceExpression AsRefReference(AstType targetType) =>
        Member("AsRef", targetType);

    public static InvocationExpression AsRef(AstType targetType, Expression argument) =>
        new(AsRefReference(targetType), argument);

    public static MemberReferenceExpression AsPointerReference(AstType targetType) =>
        Member("AsPointer", targetType);

    public static InvocationExpression AsPointer(AstType targetType, Expression argument) =>
        new(AsPointerReference(targetType), argument);
}
