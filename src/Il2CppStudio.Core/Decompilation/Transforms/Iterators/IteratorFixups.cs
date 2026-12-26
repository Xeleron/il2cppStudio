using System.Diagnostics.CodeAnalysis;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;

using Il2CppStudio.Core.Decompilation.Transforms;
namespace Il2CppStudio.Core.Decompilation.Transforms.Iterators;

/// <summary>
/// Keeps iterator bodies legal: an iterator cannot take an address, cannot drop an unrecovered initializer, and a
/// store through the register that still held this after a call has no meaning once the machine is a struct.
/// </summary>
internal static class IteratorFixups
{
    [return: NotNullIfNotNull(nameof(e))]
    private static Expression? UnwrapParens(Expression? e) =>
        e is ParenthesizedExpression p ? UnwrapParens(p.Expression) : e;

    /// <summary>
    /// <c>RuntimeHelpers.InitializeArray(array, fieldof(data))</c> needs the RVA blob of the data field, which the stub
    /// assembly does not carry, so the handle cannot be named at all and the call renders as an unsupported opcode
    /// (CS0119). The array being filled is itself unrecovered in these bodies, so the statement describes no reachable
    /// effect: it is dropped, and an array expression that does have side effects is kept on its own.
    /// </summary>
    public static void DropUnrecoveredArrayInitializers(SyntaxTree tree)
    {
        foreach (var statement in AstWalk.Collect<ExpressionStatement>(tree))
        {
            if (statement.Parent is null) continue;
            if (statement.Expression is not InvocationExpression { Target: MemberReferenceExpression { MemberName: "InitializeArray" } target, Arguments.Count: 2 } call) continue;
            if (target.Target is not TypeReferenceExpression { Type: SimpleType { Identifier: "RuntimeHelpers" } or MemberType { MemberName: "RuntimeHelpers" } }) continue;
            var handle = call.Arguments.ElementAt(1);
            if (!IsUnrecoveredFieldHandle(handle)) continue;
            var array = UnwrapParens(call.Arguments.First());
            if (array is InvocationExpression or ObjectCreateExpression) statement.Expression = array.Detach();
            else statement.Remove();
        }
    }

    /// <summary>The handle argument of a call whose <c>ldtoken field</c> operand ILSpy could not read back.</summary>
    private static bool IsUnrecoveredFieldHandle(Expression handle)
    {
        var e = UnwrapParens(handle);
        return e switch
        {
            ErrorExpression => true,
            InvocationExpression { Target: IdentifierExpression { Identifier: "__ldtoken" } } => true,
            TypeReferenceExpression { Type: SimpleType { Identifier: "RuntimeFieldHandle" } } => true,
            CastExpression { Type: SimpleType { Identifier: "RuntimeFieldHandle" } } c => IsUnrecoveredFieldHandle(c.Expression),
            _ => false,
        };
    }

    /// <summary>
    /// `(ulong)(&local)` inside an iterator. An iterator's frame is a heap object, so C# forbids `&` there (CS9239,
    /// and CS0214 for the pointer it implies) — the coroutine reconstruction turned the state machine's field address
    /// into an address of the lifted local. The value read is the stack address of a struct that was passed in two
    /// registers, which no managed expression can reproduce; the placeholder read keeps the recovered shape and the
    /// constants around it intact.
    /// </summary>
    public static void UnaddressIteratorAddressOf(SyntaxTree tree)
    {
        foreach (var address in AstWalk.Collect<UnaryOperatorExpression>(tree, static u => u.Operator == UnaryOperatorType.AddressOf))
        {
            // `(ulong)(&x)` keeps the address in parentheses on the way to the cast that widens it.
            AstNode inner = address;
            while (inner.Parent is ParenthesizedExpression) inner = inner.Parent;
            if (inner.Parent is not CastExpression { Type: PrimitiveType { Keyword: "ulong" or "long" } } cast) continue;
            if (!InIteratorBody(cast)) continue;
            var placeholder = new InvocationExpression(
                NativeIntrinsicsAst.ReinterpretReference(new PrimitiveType("ulong")),
                address.Expression.Detach());
            cast.ReplaceWith(placeholder);
        }
    }

    private static bool InIteratorBody(AstNode node)
    {
        for (var n = node.Parent; n is not null; n = n.Parent)
        {
            if (n is MethodDeclaration or Accessor or LambdaExpression or AnonymousMethodExpression)
            {
                var body = n switch
                {
                    MethodDeclaration m => (AstNode?)m.Body,
                    Accessor a => a.Body,
                    LambdaExpression l => l.Body,
                    AnonymousMethodExpression am => am.Body,
                    _ => null,
                };
                return body is not null && AstWalk.HasAny(body, x => x is YieldReturnStatement or YieldBreakStatement);
            }
        }
        return false;
    }

    public static void StripThisStoreStatements(SyntaxTree tree)
    {
        foreach (var statement in AstWalk.Collect<ExpressionStatement>(tree))
            if (statement.Expression is AssignmentExpression { Left: ThisReferenceExpression })
                statement.Remove();
    }

}
