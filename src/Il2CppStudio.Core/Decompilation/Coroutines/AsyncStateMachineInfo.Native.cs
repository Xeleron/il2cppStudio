using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Diagnostics;

namespace Il2CppStudio.Core.Decompilation.Coroutines;

internal sealed partial class AsyncStateMachineInfo
{
    // The hidden MethodInfo occupies the slot immediately following the
    // declared arguments. A string elsewhere in the call proves nothing.
    internal static string? MethodToken(Expression marker, AstType builder)
    {
        if (!Intrinsic(marker, "Asm", out var asm) || asm.Arguments.Count != 1
            || asm.Arguments.Single() is not PrimitiveExpression { Value: string token }) return null;
        if (token.EndsWith("_RuntimeMethod", StringComparison.Ordinal)) token = token[..^14];
        else if (token.EndsWith("_MethodInfo", StringComparison.Ordinal)) token = token[..^11];
        var split = token.LastIndexOf("::", StringComparison.Ordinal);
        if (split <= 0) return null;
        static string Normalize(string text) => text.Replace("global::", "", StringComparison.Ordinal)
            .Replace(", ", ",", StringComparison.Ordinal).Replace('+', '.');
        var resolved = builder.Annotation<TypeResolveResult>()?.Type;
        if (resolved is { Kind: TypeKind.Unknown } || resolved is null && builder is not MemberType) return null;
        var owner = resolved is null ? builder : new TypeSystemAstBuilder { AlwaysUseGlobal = true }.ConvertType(resolved);
        return Normalize(token[..split]) == Normalize(owner.ToString()) ? token[(split + 2)..] : null;
    }

    internal static bool NativeOperand(Expression slot, out Expression operand)
    {
        operand = slot;
        if (!Intrinsic(slot, "Reinterpret", out var cast) || cast.Arguments.Count != 1) return false;
        operand = cast.Arguments.Single();
        return true;
    }

    internal static bool NativeSlots(InvocationExpression call, out Expression[] slots)
    {
        slots = call.Arguments.ToArray();
        return Intrinsic(call, "CallNative", out _) && slots.Length == 5
            && slots[0] is PrimitiveExpression { Value: string target }
            && target.StartsWith("sub_", StringComparison.Ordinal) && target.Length > 4
            && target.AsSpan(4).IndexOfAnyExcept("0123456789abcdefABCDEF") < 0;
    }

    // Record observations before SetStateMachine and factory checks. They
    // are not evidence that a handler existed, or that a call can be removed.
    private static void CountCompletionCalls(BlockStatement body, string builder, AstType type)
    {
        var found = new HashSet<string>();
        foreach (var call in body.Descendants.OfType<InvocationExpression>())
        {
            if (call.Target is not MemberReferenceExpression member) continue;
            var name = member.MemberName;
            var receiver = member.Target;
            var native = name == "CallNative";
            if (native)
            {
                if (!NativeSlots(call, out var slots) || !NativeOperand(slots[1], out receiver)) continue;
                var marker = MethodToken(slots[2], type) ?? MethodToken(slots[3], type);
                if (marker is null)
                {
                    if (receiver.DescendantsAndSelf.OfType<Expression>().Any(e => AsyncTransform.Field(e, builder)))
                        found.Add(Zero(slots[2]) && Zero(slots[3]) ? "native-zero" : "native-unresolved");
                    continue;
                }
                name = marker;
            }
            if (name is not ("SetResult" or "TrySetResult" or "SetException" or "TrySetException")) continue;
            var form = AsyncTransform.Field(receiver, builder) ? "field"
                : receiver is InvocationExpression { Target: MemberReferenceExpression { MemberName: "As" } } ? "as"
                : receiver.Descendants.OfType<Expression>().Any(e => AsyncTransform.Field(e, builder)) ? "interior" : "other";
            var binding = native ? "native" : (call.GetSymbol() ?? member.GetSymbol()) is IMethod ? "symbol" : "unbound";
            found.Add($"{name}:{binding}:{form}");
        }
        if (found.Count == 0) found.Add("none");
        foreach (var shape in found) ShapeCounters.Hit("async:no-catch:custom:call:" + shape);
    }
}
