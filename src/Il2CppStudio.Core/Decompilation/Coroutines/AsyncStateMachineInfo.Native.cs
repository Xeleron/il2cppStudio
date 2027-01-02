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

    // One observation per unprotected body, even if the factory later
    // fails. No branch of this classifier authorizes a rewrite. A visible
    // success path cannot exclude an exception or cancellation in a lost
    // funclet, even if the builder has no visible cancellation method.
    internal static string MissingHandler(BlockStatement body, string builder, AstType type, string state,
        Func<Statement, Statement, string?>? checkSuccess = null, string? observation = null)
    {
        var results = new List<(InvocationExpression Call, Expression Receiver)>();
        var nativeUnknown = false;
        var exception = false;
        var cancellation = false;
        var unknownReceiver = false;
        var awaits = false;
        var otherCall = false;
        foreach (var call in body.Descendants.OfType<InvocationExpression>())
        {
            if (call.Target is not MemberReferenceExpression member) { otherCall = true; continue; }
            var receiver = member.Target;
            var name = member.MemberName;
            if (name == "CallNative")
            {
                if (!NativeSlots(call, out var slots) || !NativeOperand(slots[1], out receiver)
                    || (MethodToken(slots[2], type) ?? MethodToken(slots[3], type)) is not { } token)
                {
                    nativeUnknown = true;
                    continue;
                }
                name = token;
            }
            switch (name)
            {
                case "SetResult" or "TrySetResult": results.Add((call, receiver)); break;
                case "SetException" or "TrySetException":
                case "SetCanceled" or "TrySetCanceled" or "SetCancelled" or "TrySetCancelled":
                    if (!AsyncTransform.Field(receiver, builder) || receiver.Annotation<ILVariableResolveResult>() is not null)
                        unknownReceiver = true;
                    else if (name.EndsWith("Exception", StringComparison.Ordinal)) exception = true;
                    else cancellation = true;
                    break;
                case "GetResult" or "GetAwaiter" or "AwaitOnCompleted" or "AwaitUnsafeOnCompleted": awaits = true; break;
                default: otherCall = true; break;
            }
        }
        if (observation is not null)
        {
            // Orthogonal co-blocker flags: the primary leaf below is
            // precedence-masked, so sole-blocker sizing needs every other
            // present blocker counted beside it. Observation only.
            if (body.Descendants.Any(n => n is ThrowStatement or ThrowExpression))
                ShapeCounters.Hit(observation + "co:throw");
            if (nativeUnknown) ShapeCounters.Hit(observation + "co:native");
            if (awaits) ShapeCounters.Hit(observation + "co:await");
            if (otherCall) ShapeCounters.Hit(observation + "co:call");
            if (unknownReceiver) ShapeCounters.Hit(observation + "co:failure-receiver");
            ShapeCounters.Hit(observation + "results:" + (results.Count >= 2 ? "2+" : results.Count.ToString()));
        }
        if (cancellation) return "contradictory-leg:unprotected-cancellation";
        if (exception) return "contradictory-leg:unprotected-exception";
        if (results.Count == 0) return nativeUnknown ? "missing-leg:result-identity" : "missing-leg:result";
        if (results.Count > 1)
        {
            if (observation is not null)
            {
                var layout = results.Any(r => r.Call.Parent is not ExpressionStatement) ? "value-use"
                    : results.Any(r => !r.Receiver.DescendantsAndSelf.OfType<Expression>().Any(e => AsyncTransform.Field(e, builder)))
                        ? "other-receiver"
                    : results.Select(r => r.Call.Parent?.Parent).Distinct().Count() == 1 ? "same-block"
                    : body.Descendants.OfType<SwitchStatement>().Any() ? "switch"
                    : body.Descendants.OfType<IfElseStatement>().Any() ? "conditional" : "other";
                ShapeCounters.Hit(observation + "multiple-results:" + layout);
            }
            // Repeated spelling is not a path. Only an unconditional pair
            // on the same machine is already contradictory before dispatch.
            var previousResult = false;
            var direct = results.Where(r => AsyncTransform.Field(r.Receiver, builder)
                && r.Receiver.Annotation<ILVariableResolveResult>() is null).Select(r => r.Call).ToHashSet();
            foreach (var s in body.Statements)
            {
                var hit = s is ExpressionStatement { Expression: InvocationExpression c } && direct.Contains(c);
                if (hit && previousResult) return "contradictory-leg:multiple-results";
                previousResult = hit;
            }
            return "unproven-leg:multiple-results";
        }
        var (result, target) = results[0];
        if (result.Parent is not ExpressionStatement statement || statement.Parent is not BlockStatement block)
            return "contradictory-leg:result-use";
        var previous = block.Statements.TakeWhile(s => s != statement).LastOrDefault();
        if (previous is not ExpressionStatement { Expression: AssignmentExpression
                { Operator: AssignmentOperatorType.Assign } store } || !AsyncTransform.Field(store.Left, state))
        {
            if (observation is not null)
            {
                var writes = body.Descendants.OfType<AssignmentExpression>().Where(a => AsyncTransform.Field(a.Left, state)).ToList();
                var shape = writes.Count == 0 ? "no-write"
                    : !writes.Any(a => AsyncTransform.Literal(a.Right, -2)) ? "no-literal-terminal"
                    : !block.Statements.TakeWhile(s => s != statement).OfType<ExpressionStatement>()
                        .Any(s => s.Expression is AssignmentExpression a && writes.Contains(a) && AsyncTransform.Literal(a.Right, -2))
                        ? "other-path"
                    : previous is VariableDeclarationStatement ? "local"
                    : previous is ExpressionStatement { Expression: AssignmentExpression } ? "store"
                    : previous is LabelStatement ? "label"
                    : previous is ExpressionStatement { Expression: InvocationExpression } ? "call" : "other";
                ShapeCounters.Hit(observation + "result-state:" + shape);
            }
            return "missing-leg:result-state";
        }
        if (!AsyncTransform.Literal(store.Right, -2)) return "contradictory-leg:result-state";
        if (checkSuccess is not null)
        {
            if (checkSuccess(previous, statement) is { } failure) return failure;
        }
        else
        {
            if (!target.DescendantsAndSelf.OfType<Expression>().Any(e => AsyncTransform.Field(e, builder)))
                return "missing-leg:result-receiver";
            if (result.Target is MemberReferenceExpression { MemberName: "SetResult" or "TrySetResult" }
                && Arguments(type).Length == 1 && result.Arguments.Count != 1)
                return "contradictory-leg:result-arity";
        }
        if (unknownReceiver) return "unproven-absence:failure-receiver";
        if (body.Descendants.Any(n => n is ThrowStatement or ThrowExpression)) return "unproven-absence:throw";
        if (nativeUnknown) return "unproven-absence:native";
        if (awaits) return "unproven-absence:await";
        return otherCall ? "unproven-absence:call" : "missing-leg:exception";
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
