using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Decompilation.Transforms;

namespace Il2CppStudio.Core.Decompilation.Coroutines;

internal sealed partial class AsyncStateMachineInfo
{
    private static string? SetStateMachineProof(Statement statement, string builder, AstType builderType,
        BuilderKind kind, ParameterDeclaration parameter, out string shape)
    {
        shape = statement is ExpressionStatement { Expression: AssignmentExpression } ? "store" : "other";
        if (statement is not ExpressionStatement { Expression: InvocationExpression call }) return null;
        shape = "call";

        bool IsParameter(Expression e)
        {
            if (e is not IdentifierExpression { TypeArguments.Count: 0 } id || id.Identifier != parameter.Name
                || string.IsNullOrEmpty(parameter.Name) || id.GetSymbol() is IMember
                || id.GetSymbol() is IParameter symbol && !Equals(symbol, parameter.GetSymbol())) return false;
            var slot = id.Annotation<ILVariableResolveResult>()?.Variable;
            return (slot is null || slot is { Kind: ICSharpCode.Decompiler.IL.VariableKind.Parameter, Index: 0 })
                && (parameter.Annotation<ILVariableResolveResult>() is not { } binding || ReferenceEquals(binding.Variable, slot))
                && (id.Annotation<ResolveResult>() is not { } resolved || resolved.Type.FullName == Services + "IAsyncStateMachine");
        }

        bool Builder(Expression e) => AsyncTransform.Field(e, builder)
            && e.Annotation<ILVariableResolveResult>() is null && e.GetSymbol() is not IParameter
            && (e is not IdentifierExpression || parameter.Name != builder)
            && (e.GetSymbol() is null || e.GetSymbol() is IField { IsStatic: false, IsVolatile: false } field
                && field.Name == builder && (builderType.Annotation<TypeResolveResult>() is not { } type
                    || type.Type.Equals(field.ReturnType)));

        if (call.Target is MemberReferenceExpression { MemberName: "SetStateMachine", TypeArguments.Count: 0 } target
            && call.Arguments.Count == 1 && IsParameter(call.Arguments.Single()))
        {
            if ((call.GetSymbol() ?? target.GetSymbol()) is { } method && method is not IMethod
                { Name: "SetStateMachine", IsStatic: false, Parameters.Count: 1, ReturnType.Kind: TypeKind.Void }) return null;
            if (Builder(target.Target)) return "field";
            if (target.Target is not InvocationExpression { Arguments.Count: 1,
                    Target: MemberReferenceExpression { MemberName: "As", TypeArguments.Count: 2 } cast } reinterpret
                || reinterpret.Arguments.Single() is not DirectionExpression { FieldDirection: FieldDirection.Ref } reference)
                return null;

            var destination = cast.TypeArguments.Last();
            var source = cast.TypeArguments.First();
            var slot = reference.Expression;
            var runtime = AsyncTransform.RuntimeUnsafe(reinterpret, cast);
            if (runtime && SameType(destination, builderType) && SameType(source, builderType) && Builder(slot))
                return "unsafe-as-builder";
            if (kind == BuilderKind.Custom) return null;
            // Builder/core destination with a plain field path rooted at the
            // builder field: storage identity is the builder's own storage.
            var rooted = slot;
            var plain = true;
            while (!Builder(rooted))
            {
                if (rooted is not MemberReferenceExpression part || !PlainField(part)) { plain = false; break; }
                rooted = part.Target;
            }
            var shortUnsafe = cast.Target is IdentifierExpression { Identifier: "Unsafe", TypeArguments.Count: 0 }
                && cast.Target.Annotation<ResolveResult>() is null && cast.GetSymbol() is null
                && reinterpret.GetSymbol() is null && parameter.Name != "Unsafe";
            if (plain && (runtime || shortUnsafe)
                && (SameType(destination, builderType) || IsBcl(destination, Services + "AsyncMethodBuilderCore")))
                return SameType(destination, builderType) ? "unsafe-as-builder" : "unsafe-as-core";

            // Canonical BCL core paths in unbound output. A conflicting symbol,
            // different member or arbitrary chain below m_builder is not evidence.
            var stateMachine = slot as MemberReferenceExpression;
            var leaf = stateMachine?.MemberName is "m_stateMachine" or "_stateMachine";
            if (leaf) slot = stateMachine!.Target;
            if (slot is not MemberReferenceExpression { MemberName: "m_coreState" or "_coreState" } core) return null;
            var nested = core.Target is MemberReferenceExpression { MemberName: "m_builder" or "_builder" } inner
                && Builder(inner.Target);
            if (!nested && !Builder(core.Target) || !PlainField(core)
                || nested && !PlainField((MemberReferenceExpression)core.Target)
                || leaf && !PlainField(stateMachine!)) return null;
            var legacy = leaf && !nested && core.MemberName == "m_coreState" && stateMachine!.MemberName == "m_stateMachine";
            if (!runtime && !(legacy && cast.Target is IdentifierExpression { Identifier: "Unsafe", TypeArguments.Count: 0 }
                && cast.Target.Annotation<ResolveResult>() is null && cast.GetSymbol() is null && reinterpret.GetSymbol() is null
                && parameter.Name != "Unsafe" && !statement.GetParent<TypeDeclaration>()!.Members
                    .OfType<FieldDeclaration>().SelectMany(f => f.Variables).Any(v => v.Name == "Unsafe"))) return null;
            var erased = legacy && source.Annotation<TypeResolveResult>() is null && source is
                (SimpleType { Identifier: "object", TypeArguments.Count: 0 } or PrimitiveType { Keyword: "object" });
            if (leaf ? !IsBcl(source, Services + "IAsyncStateMachine") && !erased
                     : !IsBcl(source, Services + "AsyncMethodBuilderCore")) return null;
            if (IsBcl(destination, Services + "AsyncMethodBuilderCore")) return "unsafe-as-core";
            return !nested && kind == BuilderKind.TaskGeneric && SameType(destination, builderType)
                ? "unsafe-as-builder" : null;
        }

        // A native target address alone does not identify the operation.
        if (!Intrinsic(call, "CallNative", out _) || call.Arguments.Count != 5) return null;
        var args = call.Arguments.ToArray();
        if (Zero(args[3])) { shape = "native-zero-identity"; return null; }
        shape = "native-wrong-identity";
        if (!Intrinsic(args[3], "Asm", out var identity) || identity.Arguments.Count != 1
            || identity.Arguments.Single() is not PrimitiveExpression { Value: string named }
            || !NativeIdentity(named, builderType)) return null;
        shape = "native-operands";
        if (args[0] is not PrimitiveExpression { Value: string { Length: > 0 } }
            || !Intrinsic(args[1], "Reinterpret", out var receiver) || receiver.Arguments.Count != 1
            || !Intrinsic(args[2], "Reinterpret", out var argument) || argument.Arguments.Count != 1
            || !IsParameter(argument.Arguments.Single()) || !Zero(args[4])) return null;

        var root = receiver.Arguments.Single();
        var depth = 0;
        while (!Builder(root))
        {
            if (root is not MemberReferenceExpression part || !PlainField(part))
            {
                shape = "native-operands:receiver"; return null;
            }
            if (part.GetSymbol() is IField field && (depth > 0 || part.Target is MemberReferenceExpression))
            {
                if (field.DeclaringType is not { } parent || !CompileFixups.IsOffsetZeroField(field, parent)
                    || part.Target.Annotation<ResolveResult>() is { } resolved && !parent.Equals(resolved.Type)
                    || Builder(part.Target) && builderType.Annotation<TypeResolveResult>() is { } type
                        && !parent.Equals(type.Type)) { shape = "native-operands:offset"; return null; }
            }
            else if (part.GetSymbol() is not IField && (depth != 0 || !Builder(part.Target)
                || part.MemberName is "Task" or "IsCompleted" or "Result"))
            { shape = "native-operands:receiver"; return null; }
            depth++;
            root = part.Target;
        }
        return depth > 1 ? "native-nested" : "native-identity";
    }

    private static bool PlainField(MemberReferenceExpression e) => e.TypeArguments.Count == 0
        && (e.GetSymbol() is null || e.GetSymbol() is IField { IsStatic: false, IsVolatile: false } field && field.Name == e.MemberName);

    internal static bool Zero(Expression e) => e is PrimitiveExpression { Value: 0 or 0L or 0u or 0UL };

    internal static bool Intrinsic(Expression e, string name, out InvocationExpression invocation)
    {
        invocation = null!;
        bool Matches(ISymbol? symbol) => symbol is null || symbol is IMethod
            { IsStatic: true, DeclaringType.FullName: "Il2CppStudio.Native.NativeIntrinsics" } method && method.Name == name;
        if (e is not InvocationExpression { Target: MemberReferenceExpression member } found
            || member.MemberName != name || !NativeIntrinsicsAst.IsTarget(member.Target)
            || member.Target.Annotation<ResolveResult>() is not (null or TypeResolveResult)
            || !Matches(found.GetSymbol()) || !Matches(member.GetSymbol())
            || (name == "Reinterpret"
                ? member.TypeArguments.Count != 1 || member.TypeArguments.Single() is not PrimitiveType { Keyword: "long" or "ulong" }
                : member.TypeArguments.Count != 0)) return false;
        invocation = found;
        return true;
    }

    private static bool NativeIdentity(string named, AstType builderType)
    {
        // Compare the entire method token and declaring type. Keep namespace
        // and generic argument identities, including the builder's namespace.
        var separator = named.LastIndexOf("::", StringComparison.Ordinal);
        if (separator <= 0 || named[(separator + 2)..] is not ("SetStateMachine" or "SetStateMachine_RuntimeMethod"
            or "SetStateMachine_MethodInfo")) return false;
        // Field declarations may be short-named while the recovered identity is
        // fully qualified; compare simple names + generic arguments, with
        // receiver/parameter provenance supplying the remaining evidence.
        static string Compact(string s) => System.Text.RegularExpressions.Regex.Replace(
            s.Replace("global::", "", StringComparison.Ordinal)
                .Replace(", ", ",", StringComparison.Ordinal).Replace('+', '.'),
            @"(?:[A-Za-z_]\w*\.)+(?=[A-Za-z_])", "");
        static string Identity(AstType type)
        {
            if (type.Annotation<TypeResolveResult>()?.Type is { Kind: not TypeKind.Unknown } resolved)
                return resolved.FullName.Replace('+', '.') + (resolved.TypeArguments.Count == 0 ? ""
                    : "<" + string.Join(",", resolved.TypeArguments.Select(a =>
                        Identity(new TypeSystemAstBuilder().ConvertType(a)))) + ">");
            if (type is TupleAstType tuple)
                return "System.ValueTuple<" + string.Join(",", tuple.Children.OfType<TupleTypeElement>().Select(e => Identity(e.Type))) + ">";
            var args = Arguments(type);
            if (args.Length == 0) return Compact(type.ToString());
            var name = type is MemberType member
                ? (member.Target + "." + member.MemberName).Replace("global::", "", StringComparison.Ordinal)
                : ((SimpleType)type).Identifier;
            return name + "<" + string.Join(",", args.Select(Identity)) + ">";
        }
        var identity = Identity(builderType);
        var owner = named[..separator].Replace("global::", "", StringComparison.Ordinal)
            .Replace(", ", ",", StringComparison.Ordinal).Replace('+', '.');
        // A qualified builder declaration must match the namespace exactly;
        // a short declaration can only be compared by simple name + arguments.
        if (!identity.Contains('.')) return Compact(owner) == identity;
        var ownerArgs = owner.IndexOf('<');
        var identityArgs = identity.IndexOf('<');
        return (ownerArgs < 0) == (identityArgs < 0)
            && (ownerArgs < 0 ? owner == identity
                : owner[..ownerArgs] == identity[..identityArgs]
                    && Compact(owner[ownerArgs..]) == Compact(identity[identityArgs..]));
    }
}
