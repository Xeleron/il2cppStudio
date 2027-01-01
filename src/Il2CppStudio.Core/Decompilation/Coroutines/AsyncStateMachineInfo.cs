using System.Text.RegularExpressions;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.CSharp.Syntax.PatternMatching;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Diagnostics;

namespace Il2CppStudio.Core.Decompilation.Coroutines;

/// <summary>Field roles in an async state machine. Iterator machines are disjoint.</summary>
internal sealed partial class AsyncStateMachineInfo
{
    internal enum BuilderKind { Void, Task, TaskGeneric, Custom }

    [GeneratedRegex(@"^(?:<([^>]+)>|_(.+)_)d__[0-9]+$")]
    private static partial Regex MachineName();

    [GeneratedRegex(@"^(?:<([^>]+)>|_(.+)_)5__[0-9]+$")]
    private static partial Regex HoistedName();

    internal required TypeDeclaration Type { get; init; }
    internal required string MethodName { get; init; }
    internal required MethodDeclaration MoveNext { get; init; }
    internal required BuilderKind Kind { get; init; }
    internal required Dictionary<string, AstType> Fields { get; init; }
    internal required string State { get; init; }
    internal required string Builder { get; init; }
    internal required HashSet<string> Awaiters { get; init; }
    internal string? OuterThis { get; init; }
    internal AstType BuilderType => Fields[Builder];
    internal Dictionary<string, (string Name, AstType Type)> HoistedLocals { get; } = [];
    internal Dictionary<string, string> Copies { get; } = [];

    internal bool IsPlumbing(string field) => field == State || field == Builder || Awaiters.Contains(field)
        || field == OuterThis || HoistedLocals.ContainsKey(field);

    internal const string Services = "System.Runtime.CompilerServices.";
    internal const string TaskName = "System.Threading.Tasks.Task";

    internal static AstType[] Arguments(AstType type) => type switch
    {
        SimpleType simple => simple.TypeArguments.ToArray(),
        MemberType member => member.TypeArguments.ToArray(),
        _ => [],
    };

    // A short name by itself cannot establish a builder or awaiter identity.
    internal static bool IsBcl(AstType type, string fullName, int arity = 0)
    {
        if (Arguments(type).Length != arity) return false;
        if (type.Annotation<TypeResolveResult>()?.Type is { } resolved)
            return resolved.FullName == fullName && resolved.TypeArguments.Count == arity;
        var name = type switch
        {
            SimpleType simple => simple.Identifier,
            MemberType member => $"{member.Target}.{member.MemberName}",
            _ => "",
        };
        return name == fullName || name == "global::" + fullName;
    }

    internal static bool SameType(AstType left, AstType right) =>
        left.Annotation<TypeResolveResult>()?.Type is { } a && right.Annotation<TypeResolveResult>()?.Type is { } b
            ? a.Kind != TypeKind.Unknown && a.Equals(b)
            : left.IsMatch(right);

    internal bool Returns(AstType type) => Kind switch
    {
        BuilderKind.Void => type is PrimitiveType { Keyword: "void" },
        BuilderKind.Task => IsBcl(type, TaskName),
        BuilderKind.TaskGeneric => IsBcl(type, TaskName, 1) && SameType(Arguments(type)[0], Arguments(BuilderType)[0]),
        _ => type is not PrimitiveType { Keyword: "void" },
    };

    internal bool MachineType(AstType type) => type is SimpleType { TypeArguments.Count: 0 } s && s.Identifier == Type.Name
        || type is MemberType { TypeArguments.Count: 0, Target: SimpleType owner } m && m.MemberName == Type.Name
            && Type.Parent is TypeDeclaration outer && owner.Identifier == outer.Name;

    internal bool Allocation(Expression e) => e switch
    {
        ObjectCreateExpression { Arguments.Count: 0, Initializer: null } create => MachineType(create.Type),
        DefaultValueExpression { Type: { } type } => Type.ClassType == ClassType.Struct && MachineType(type),
        _ => false,
    };

    internal static AsyncStateMachineInfo? TryCreate(TypeDeclaration type, out string? reason)
    {
        reason = null;
        var match = MachineName().Match(type.Name);
        if (type.ClassType is not (ClassType.Struct or ClassType.Class) || !match.Success && !ShapeCounters.Enabled) return null;
        var declarations = type.Members.OfType<FieldDeclaration>().ToList();
        var names = declarations.SelectMany(f => f.Variables.Select(v => v.Name)).ToArray();
        if (names.Any(n => n is "<>2__current" or "__2__current")
            || !names.Any(n => n is "<>t__builder" or "__t__builder")) return null;

        if (!match.Success)
        {
            // Includes async lambdas, which have no matching named factory.
            ShapeCounters.Hit("async:skipped:machine-name");
            return null;
        }
        ShapeCounters.Hit("async:candidate");
        reason = "machine-shape:generic";
        if (type.TypeParameters.Count != 0) return null;
        reason = "machine-shape:interface";
        var methods = type.Members.OfType<MethodDeclaration>().ToArray();
        static bool Interface(AstType t) => IsBcl(t, Services + "IAsyncStateMachine")
            || t is SimpleType { Identifier: "IAsyncStateMachine", TypeArguments.Count: 0 } && t.Annotation<TypeResolveResult>() is null;
        if (type.BaseTypes.Count != 1 || !Interface(type.BaseTypes.Single())) return null;
        reason = "machine-shape:members";
        if (type.Members.Any(m => m is not (FieldDeclaration or MethodDeclaration or ConstructorDeclaration))
            || methods.Length != 2
            || methods.Where(m => m.Name == "MoveNext").ToArray() is not
                [{ Body: not null, Parameters.Count: 0, ReturnType: PrimitiveType { Keyword: "void" } } moveNext]
            || moveNext.Modifiers.HasFlag(Modifiers.Static)
            || methods.SingleOrDefault(m => m.Name == "SetStateMachine") is not
                { Body: not null, Parameters.Count: 1, ReturnType: PrimitiveType { Keyword: "void" } } set
            || set.Modifiers.HasFlag(Modifiers.Static) || set.Parameters.Single().Type is not { } parameterType || !Interface(parameterType)
            || type.Members.OfType<ConstructorDeclaration>().Any(c => c.Modifiers.HasFlag(Modifiers.Static)
                || c.Parameters.Count != 0 || c.Body is not { Statements.Count: 0 } || c.Initializer is not null))
            return null;
        reason = "machine-shape:fields";
        if (declarations.Any(d => d.Modifiers.HasFlag(Modifiers.Static) || d.Variables.Any(v => v.Initializer is not null))
            || names.Distinct().Count() != names.Length
            || names.Where(n => n is "<>1__state" or "__1__state").ToArray() is not [var state]
            || names.Where(n => n is "<>t__builder" or "__t__builder").ToArray() is not [var builder]
            || names.Count(n => n is "<>4__this" or "__4__this") > 1)
            return null;
        var fields = declarations.SelectMany(f => f.Variables.Select(v => (v.Name, f.ReturnType)))
            .ToDictionary(f => f.Name, f => f.ReturnType, StringComparer.Ordinal);
        if (fields[state] is not PrimitiveType { Keyword: "int" } && !IsBcl(fields[state], "System.Int32")) return null;
        var b = fields[builder];
        BuilderKind kind;
        if (IsBcl(b, Services + "AsyncVoidMethodBuilder")) kind = BuilderKind.Void;
        else if (IsBcl(b, Services + "AsyncTaskMethodBuilder")) kind = BuilderKind.Task;
        else if (IsBcl(b, Services + "AsyncTaskMethodBuilder", 1)) kind = BuilderKind.TaskGeneric;
        else if (b is SimpleType or MemberType) kind = BuilderKind.Custom;
        else { reason = "builder-type"; return null; }

        // Count this independent blocker even when an earlier proof fails.
        // The native lift can lose the entire exception region.
        if (ShapeCounters.Enabled && !moveNext.Body.Statements.OfType<TryCatchStatement>().Any(t => t.CatchClauses.Count != 0))
            ShapeCounters.Hit("async:bcl-builder:no-catch");

        var awaiters = names.Where(n => n.StartsWith("<>u__", StringComparison.Ordinal)
            || n.StartsWith("__u__", StringComparison.Ordinal)).ToHashSet(StringComparer.Ordinal);
        if (awaiters.Count == 0) { reason = "awaiter-field:none"; return null; }
        if (awaiters.Count > 1) ShapeCounters.Hit("async:awaiter-fields:multiple");
        // Field numbers identify spill slots. Several states may reuse a slot.
        for (var i = 1; i <= awaiters.Count; i++)
        {
            if (awaiters.Contains($"<>u__{i}") == awaiters.Contains($"__u__{i}"))
            {
                reason = "awaiter-field:wrong-index";
                return null;
            }
        }
        if (awaiters.Any(a => fields[a] is not (SimpleType or MemberType)))
        {
            reason = "awaiter-field:type";
            return null;
        }

        // A user operation in SetStateMachine must not disappear with the type.
        var setBody = set.Body.Statements.ToList();
        if (setBody.LastOrDefault() is ReturnStatement { Expression: null }) setBody.RemoveAt(setBody.Count - 1);
        if (setBody.Count != 0)
        {
            var parameter = set.Parameters.Single().Name ?? "";
            string? proof = setBody.Count == 1 ? SetStateMachineProof(setBody[0], builder, fields[builder], kind, parameter) : null;
            if (proof is null)
            {
                reason = setBody.Count == 1 && setBody[0] is ExpressionStatement { Expression: InvocationExpression
                    { Target: MemberReferenceExpression { MemberName: "SetStateMachine" } } }
                    ? "set-state-machine:receiver" : "set-state-machine:body";
                return null;
            }
            ShapeCounters.Hit("async:set-state-machine:proven:" + proof);
        }

        var info = new AsyncStateMachineInfo
        {
            Type = type, MethodName = CapturedName(match), MoveNext = moveNext, Kind = kind, Fields = fields,
            State = state, Builder = builder, Awaiters = awaiters, OuterThis = names.FirstOrDefault(n => n is "<>4__this" or "__4__this"),
        };
        foreach (var (name, fieldType) in fields)
        {
            if (info.IsPlumbing(name)) continue;
            if (HoistedName().Match(name) is { Success: true } h)
                info.HoistedLocals.Add(name, (CapturedName(h), fieldType));
            else if (name.StartsWith("<>8__", StringComparison.Ordinal) || name.StartsWith("__8__", StringComparison.Ordinal)
                || name.StartsWith("<>7__wrap", StringComparison.Ordinal) || name.StartsWith("__7__wrap", StringComparison.Ordinal))
                info.HoistedLocals.Add(name, (name.Replace('<', '_').Replace('>', '_'), fieldType));
            else
                info.Copies.Add(name, name.StartsWith("<>3__", StringComparison.Ordinal) || name.StartsWith("__3__", StringComparison.Ordinal)
                    ? name[5..] : name);
        }
        reason = null;
        return info;

        static string CapturedName(System.Text.RegularExpressions.Match m) => m.Groups[1].Success ? m.Groups[1].Value : m.Groups[2].Value;
    }

    // The generated SetStateMachine body is plumbing only when the receiver and
    // the invoked identity are both proven. A native call whose target identity
    // was not recovered (zero metadata argument) stays a visible decline: shape
    // alone cannot distinguish it from a user operation.
    private static string? SetStateMachineProof(Statement statement, string builder, AstType builderType,
        BuilderKind kind, string parameter)
    {
        if (statement is not ExpressionStatement { Expression: InvocationExpression call }) return null;
        bool IsParameter(Expression e) => e is IdentifierExpression id && id.Identifier == parameter;
        bool RootedAtBuilder(Expression e, out string[] path)
        {
            var segments = new List<string>();
            while (e is MemberReferenceExpression { TypeArguments.Count: 0 } member)
            {
                segments.Add(member.MemberName);
                e = member.Target;
            }
            segments.Reverse();
            path = segments.ToArray();
            return AsyncTransform.Field(e, builder);
        }
        bool Intrinsic(Expression e, string name, out InvocationExpression invocation)
        {
            invocation = null!;
            if (e is not InvocationExpression { Target: MemberReferenceExpression member } found
                || member.MemberName != name || member.TypeArguments.Count > 1) return false;
            var root = member.Target;
            while (root is MemberReferenceExpression nested) root = nested.Target;
            if (root is not IdentifierExpression { Identifier: "NativeIntrinsics" }
                && member.Target.ToString() != "NativeIntrinsics") return false;
            invocation = found;
            return true;
        }

        if (call.Target is MemberReferenceExpression { MemberName: "SetStateMachine", TypeArguments.Count: 0 } target
            && call.Arguments.Count == 1 && IsParameter(call.Arguments.Single()))
        {
            if (AsyncTransform.Field(target.Target, builder)) return "field";
            // Unsafe.As<_, Builder>(ref builder.<...>) and the BCL core variant
            // Unsafe.As<_, AsyncMethodBuilderCore>(ref builder.m_coreState.<...>).
            if (target.Target is InvocationExpression { Arguments.Count: 1,
                    Target: MemberReferenceExpression { MemberName: "As", TypeArguments.Count: 2 } asMember } reinterpret
                && reinterpret.Arguments.Single() is DirectionExpression { FieldDirection: FieldDirection.Ref } reference
                && RootedAtBuilder(reference.Expression, out var path))
            {
                var destination = asMember.TypeArguments.Last();
                if (SameType(destination, builderType)) return "unsafe-as-builder";
                if (kind != BuilderKind.Custom && IsBcl(destination, Services + "AsyncMethodBuilderCore")
                    && path.Length >= 2 && path[0] is "m_coreState" or "m_builder") return "unsafe-as-core";
            }
            return null;
        }

        // Custom builders inline into a native call on a builder sub-field.
        // Accept only when the recovered method identity names this builder
        // type's SetStateMachine and both operands are the builder sub-field
        // and the interface parameter, with no other effectful argument.
        if (!Intrinsic(call, "CallNative", out _) || call.Arguments.Count != 5) return null;
        var args = call.Arguments.ToArray();
        if (args[0] is not PrimitiveExpression { Value: string }
            || !Intrinsic(args[1], "Reinterpret", out var receiver) || receiver.Arguments.Count != 1
            || !RootedAtBuilder(receiver.Arguments.Single(), out var receiverPath) || receiverPath.Length != 1
            || !Intrinsic(args[2], "Reinterpret", out var argument) || argument.Arguments.Count != 1
            || !IsParameter(argument.Arguments.Single())
            || !Intrinsic(args[3], "Asm", out var identity) || identity.Arguments.Count != 1
            || identity.Arguments.Single() is not PrimitiveExpression { Value: string named }
            || args[4] is not PrimitiveExpression { Value: 0L }) return null;
        // The recovered identity is fully qualified with ValueTuple spelling,
        // while the field declaration may be short-named with tuple syntax.
        // Compare simple names and generic arguments recursively; receiver and
        // parameter provenance above supply the remaining identity evidence.
        static string Normalize(string text) => Regex.Replace(
            text.Replace("global::", "", StringComparison.Ordinal).Replace(" ", "", StringComparison.Ordinal),
            @"(?:[A-Za-z_]\w*\.)+(?=[A-Za-z_])", "");
        static string Identity(AstType type)
        {
            if (type.Annotation<TypeResolveResult>()?.Type is { } resolved)
            {
                var name = resolved.FullName[(resolved.FullName.LastIndexOfAny(['.', '+']) + 1)..];
                return name + (resolved.TypeArguments.Count == 0 ? ""
                    : "<" + string.Join(",", resolved.TypeArguments.Select(a =>
                        Identity(new TypeSystemAstBuilder().ConvertType(a)))) + ">");
            }
            return type switch
            {
                SimpleType simple => simple.Identifier + (simple.TypeArguments.Count == 0 ? ""
                    : "<" + string.Join(",", simple.TypeArguments.Select(Identity)) + ">"),
                MemberType member => member.MemberName + (member.TypeArguments.Count == 0 ? ""
                    : "<" + string.Join(",", member.TypeArguments.Select(Identity)) + ">"),
                PrimitiveType primitive => primitive.Keyword,
                _ when type.ToString().StartsWith('(') => Normalize(Regex.Replace("<" + type + ">", @"<\(([^()]*)\)>", match =>
                    "<ValueTuple<" + string.Join(",", match.Groups[1].Value.Split(',')
                        .Select(part => part.Trim() is var p && p.LastIndexOf(' ') is var cut && cut > 0
                            ? p[..cut] : p)) + ">>"))[1..^1],
                _ => Normalize(type.ToString()),
            };
        }
        var separator = named.IndexOf("::SetStateMachine", StringComparison.Ordinal);
        return separator > 0 && Normalize(named[..separator]) == Identity(builderType)
            ? "native-identity" : null;
    }
}
