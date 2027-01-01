using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Decompilation.Transforms;
using Il2CppStudio.Core.Diagnostics;
using static Il2CppStudio.Core.Decompilation.Coroutines.AsyncStateMachineInfo;

namespace Il2CppStudio.Core.Decompilation.Coroutines;

/// <summary>Rebuilds one call-shaped BCL await. All destructive matching is on a private copy.</summary>
public static class AsyncTransform
{
    public static int Apply(SyntaxTree tree, Action<string, string>? report = null) =>
        Apply(tree, AstWalk.ScanFlags(tree), report);

    public static int Apply(SyntaxTree tree, LanguageVersion languageVersion, Action<string, string>? report = null) =>
        Apply(tree, AstWalk.ScanFlags(tree), report,
            allowAsyncSyntax: CSharpLanguageVersions.Normalize(languageVersion) >= LanguageVersion.CSharp5);

    internal static int Apply(SyntaxTree tree, in TreeFlags flags, Action<string, string>? report = null,
        IReadOnlySet<string>? referencedElsewhere = null, bool allowAsyncSyntax = true)
    {
        if (!flags.HasCompilerGeneratedTypes || EnvSwitches.IsOn(EnvSwitches.NoAsyncReconstruction)) return 0;
        var rebuilt = 0;
        foreach (var type in AstWalk.Collect<TypeDeclaration>(tree))
        {
            if (type.Parent is not TypeDeclaration outer) continue;
            void Decline(string leg)
            {
                if (ShapeCounters.Enabled) ShapeCounters.Hit("async:declined:" + leg);
                report?.Invoke(type.Name, leg);
            }
            if (AsyncStateMachineInfo.TryCreate(type, out var reason) is not { } info)
            {
                if (reason is not null) Decline(reason);
                continue;
            }
            if (!allowAsyncSyntax) { Decline("langversion"); continue; }
            var factory = CoroutineTransform.SelectFactory(outer, info.MethodName, type, info.IsPlumbing, info.Allocation);
            if (factory is null) { Decline("factory-not-found"); continue; }
            if (!info.Returns(factory.ReturnType)) { Decline("builder-return-mismatch"); continue; }
            if (new FactoryProof(info, factory).Check(outer) is { } leg) { Decline(leg); continue; }

            var pairing = new AwaitPairing(info, factory);
            if (pairing.Rewrite() is { } failure) { Decline(failure); continue; }
            factory.Body = pairing.Output;
            factory.Modifiers |= Modifiers.Async;
            ThisQualifier.Simplify(factory);
            var keep = CoroutineTransform.StillReferenced(tree, type)
                || referencedElsewhere?.Contains($"{outer.Name}/{type.Name}") == true;
            if (keep) report?.Invoke(type.Name, "body reconstructed, state machine retained for remaining references");
            else CoroutineTransform.RemoveWithComments(type);
            pairing.Output.Statements.First().AddLeadingTrivia(new Comment(
                $" Il2CppStudio: async reconstructed from {type.Name}.MoveNext (state machine class {(keep ? "retained" : "hidden")}).",
                CommentType.SingleLine));
            ShapeCounters.Hit("async:applied");
            rebuilt++;
        }
        return rebuilt;
    }

    private static bool Id(Expression? expression, string? name) =>
        expression is IdentifierExpression { TypeArguments.Count: 0 } id && id.Identifier == name;

    internal static bool Field(Expression? expression, string name) => Id(expression, name)
        || expression is MemberReferenceExpression { Target: ThisReferenceExpression, TypeArguments.Count: 0 } member
            && member.MemberName == name;

    private static bool Literal(Expression? expression, int value) =>
        expression is PrimitiveExpression { Value: int i } && i == value
        || value < 0 && expression is UnaryOperatorExpression { Operator: UnaryOperatorType.Minus,
            Expression: PrimitiveExpression { Value: int n } } && n == -value;

    private static AssignmentExpression? Store(Statement statement) =>
        statement is ExpressionStatement { Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign } a } ? a : null;

    private static bool IsVar(AstType type) => type is SimpleType { Identifier: "var", TypeArguments.Count: 0 };

    // Walk in execution order. A value copy advances the chain to a new receiver.
    // Only a writable ref binding can add a second name for the same storage.
    private sealed class FactoryProof(AsyncStateMachineInfo info, MethodDeclaration factory)
    {
        private enum Slot { None, Local, Field }

        private readonly HashSet<string> names = new(StringComparer.Ordinal);
        private readonly HashSet<string> machine = new(StringComparer.Ordinal);
        private readonly HashSet<string> written = new(StringComparer.Ordinal);
        private readonly HashSet<string> receivers = new(StringComparer.Ordinal);
        private readonly HashSet<string> pending = new(StringComparer.Ordinal);
        private Slot current, started;
        private bool fieldReady, unsafeAs, machineRef, inert;
        private string shape = "field";

        internal string? Check(TypeDeclaration outer)
        {
            if (factory.Body is null || factory.TypeParameters.Count != 0 || factory.Modifiers.HasFlag(Modifiers.Async)
                || factory.Ancestors.OfType<TypeDeclaration>().Any(t => t.Modifiers.HasFlag(Modifiers.Unsafe))
                || factory.Parameters.Any(p => p.ParameterModifier != ReferenceKind.None)) return "factory-signature";
            foreach (var parameter in factory.Parameters)
                if (parameter.Name is null || !names.Add(parameter.Name)) return "factory-parameter-copy-mismatch";
            if (names.Count != info.Copies.Count || !names.SetEquals(info.Copies.Values)
                || info.Copies.Any(c => !factory.Parameters.Any(p => p.Name == c.Value && p.Type is { } type
                    && SameType(type, info.Fields[c.Key])))
                || factory.Modifiers.HasFlag(Modifiers.Static) != (info.OuterThis is null)
                || info.OuterThis is { } self && info.Fields[self].ToString() != outer.Name)
                return "factory-parameter-copy-mismatch";

            var last = factory.Body.Statements.LastOrDefault() as ReturnStatement;
            foreach (var statement in factory.Body.Statements)
            {
                if (statement == last) break;
                if (Store(statement) is { Left: IdentifierExpression { Identifier: "_", TypeArguments.Count: 0 } discard } store
                    && CompileFixups.IsDiscard(discard) && !names.Contains("_") && !outer.Members.Any(m => m.Name == "_")
                    && InertDiscard(store.Right))
                {
                    inert = true;
                    continue;
                }
                if (started != Slot.None) return "factory-extra-statement";
                var failure = statement switch
                {
                    VariableDeclarationStatement { Variables.Count: 1, Modifiers: Modifiers.None } declaration =>
                        Declare(declaration.Type, declaration.Variables.Single()),
                    ExpressionStatement { Expression: InvocationExpression
                        { Target: MemberReferenceExpression { MemberName: "Start" } start } call } => Start(start, call),
                    _ when Store(statement) is { } assignment => Write(assignment.Left, assignment.Right),
                    _ => "factory-extra-statement",
                };
                if (failure is not null) return failure;
            }
            if (machine.Count == 0) return "factory-machine-allocation";
            if (started == Slot.None) return "factory-start-call";
            if (info.Kind == BuilderKind.Void ? last?.Expression is not null
                : last?.Expression is not MemberReferenceExpression { MemberName: "Task", TypeArguments.Count: 0 } task
                    || Receiver(task.Target) != started) return "factory-task-return";

            if (ShapeCounters.Enabled)
            {
                var proven = unsafeAs ? "unsafe-as" : machineRef ? "machine-ref" : inert && shape == "field" ? "inert" : shape;
                ShapeCounters.Hit("async:factory:proven:" + proven);
            }
            return null;
        }

        private static bool Known(Expression e, HashSet<string> values) =>
            e is IdentifierExpression { TypeArguments.Count: 0 } id && values.Contains(id.Identifier)
                && id.GetSymbol() is not IMember;

        private bool MachineField(Expression e, out string name)
        {
            name = "";
            if (e is not MemberReferenceExpression { TypeArguments.Count: 0 } member
                || !Known(member.Target, machine) || !info.Fields.TryGetValue(member.MemberName, out var type)
                || type.Parent is not FieldDeclaration declaration
                || (declaration.Modifiers & (Modifiers.Readonly | Modifiers.Volatile)) != 0
                || member.GetSymbol() is not (null or IField { IsStatic: false, IsVolatile: false, IsReadOnly: false })) return false;
            name = member.MemberName;
            return true;
        }

        private bool InertDiscard(Expression value)
        {
            if (value is PrimitiveExpression or NullReferenceExpression or ThisReferenceExpression or DefaultValueExpression) return true;
            if (value is DirectionExpression { FieldDirection: FieldDirection.Ref } reference) value = reference.Expression;
            return Known(value, names) && !Known(value, pending)
                || started == Slot.None && MachineField(value, out _);
        }

        private bool Create(Expression e) => e is InvocationExpression { Arguments.Count: 0,
            Target: MemberReferenceExpression { MemberName: "Create", TypeArguments.Count: 0, Target: TypeReferenceExpression t } }
            && SameType(t.Type, info.BuilderType);

        private static bool Default(Expression e, AstType type) =>
            e is DefaultValueExpression value && (value.Type is null || SameType(value.Type, type));

        private string? Declare(AstType type, VariableInitializer local)
        {
            var value = local.Initializer;
            if (value is not null && info.Allocation(value))
            {
                // Only a struct zero-init is inert when Create precedes allocation.
                if (machine.Count != 0 || !info.MachineType(type) && !IsVar(type) || !names.Add(local.Name)
                    || current != Slot.None && value is not DefaultValueExpression) return "factory-machine-allocation";
                machine.Add(local.Name);
                return null;
            }
            if (info.MachineType(type)) return "factory-machine-allocation";
            if (type is ComposedType { HasRefSpecifier: true, HasReadOnlySpecifier: false, PointerRank: 0,
                    ArraySpecifiers.Count: 0, HasNullableSpecifier: false } reference
                && value is DirectionExpression { FieldDirection: FieldDirection.Ref } binding)
            {
                if (Known(binding.Expression, machine))
                {
                    if (!info.MachineType(reference.BaseType) && !IsVar(reference.BaseType) || !names.Add(local.Name))
                        return "factory-machine-allocation";
                    machine.Add(local.Name);
                    machineRef = true;
                    return null;
                }
                if (!IsVar(reference.BaseType) && !SameType(reference.BaseType, info.BuilderType) || !names.Add(local.Name))
                    return "factory-builder-local";
                return Bind(local.Name, binding.Expression, byRef: true);
            }
            if (!IsVar(type) && !SameType(type, info.BuilderType) || !names.Add(local.Name)) return "factory-builder-local";
            if (value is null || Default(value, info.BuilderType))
            {
                if (IsVar(type) && value is not DefaultValueExpression { Type: not null }) return "factory-builder-local";
                pending.Add(local.Name);
                return null;
            }
            return Bind(local.Name, value, byRef: false);
        }

        private string? Bind(string name, Expression value, bool byRef)
        {
            if (current == Slot.None)
            {
                if (byRef || !Create(value)) return "factory-builder-create";
                shape = machine.Count == 0 ? "builder-first" : "local-create";
                current = Slot.Local;
            }
            else
            {
                var source = Receiver(value);
                if (source == Slot.None)
                    return Create(value) ? "factory-builder-create" : "factory-builder-local";
                shape = byRef ? "ref-alias" : shape == "field" ? "local-field" : "local-chain";
                if (!byRef || source != current) receivers.Clear();
                current = byRef ? source : Slot.Local;
                fieldReady = current == Slot.Field;
            }
            receivers.Add(name);
            return null;
        }

        private string? Write(Expression left, Expression right)
        {
            if (left is IdentifierExpression { TypeArguments.Count: 0 } id && id.GetSymbol() is not IMember)
            {
                if (pending.Remove(id.Identifier)) return Bind(id.Identifier, right, byRef: false);
                return Known(left, receivers) ? "factory-builder-local" : "factory-extra-statement";
            }
            if (!MachineField(left, out var field)) return "factory-extra-statement";
            // The machine is fresh. A default is redundant only before the first real write.
            if (!written.Contains(field) && Default(right, info.Fields[field]))
            {
                inert = true;
                return null;
            }
            if (field == info.Builder)
            {
                if (written.Contains(field)) return "factory-builder-store";
                if (current == Slot.None)
                {
                    if (!Create(right)) return "factory-builder-create";
                    current = Slot.Field;
                }
                else if (!Known(right, receivers)) return "factory-builder-store";
                // Storing a local makes either slot usable, but they remain
                // distinct. Start selects one and Task must use that same slot.
                fieldReady = true;
            }
            else if (field == info.State)
            {
                if (written.Contains(field) || !Literal(right, -1)) return "factory-state-store";
            }
            else if (field == info.OuterThis)
            {
                if (written.Contains(field) || right is not ThisReferenceExpression) return "factory-copy-store";
            }
            else if (!info.Copies.TryGetValue(field, out var copy)) return "factory-extra-statement";
            else if (written.Contains(field) || !Id(right, copy) || right.GetSymbol() is IMember) return "factory-copy-store";
            written.Add(field);
            return null;
        }

        private string? Start(MemberReferenceExpression start, InvocationExpression call)
        {
            if (machine.Count == 0) return "factory-machine-allocation";
            if (pending.Count != 0) return "factory-builder-local";
            if (!written.Contains(info.Builder)) return "factory-builder-store";
            if (!written.Contains(info.State)) return "factory-state-store";
            if (info.OuterThis is { } capture && !written.Contains(capture) || !written.IsSupersetOf(info.Copies.Keys))
                return "factory-copy-store";
            if (call.Arguments.Count != 1 || call.Arguments.Single() is not DirectionExpression { FieldDirection: FieldDirection.Ref } arg
                || !Known(arg.Expression, machine)
                || start.TypeArguments.Count != 0 && (start.TypeArguments.Count != 1 || !info.MachineType(start.TypeArguments.Single())))
                return "factory-start-arg";
            started = Receiver(start.Target);
            if (started == Slot.None) return "factory-start-receiver";
            if (started == Slot.Field && current == Slot.Local) shape = "stored-field";
            return null;
        }

        private Slot Storage(Expression e) => Known(e, receivers) ? current
            : fieldReady && MachineField(e, out var field) && field == info.Builder ? Slot.Field : Slot.None;

        private Slot Receiver(Expression value)
        {
            var direct = Storage(value);
            if (direct != Slot.None) return direct;
            if (value is not InvocationExpression { Arguments.Count: 1, Target: MemberReferenceExpression
                    { MemberName: "As", TypeArguments.Count: 2 } cast } call
                || call.Arguments.Single() is not DirectionExpression { FieldDirection: FieldDirection.Ref } reference
                || !RuntimeUnsafe(call, cast) || !SameType(cast.TypeArguments.Last(), info.BuilderType)) return Slot.None;

            var slot = reference.Expression;
            var from = cast.TypeArguments.First();
            var storage = Storage(slot);
            if (storage != Slot.None)
            {
                if (!SameType(from, info.BuilderType)) return Slot.None;
            }
            else
            {
                // An interior ref aliases the builder only if every link is an
                // actual offset-zero field, with matching types all the way up.
                if (from.Annotation<TypeResolveResult>()?.Type is not { } type
                    || info.BuilderType.Annotation<TypeResolveResult>()?.Type is not { } builder) return Slot.None;
                while (storage == Slot.None)
                {
                    if (slot is not MemberReferenceExpression { TypeArguments.Count: 0 } member
                        || member.GetSymbol() is not IField { DeclaringType: { } parent, IsVolatile: false } field
                        || field.Name != member.MemberName || !type.Equals(field.ReturnType)
                        || !CompileFixups.IsOffsetZeroField(field, parent)) return Slot.None;
                    slot = member.Target;
                    storage = Storage(slot);
                    type = parent;
                }
                if (!type.Equals(builder)) return Slot.None;
            }
            unsafeAs = true;
            return storage;
        }

        private static bool RuntimeUnsafe(InvocationExpression call, MemberReferenceExpression cast)
        {
            const string runtime = Services + "Unsafe";
            var target = cast.Target;
            if (target is not (TypeReferenceExpression or IdentifierExpression { TypeArguments.Count: 0 })) return false;
            if ((call.GetSymbol() ?? cast.GetSymbol()) is { } symbol && symbol is not IMethod
                { Name: "As", IsStatic: true, DeclaringType.FullName: runtime, ReturnType.Kind: TypeKind.ByReference }) return false;
            if (target.Annotation<ResolveResult>() is { } resolution)
                return resolution is TypeResolveResult && resolution.Type.FullName == runtime;
            return target is TypeReferenceExpression type && IsBcl(type.Type, runtime);
        }
    }

    private sealed class AwaitPairing(AsyncStateMachineInfo info, MethodDeclaration factory)
    {
        internal BlockStatement Output { get; } = new();
        private readonly BlockStatement body = (BlockStatement)info.MoveNext.Body!.Clone();
        private readonly List<VariableDeclarationStatement> declarations = [];
        private string? alias;

        private bool StateStore(Statement s, int value) =>
            Store(s) is { } a && Field(a.Left, info.State) && Literal(a.Right, value);

        private bool BuilderCall(Statement s, string name, out Expression[] args)
        {
            args = [];
            if (s is not ExpressionStatement { Expression: InvocationExpression
                    { Target: MemberReferenceExpression { TypeArguments.Count: 0 } m } call }
                || m.MemberName != name || !Field(m.Target, info.Builder)) return false;
            args = call.Arguments.ToArray();
            return true;
        }

        private static void TrimReturn(List<Statement> statements)
        {
            if (statements.LastOrDefault() is ReturnStatement { Expression: null })
                statements.RemoveAt(statements.Count - 1);
        }

        internal string? Rewrite()
        {
            var nodes = body.Descendants.ToArray();
            if (nodes.OfType<VariableInitializer>().Any(v => info.Fields.ContainsKey(v.Name))
                || nodes.Any(n => n is LambdaExpression or AnonymousMethodExpression or LocalFunctionDeclarationStatement
                or UnaryOperatorExpression { Operator: UnaryOperatorType.Await })) return "machine-shape";
            if (nodes.OfType<AssignmentExpression>().Any(a => Field(a.Left, info.State)
                && (a.Operator != AssignmentOperatorType.Assign || !(Literal(a.Right, 0) || Literal(a.Right, -1) || Literal(a.Right, -2)))))
                return "dispatch";

            // Both common layouts are valid: completion at the end of try, or
            // immediately after a catch which always returns.
            var all = body.Statements.ToList();
            if (all.OfType<TryCatchStatement>().ToArray() is not [{ CatchClauses.Count: 1, FinallyBlock: null } guard])
                return "completion:no-setexception";
            var handler = guard.CatchClauses.Single();
            var failure = handler.Body.Statements.ToList();
            var success = all.Skip(all.IndexOf(guard) + 1).ToList();
            TrimReturn(success);
            var exitsCatch = failure.LastOrDefault() is ReturnStatement { Expression: null };
            TrimReturn(failure);
            if (handler.Condition is not null || string.IsNullOrEmpty(handler.VariableName)
                || handler.Type is { } catchType && !IsBcl(catchType, "System.Exception")
                    && !(catchType is SimpleType { Identifier: "Exception" } && catchType.Annotation<TypeResolveResult>() is null)
                || failure.Count != 2 || !StateStore(failure[0], -2)
                || !BuilderCall(failure[1], "SetException", out var error) || error.Length != 1
                || !Id(error[0], handler.VariableName)) return "completion:no-setexception";

            var outsideTry = success.Count != 0;
            if (outsideTry && !exitsCatch) return "completion:partial";
            var core = guard.TryBlock.Statements.ToList();
            if (success.Count == 0)
            {
                TrimReturn(core);
                if (core.Count < 2) return "completion:no-setresult";
                success = core.GetRange(core.Count - 2, 2);
                core.RemoveRange(core.Count - 2, 2);
            }
            if (success.Count != 2 || !StateStore(success[0], -2)
                || !BuilderCall(success[1], "SetResult", out var result)
                || info.Kind == BuilderKind.TaskGeneric && result.Length != 1
                || info.Kind != BuilderKind.TaskGeneric && info.Kind != BuilderKind.Custom && result.Length != 0
                || result.Length > 1) return "completion:no-setresult";
            // Outside the protected region an exception in the return operand
            // would escape the builder. Moving such an expression is unsafe.
            if (result is [var returned])
            {
                var expected = Arguments(info.BuilderType).SingleOrDefault()
                    ?? (info.Kind == BuilderKind.Custom ? Arguments(factory.ReturnType).SingleOrDefault() : null);
                var declared = DeclaredType(returned);
                if (expected is not null && !MatchesResolved(returned, expected)
                    || expected is not null && declared is not null && !IsVar(declared) && !SameType(declared, expected)
                    || outsideTry && declared is null && returned is not (PrimitiveExpression or NullReferenceExpression or DefaultValueExpression))
                    return "completion:partial";
            }

            if (!ReadDeclarations(all.TakeWhile(s => s != guard))) return "dispatch";
            var leading = core.TakeWhile(s => s is VariableDeclarationStatement).ToArray();
            if (!ReadDeclarations(leading)) return "dispatch";
            core.RemoveRange(0, leading.Length);
            if (core.Count < 2 || !Dispatch(core[0], out var fresh, out var resume)) return "dispatch";

            // GetAwaiter, IsCompleted, the suspension/resume pair, and GetResult
            // form one unit. Preserve the receiver at its original evaluation point.
            var calls = nodes.OfType<InvocationExpression>().ToArray();
            int Calls(string name) => calls.Count(c => c.Target is MemberReferenceExpression m && m.MemberName == name);
            if (fresh.Length < 2 || Calls("GetAwaiter") != 1
                || !LocalWrite(fresh[^2], out var awaiter, out var acquire)
                || acquire is not InvocationExpression { Arguments.Count: 0, Target: MemberReferenceExpression
                    { MemberName: "GetAwaiter", TypeArguments.Count: 0 } get }
                || !TaskReceiver(get.Target) || !MatchesResolved(acquire, info.AwaiterType)
                || !LocalType(awaiter, info.AwaiterType)
                || fresh[^2] is not VariableDeclarationStatement && !declarations
                    .Any(d => d.Variables.Single().Name == awaiter)) return "await-pairing:getawaiter";
            if (fresh[^1] is not IfElseStatement { FalseStatement: null, TrueStatement: BlockStatement slow,
                Condition: UnaryOperatorExpression { Operator: UnaryOperatorType.Not,
                    Expression: MemberReferenceExpression { MemberName: "IsCompleted", TypeArguments.Count: 0 } test } }
                || !Id(test.Target, awaiter)
                || nodes.OfType<MemberReferenceExpression>().Count(m => m.MemberName == "IsCompleted") != 1)
                return "await-pairing:iscompleted";
            if (slow.Statements.ToArray() is not [var suspend, var save, ExpressionStatement
                    { Expression: InvocationExpression { Target: MemberReferenceExpression
                        { MemberName: "AwaitUnsafeOnCompleted" or "AwaitOnCompleted" } schedule } continuation },
                    ReturnStatement { Expression: null }]
                || !StateStore(suspend, 0) || Store(save) is not { } spill
                || !Field(spill.Left, info.Awaiter) || !Id(spill.Right, awaiter)
                || continuation.Arguments.ToArray() is not [DirectionExpression { FieldDirection: FieldDirection.Ref } first,
                    DirectionExpression { FieldDirection: FieldDirection.Ref, Expression: ThisReferenceExpression }]
                || !Id(first.Expression, awaiter)
                || schedule.TypeArguments.Count != 0 && (schedule.TypeArguments.Count != 2
                    || !SameType(schedule.TypeArguments.First(), info.AwaiterType) || !info.MachineType(schedule.TypeArguments.Last())))
                return "await-pairing:slow-path";
            if (!Field(schedule.Target, info.Builder)) return "await-pairing:builder-receiver";
            if (resume.Length != 3 || Store(resume[0]) is not { } restore || !Id(restore.Left, awaiter)
                || !Field(restore.Right, info.Awaiter) || Store(resume[1]) is not { Right: DefaultValueExpression clear } reset
                || !Field(reset.Left, info.Awaiter) || clear.Type is not null && !SameType(clear.Type, info.AwaiterType)
                || !StateStore(resume[2], -1)) return "await-pairing:resume";

            var consumed = core[1];
            var value = (consumed as ExpressionStatement)?.Expression;
            var awaitedType = Arguments(info.AwaiterType).SingleOrDefault();
            if (LocalWrite(consumed, out var destination, out var written))
            {
                value = written;
                if (awaitedType is not null && !LocalType(destination, awaitedType)) return "await-pairing:getresult";
            }
            else if (awaitedType is not null && info.Kind != BuilderKind.Custom) return "await-pairing:getresult";
            if (Calls("GetResult") != 1 || value is not InvocationExpression { Arguments.Count: 0,
                    Target: MemberReferenceExpression { MemberName: "GetResult", TypeArguments.Count: 0 } read }
                || !Id(read.Target, awaiter) || awaitedType is not null && !MatchesResolved(value, awaitedType))
                return "await-pairing:getresult";

            var before = fresh[..^2];
            var after = core.Skip(2).ToArray();
            if (before.Concat(after).Any(s => s is not (ExpressionStatement or VariableDeclarationStatement)))
                return "completion:partial";
            if (nodes.OfType<Expression>().Count(e => Field(e, info.Awaiter)) != 3) return "await-pairing:awaiter-escapes";
            if (nodes.OfType<Expression>().Count(e => Field(e, info.Builder)) != 3) return "completion:extra-builder-call";
            if (nodes.Any(IsResidue)) return "plumbing-residue";

            foreach (var statement in declarations)
                if (statement.Variables.Single().Name != awaiter) Output.Add(statement.Detach());
            foreach (var statement in before) Output.Add(statement.Detach());
            value.ReplaceWith(new UnaryOperatorExpression(UnaryOperatorType.Await, get.Target.Detach()));
            Output.Add(consumed.Detach());
            foreach (var statement in after) Output.Add(statement.Detach());
            Output.Add(result.Length == 0 ? new ReturnStatement() : new ReturnStatement(result[0].Detach()));
            return RewriteLocals(awaiter, before, consumed);
        }

        private bool ReadDeclarations(IEnumerable<Statement> statements)
        {
            foreach (var s in statements)
            {
                if (s is not VariableDeclarationStatement { Variables.Count: 1 } d) return false;
                var v = d.Variables.Single();
                if (Field(v.Initializer, info.State) && alias is null && (d.Type is PrimitiveType { Keyword: "int" } || IsVar(d.Type)))
                    alias = v.Name;
                else if (!IsVar(d.Type) && (v.Initializer is null || v.Initializer is DefaultValueExpression def
                    && (def.Type is null || SameType(def.Type, d.Type)))) declarations.Add(d);
                else return false;
            }
            return true;
        }

        // Iterator dispatch uses 0 as entry. Here 0 is exclusively the resume arm.
        private bool Dispatch(Statement s, out Statement[] fresh, out Statement[] resume)
        {
            fresh = resume = [];
            bool State(Expression? e) => alias is null ? Field(e, info.State) : Id(e, alias);
            if (s is IfElseStatement { Condition: BinaryOperatorExpression
                    { Operator: BinaryOperatorType.Equality or BinaryOperatorType.InEquality } b,
                    TrueStatement: BlockStatement t, FalseStatement: BlockStatement f }
                && (State(b.Left) && Literal(b.Right, 0) || State(b.Right) && Literal(b.Left, 0)))
            {
                (fresh, resume) = b.Operator == BinaryOperatorType.Equality
                    ? (f.Statements.ToArray(), t.Statements.ToArray()) : (t.Statements.ToArray(), f.Statements.ToArray());
                return true;
            }
            if (s is not SwitchStatement { SwitchSections.Count: 2 } sw || !State(sw.Expression)) return false;
            foreach (var part in sw.SwitchSections)
            {
                if (part.CaseLabels.Count != 1 || part.Statements.LastOrDefault() is not BreakStatement) return false;
                var arm = part.Statements.SkipLast(1).ToArray();
                if (part.CaseLabels.Single().Expression is not { } label) fresh = arm;
                else if (Literal(label, 0)) resume = arm;
                else return false;
            }
            return fresh.Length > 0 && resume.Length > 0;
        }

        private static bool LocalWrite(Statement s, out string name, out Expression? value)
        {
            if (s is VariableDeclarationStatement { Variables.Count: 1 } d)
            {
                var v = d.Variables.Single();
                name = v.Name;
                value = v.Initializer;
                return true;
            }
            if (Store(s) is { Left: IdentifierExpression id, Right: var rhs })
            {
                name = id.Identifier;
                value = rhs;
                return true;
            }
            name = "";
            value = null;
            return false;
        }

        private bool LocalType(string name, AstType expected) =>
            !info.Fields.ContainsKey(name) && name != alias
            && body.Descendants.OfType<VariableDeclarationStatement>().Where(d => d.Variables.Any(v => v.Name == name))
                .ToArray() is [var local] && (SameType(local.Type, expected) || IsVar(local.Type));

        private static bool MatchesResolved(Expression e, AstType expected) =>
            e.Annotation<ResolveResult>()?.Type is not { } resolved
            || SameType(new TypeSystemAstBuilder { AlwaysUseGlobal = true }.ConvertType(resolved), expected)
            || expected.Annotation<TypeResolveResult>()?.Type.Equals(resolved) == true;

        private AstType? DeclaredType(Expression e)
        {
            foreach (var field in info.Fields)
                if (Field(e, field.Key)) return field.Value;
            return e is IdentifierExpression id
                ? body.Descendants.OfType<VariableDeclarationStatement>()
                    .FirstOrDefault(d => d.Variables.Any(v => v.Name == id.Identifier))?.Type
                : null;
        }

        private bool TaskReceiver(Expression e)
        {
            if (e is InvocationExpression { Target: MemberReferenceExpression { MemberName: "ConfigureAwait" } }) return false;
            if (info.Kind == BuilderKind.Custom) return true;
            var args = Arguments(info.AwaiterType);
            if (e.Annotation<ResolveResult>()?.Type is { } resolved)
                return resolved.FullName == TaskName && resolved.TypeArguments.Count == args.Length
                    && (args.Length == 0 || args[0].Annotation<TypeResolveResult>()?.Type.Equals(resolved.TypeArguments[0])
                        == true || SameType(new TypeSystemAstBuilder().ConvertType(resolved.TypeArguments[0]), args[0]));
            var type = DeclaredType(e);
            if (e is InvocationExpression call && factory.Parent is TypeDeclaration outer)
            {
                var name = call.Target switch
                {
                    IdentifierExpression method => method.Identifier,
                    MemberReferenceExpression method when info.OuterThis is { } self && Field(method.Target, self) => method.MemberName,
                    _ => null,
                };
                if (outer.Members.OfType<MethodDeclaration>().Where(m => m.Name == name && m.Parameters.Count == call.Arguments.Count)
                    .ToArray() is [var producer] && (call.Target is MemberReferenceExpression || producer.Modifiers.HasFlag(Modifiers.Static)))
                    type = producer.ReturnType;
            }
            return type is not null && IsBcl(type, TaskName, args.Length)
                && (args.Length == 0 || SameType(Arguments(type)[0], args[0]));
        }

        private static bool IsResidue(AstNode node) => node switch
        {
            SimpleType s => s.Identifier == "NativeIntrinsics",
            MemberType m => m.MemberName == "NativeIntrinsics",
            IdentifierExpression id => id.Identifier is "NativeIntrinsics" or "Stmt" or "Asm" or "CallNative" or "Reinterpret" or "__ldftn",
            MemberReferenceExpression m => m.MemberName is "NativeIntrinsics" or "Stmt" or "Asm" or "CallNative" or "Reinterpret",
            _ => false,
        };

        private string? RewriteLocals(string awaiter, Statement[] before, Statement consumed)
        {
            var names = factory.Parameters.Select(p => p.Name).ToHashSet(StringComparer.Ordinal);
            foreach (var v in Output.Descendants.OfType<VariableInitializer>())
                if (!names.Add(v.Name) || info.Fields.ContainsKey(v.Name) || v.Name == alias) return "plumbing-residue";
            if (Output.Descendants.OfType<IdentifierExpression>().Any(id => id.Identifier == awaiter))
                return "await-pairing:awaiter-escapes";
            if (Output.Descendants.OfType<IdentifierExpression>().Any(id => id.Identifier == alias || id.Identifier == info.Type.Name)
                || Output.Descendants.OfType<AstType>().Any(info.MachineType)
                || Output.Descendants.Any(n => n is BaseReferenceExpression or DeclarationExpression or OutVarDeclarationExpression))
                return "plumbing-residue";

            // A stack local written only on the initial path does not survive
            // suspension. Only field-backed values can be carried across await.
            var initial = before.SelectMany(s => s.Descendants).OfType<VariableInitializer>().Select(v => v.Name)
                .Concat(before.SelectMany(s => s.Descendants).OfType<IdentifierExpression>().Select(id => id.Identifier))
                .Where(names.Contains).ToHashSet(StringComparer.Ordinal);
            if (Output.Statements.SkipWhile(s => s != consumed).Skip(1).SelectMany(s => s.Descendants)
                .OfType<IdentifierExpression>().Any(id => initial.Contains(id.Identifier))) return "plumbing-residue";

            // Reserve unqualified member names too, so a generated declaration
            // cannot capture an existing method or field reference.
            names.UnionWith(Output.Descendants.OfType<IdentifierExpression>().Select(id => id.Identifier));
            var mapped = new Dictionary<string, string>(info.Copies);
            var outerRefs = new List<Expression>();
            var locals = new List<VariableDeclarationStatement>();
            foreach (var statement in Output.Statements)
            {
                var write = Store(statement)?.Left;
                foreach (var e in statement.Descendants.OfType<Expression>().ToArray())
                {
                    var field = e switch
                    {
                        IdentifierExpression id => id.Identifier,
                        MemberReferenceExpression { Target: ThisReferenceExpression } m => m.MemberName,
                        _ => null,
                    };
                    if (field is null || !info.Fields.ContainsKey(field)) continue;
                    if (field == info.OuterThis)
                    {
                        if (e.Parent is DirectionExpression || e.Parent is AssignmentExpression a && a.Left == e
                            || e.Parent is UnaryOperatorExpression { Operator: UnaryOperatorType.Increment or UnaryOperatorType.Decrement
                                or UnaryOperatorType.PostIncrement or UnaryOperatorType.PostDecrement }) return "plumbing-residue";
                        outerRefs.Add(e);
                        continue;
                    }
                    if (!mapped.TryGetValue(field, out var name))
                    {
                        if (!info.HoistedLocals.TryGetValue(field, out var local)) return "plumbing-residue";
                        if (e != write || Store(statement)!.Right.DescendantsAndSelf.OfType<Expression>().Any(x => Field(x, field)))
                            return "hoisted-read-before-store";
                        name = local.Name;
                        for (var i = 2; !names.Add(name); i++) name = local.Name + i;
                        mapped.Add(field, name);
                        locals.Add(new VariableDeclarationStatement(local.Type.Clone(), name));
                    }
                    e.ReplaceWith(new IdentifierExpression(name));
                }
            }
            foreach (var reference in outerRefs) reference.ReplaceWith(new ThisReferenceExpression());
            foreach (var local in locals) Output.Statements.InsertBefore(Output.Statements.First(), local);
            if (Output.Descendants.OfType<ThisReferenceExpression>().Count() != outerRefs.Count
                || Output.Descendants.OfType<Identifier>().Any(id => id.Name is "<>1__state" or "__1__state"
                    or "<>4__this" or "__4__this" or "<>t__builder" or "__t__builder"
                    || id.Name.StartsWith("<>u__", StringComparison.Ordinal) || id.Name.StartsWith("__u__", StringComparison.Ordinal))
                || CoroutineTransform.IteratorRefUnsafeShape(factory, Output) is not null)
                return "plumbing-residue";
            return Output.Descendants.OfType<UnaryOperatorExpression>().Count(u => u.Operator == UnaryOperatorType.Await) == 1
                ? null : "no-await-recovered";
        }
    }
}
