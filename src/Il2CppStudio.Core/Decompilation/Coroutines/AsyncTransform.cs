using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Decompilation.Transforms;
using Il2CppStudio.Core.Diagnostics;
using static Il2CppStudio.Core.Decompilation.Coroutines.AsyncStateMachineInfo;

namespace Il2CppStudio.Core.Decompilation.Coroutines;

/// <summary>Rebuilds sequential, call-shaped awaits. All destructive matching is on a private copy.</summary>
public static partial class AsyncTransform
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

    internal static bool Literal(Expression? expression, int value) =>
        expression is PrimitiveExpression { Value: int i } && i == value
        || value < 0 && expression is UnaryOperatorExpression { Operator: UnaryOperatorType.Minus,
            Expression: PrimitiveExpression { Value: int n } } && n == -value;

    private static AssignmentExpression? Store(Statement statement) =>
        statement is ExpressionStatement { Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign } a } ? a : null;

    private static bool IsVar(AstType type) => type is SimpleType { Identifier: "var", TypeArguments.Count: 0 };

    private static bool MatchesResolved(Expression e, AstType expected) =>
        e.Annotation<ResolveResult>()?.Type is not { } resolved
        || SameType(new TypeSystemAstBuilder { AlwaysUseGlobal = true }.ConvertType(resolved), expected)
        || expected.Annotation<TypeResolveResult>()?.Type.Equals(resolved) == true;

    // Walk in execution order. A value copy advances the chain to a new receiver.
    // Only a writable ref binding can add a second name for the same storage.
    private sealed partial class FactoryProof(AsyncStateMachineInfo info, MethodDeclaration factory)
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

        private const string CopyMismatch = "factory-parameter-copy-mismatch:";
        private readonly Dictionary<string, (ParameterDeclaration Parameter, int Index)> parameters = new(StringComparer.Ordinal);
        private bool renamed;
        private int copyIndex;

        private string? CheckParameters(TypeDeclaration outer)
        {
            var ordered = factory.Parameters.ToArray();
            for (var i = 0; i < ordered.Length; i++)
            {
                var p = ordered[i];
                if (string.IsNullOrEmpty(p.Name) || !names.Add(p.Name)) return CopyMismatch + "parameter-name";
                parameters.Add(p.Name, (p, i));
            }
            if (CheckCapture(outer) is { } failure) return failure;
            if (ordered.Length != info.Copies.Count)
            {
                if (ShapeCounters.Enabled) CountMismatch(ordered.Length);
                return CopyMismatch + "count";
            }
            if (info.Copies.Values.Distinct(StringComparer.Ordinal).Count() != ordered.Length)
                return CopyMismatch + "duplicate-field";

            // Name matches permit permuted stores. If a name was lost, insist
            // on the same order in the signature, field list AND direct stores.
            // An existing name is positive evidence and must never be remapped.
            renamed = !names.SetEquals(info.Copies.Values);
            var index = 0;
            foreach (var field in info.Type.Members.OfType<FieldDeclaration>().SelectMany(d => d.Variables))
            {
                if (!info.Copies.TryGetValue(field.Name, out var name)) continue;
                if (renamed)
                {
                    var expected = ordered[index++].Name!;
                    if (names.Contains(name) && name != expected) return CopyMismatch + "order";
                    if (name.Length == 0 || name.StartsWith("<>", StringComparison.Ordinal)) return CopyMismatch + "field-name";
                    info.Copies[field.Name] = name = expected;
                }
                if (parameters[name].Parameter.Type is not { } type || !SameType(type, info.Fields[field.Name]))
                    return CopyMismatch + "type";
            }
            return null;
        }

        private string? Copy(string field, string name, Expression source)
        {
            if (written.Contains(field)) return "factory-copy-store";
            if (renamed && copyIndex++ != parameters[name].Index) return CopyMismatch + "order";
            if (Source(source) is not { Parameter: var origin } || origin != name)
                return renamed || Id(source, name) ? CopyMismatch + "identity" : "factory-copy-store";
            if (!Id(source, name)) variants.Add("parameter-alias");
            return null;
        }

        internal string? Check(TypeDeclaration outer)
        {
            if (factory.Body is null || factory.TypeParameters.Count != 0 || factory.Modifiers.HasFlag(Modifiers.Async)
                || factory.Ancestors.OfType<TypeDeclaration>().Any(t => t.Modifiers.HasFlag(Modifiers.Unsafe))
                || factory.Parameters.Any(p => p.ParameterModifier != ReferenceKind.None)) return "factory-signature";
            if (CheckParameters(outer) is { } mismatch) return mismatch;

            var last = factory.Body.Statements.LastOrDefault() as ReturnStatement;
            foreach (var statement in factory.Body.Statements)
            {
                if (statement == last) break;
                if (TaskTemporary(statement, last?.Expression)) continue;
                if (Inert(statement, outer))
                {
                    inert = true;
                    continue;
                }
                if (started != Slot.None) return Extra(statement);
                var failure = statement switch
                {
                    VariableDeclarationStatement { Variables.Count: 1, Modifiers: Modifiers.None } declaration =>
                        Declare(declaration.Type, declaration.Variables.Single()),
                    ExpressionStatement { Expression: InvocationExpression
                        { Target: MemberReferenceExpression { MemberName: "Start" } start } call } => Start(start, call),
                    ExpressionStatement { Expression: InvocationExpression
                        { Target: MemberReferenceExpression { MemberName: "CallNative" } } native } => NativeStart(native),
                    _ when Store(statement) is { } assignment => Write(assignment.Left, assignment.Right),
                    _ => "factory-extra-statement",
                };
                if (failure is not null) return failure == "factory-extra-statement" ? Extra(statement) : failure;
            }
            if (machine.Count == 0) return "factory-machine-allocation";
            if (started == Slot.None) return "factory-start-call";
            var validReturn = info.Kind switch
            {
                BuilderKind.Void => last?.Expression is null,
                _ when taskSlot is not null => !unassigned.Contains(taskSlot) && Id(last?.Expression, taskSlot),
                _ => TaskRead(last?.Expression),
            };
            if (!validReturn) return "factory-task-return";

            if (ShapeCounters.Enabled)
            {
                var proven = unsafeAs ? "unsafe-as" : machineRef ? "machine-ref" : taskSlot is not null ? "task-local"
                    : inert && shape == "field" ? "inert" : shape;
                ShapeCounters.Hit("async:factory:proven:" + proven);
                foreach (var variant in variants) ShapeCounters.Hit("async:factory:variant:" + variant);
                if (renamed) ShapeCounters.Hit("async:factory:copies:renamed");
            }
            return null;
        }

        private string Extra(Statement statement)
        {
            // Names here classify diagnostics only. A class initializer may
            // throw or run user code and is never removed on the strength of a name.
            var kind = statement switch
            {
                IfElseStatement or ExpressionStatement { Expression: InvocationExpression }
                    when statement.Descendants.OfType<InvocationExpression>().Any(call => call.Target is
                        MemberReferenceExpression { MemberName: "RunClassConstructor" or "ClassInit" or "il2cpp_runtime_class_init" }
                        or IdentifierExpression { Identifier: "RunClassConstructor" or "ClassInit" or "il2cpp_runtime_class_init" })
                    => "class-init",
                IfElseStatement => "guard",
                VariableDeclarationStatement => "local-declaration",
                ExpressionStatement { Expression: AssignmentExpression { Left: IdentifierExpression { Identifier: "_" } } } => "discard",
                ExpressionStatement { Expression: AssignmentExpression } => "store",
                ExpressionStatement { Expression: InvocationExpression } => "call",
                TryCatchStatement => "try",
                ReturnStatement => "return",
                _ => "other",
            };
            if (ShapeCounters.Enabled && kind is "local-declaration" or "store" or "discard")
                CountExtra(statement, kind);
            if (ShapeCounters.Enabled && kind == "call" && statement is ExpressionStatement { Expression: InvocationExpression call })
                CountCall(call);
            return "factory-extra-statement:" + kind;
        }

        private string? unallocated, taskSlot;
        private readonly Dictionary<string, AstType> scratch = new(StringComparer.Ordinal);
        private readonly HashSet<string> unassigned = new(StringComparer.Ordinal);

        private bool Inert(Statement s, TypeDeclaration outer)
        {
            static bool Empty(Statement? arm) => arm is null or EmptyStatement or BlockStatement { Statements.Count: 0 };
            if (s is EmptyStatement) return true;
            if (s is IfElseStatement guard && Empty(guard.TrueStatement) && Empty(guard.FalseStatement))
            {
                var condition = guard.Condition;
                if (condition is UnaryOperatorExpression { Operator: UnaryOperatorType.Not } negated) condition = negated.Expression;
                return SimpleValue(condition, new PrimitiveType("bool"), out _);
            }
            if (s is VariableDeclarationStatement { Variables.Count: 1, Modifiers: Modifiers.None } declaration)
                return Scratch(declaration.Type, declaration.Variables.Single());
            if (Store(s) is not { Left: IdentifierExpression { TypeArguments.Count: 0 } id } store) return false;
            if (scratch.TryGetValue(id.Identifier, out var slot) && Local(id, slot)
                && SimpleValue(store.Right, slot, out var source))
            {
                Remember(id.Identifier, source);
                return true;
            }
            return id.Identifier == "_" && CompileFixups.IsDiscard(id) && !names.Contains("_")
                && !outer.Members.Any(m => m.Name == "_") && InertDiscard(store.Right);
        }

        private bool TaskRead(Expression? value) => value is MemberReferenceExpression { MemberName: "Task", TypeArguments.Count: 0 } task
            && Receiver(task.Target) == started;

        private bool TaskTemporary(Statement statement, Expression? returned)
        {
            if (info.Kind is not (BuilderKind.Task or BuilderKind.TaskGeneric)
                || returned is not IdentifierExpression { TypeArguments.Count: 0 } id || id.GetSymbol() is IMember)
                return false;
            if (statement is VariableDeclarationStatement { Variables.Count: 1, Modifiers: Modifiers.None } d
                && d.Variables.Single() is { } local && local.Name == id.Identifier)
            {
                if (started == Slot.None)
                {
                    if (local.Initializer is not null || !SameType(d.Type, factory.ReturnType)) return false;
                }
                else if (!IsVar(d.Type) && !SameType(d.Type, factory.ReturnType) || !TaskRead(local.Initializer))
                    return false;
                if (!names.Add(local.Name)) return false;
                taskSlot = local.Name;
                if (started == Slot.None) unassigned.Add(local.Name);
                return true;
            }
            if (started == Slot.None || taskSlot is null || !unassigned.Contains(taskSlot)
                || Store(statement) is not { } store || !Id(store.Left, taskSlot) || store.Left.GetSymbol() is IMember
                || !TaskRead(store.Right)) return false;
            unassigned.Remove(taskSlot);
            return true;
        }

        private bool Known(Expression e, HashSet<string> values) =>
            e is IdentifierExpression { TypeArguments.Count: 0 } id && values.Contains(id.Identifier)
                && id.GetSymbol() is not IMember && (!bindings.TryGetValue(id.Identifier, out var binding)
                    || id.GetSymbol() is not IParameter && ReferenceEquals(binding, id.GetILVariable()));

        private bool MachineField(Expression e, out string name)
        {
            name = "";
            if (e is not MemberReferenceExpression { TypeArguments.Count: 0 } member
                || !Known(member.Target, machine) || !info.Fields.ContainsKey(member.MemberName)
                || !StorageIdentity(info, member, member.MemberName)) return false;
            name = member.MemberName;
            return true;
        }

        private bool InertDiscard(Expression value)
        {
            if (value is PrimitiveExpression or NullReferenceExpression or ThisReferenceExpression or DefaultValueExpression) return true;
            if (value is DirectionExpression { FieldDirection: FieldDirection.Ref } reference) value = reference.Expression;
            return Known(value, names) && !Known(value, pending) && !Known(value, unassigned)
                || started == Slot.None && MachineField(value, out _);
        }

        private bool BuilderOwner(IType type) => info.BuilderType.Annotation<TypeResolveResult>() is { } resolved
            ? resolved.Type.Equals(type) : SameType(new TypeSystemAstBuilder().ConvertType(type), info.BuilderType);

        private bool Create(Expression e)
        {
            bool Valid(ISymbol? symbol) => symbol is null || symbol is IMethod { IsStatic: true, Name: "Create",
                TypeParameters.Count: 0, Parameters.Count: 0, DeclaringType: { } owner } method
                && BuilderOwner(owner) && owner.Equals(method.ReturnType);
            return e is InvocationExpression { Arguments.Count: 0, Target: MemberReferenceExpression
                { MemberName: "Create", TypeArguments.Count: 0, Target: TypeReferenceExpression t } member }
                && SameType(t.Type, info.BuilderType) && Valid(e.GetSymbol()) && Valid(member.GetSymbol());
        }

        private static bool Default(Expression e, AstType type) =>
            e is DefaultValueExpression value && (value.Type is null || SameType(value.Type, type));

        private string? Declare(AstType type, VariableInitializer local)
        {
            var value = local.Initializer;
            bindings.TryAdd(local.Name, local.GetILVariable());
            if (value is not null && info.Allocation(value))
            {
                // Only a struct zero-init is inert when Create precedes allocation.
                if (machine.Count != 0 || unallocated is not null || !info.MachineType(type) && !IsVar(type) || !names.Add(local.Name)
                    || current != Slot.None && value is not DefaultValueExpression) return "factory-machine-allocation";
                machine.Add(local.Name);
                return null;
            }
            if (info.MachineType(type))
            {
                if (value is not null || machine.Count != 0 || unallocated is not null || !names.Add(local.Name))
                    return "factory-machine-allocation";
                unallocated = local.Name;
                unassigned.Add(local.Name);
                return null;
            }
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
            if (type is not ComposedType && !SameType(type, info.BuilderType) && (value is null
                || !Create(value) && Storage(value) == Slot.None && !Default(value, info.BuilderType)
                    && value is not InvocationExpression { Target: MemberReferenceExpression { MemberName: "As" } }))
                return "factory-extra-statement";
            if (!IsVar(type) && !SameType(type, info.BuilderType) || !names.Add(local.Name)) return "factory-builder-local";
            if (value is null || Default(value, info.BuilderType))
            {
                if (IsVar(type) && value is not DefaultValueExpression { Type: not null }) return "factory-builder-local";
                pending.Add(local.Name);
                if (value is not null) zeroBuilders.Add(local.Name);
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
                if (id.Identifier == unallocated)
                {
                    if (!info.Allocation(right) || current != Slot.None && right is not DefaultValueExpression)
                        return "factory-machine-allocation";
                    machine.Add(id.Identifier);
                    unassigned.Remove(id.Identifier);
                    unallocated = null;
                    if (shape == "field") shape = "split-machine";
                    return null;
                }
                if (pending.Remove(id.Identifier)) return Bind(id.Identifier, right, byRef: false);
                return Known(left, receivers) ? "factory-builder-local" : "factory-extra-statement";
            }
            if (!MachineField(left, out var field))
            {
                if (ClearRunner(left, right)) return null;
                if (info.OuterThis is not { } capture || !OuterStorage(left, capture)) return "factory-extra-statement";
                field = capture;
            }
            if (info.HoistedLocals.ContainsKey(field))
            {
                if (written.Contains(field) || Initializer(right, info.Fields[field]) is not { } init)
                    return "factory-extra-statement";
                info.Initializers.Add(field, init);
                variants.Add(init is DefaultValueExpression ? "hoisted-default" : "hoisted-literal");
            }
            else if (info.Awaiters.Contains(field) && Default(right, info.Fields[field]))
            {
                variants.Add("awaiter-clear");
                inert = true;
                return null;
            }
            // The machine is fresh. A default is redundant only before the first real write.
            else if (!written.Contains(field) && (Default(right, info.Fields[field])
                || field == info.State && info.StateNumber(right) == 0))
            {
                inert = true;
                return null;
            }
            else if (field == info.Builder)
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
                if (info.StateNumber(right) != -1) return "factory-state-store";
                if (written.Contains(field)) variants.Add("duplicate-state");
            }
            else if (field == info.OuterThis)
            {
                if (written.Contains(field) || Source(right) is not { Parameter: null }) return "factory-copy-store";
                if (right is not ThisReferenceExpression) variants.Add("outer-alias");
            }
            else if (!info.Copies.TryGetValue(field, out var copy)) return "factory-extra-statement";
            else if (Copy(field, copy, right) is { } mismatch) return mismatch;
            written.Add(field);
            return null;
        }

        private string? StartRequirements()
        {
            if (machine.Count == 0) return "factory-machine-allocation";
            if (pending.Count != 0) return "factory-builder-local";
            if (!written.Contains(info.Builder)) return "factory-builder-store";
            if (!written.Contains(info.State)) return "factory-state-store";
            if (info.OuterThis is { } capture && !written.Contains(capture) || !written.IsSupersetOf(info.Copies.Keys))
                return "factory-copy-store";
            return null;
        }

        private bool StartMethod(ISymbol? symbol)
        {
            if (symbol is not IMethod { IsStatic: false, Name: "Start", TypeParameters.Count: 1,
                ReturnType.Kind: TypeKind.Void, DeclaringType: { } owner,
                Parameters: [{ ReferenceKind: ReferenceKind.Ref, Type: ByReferenceType parameter }] } method
                || !BuilderOwner(owner)) return false;
            return parameter.ElementType.Equals(method.TypeParameters[0])
                || parameter.ElementType is ITypeParameter tp && tp.Name == method.TypeParameters[0].Name
                    && tp.Owner is IMethod ownerMethod && ownerMethod.Name == method.Name
                    && ownerMethod.DeclaringType?.FullName == owner.FullName
                || info.Type.GetSymbol() is ITypeDefinition machineType && parameter.ElementType.Equals(machineType);
        }

        private string? Start(MemberReferenceExpression start, InvocationExpression call)
        {
            if (StartRequirements() is { } error) return error;
            if (call.Arguments.Count != 1 || call.Arguments.Single() is not DirectionExpression { FieldDirection: FieldDirection.Ref } arg
                || !Known(arg.Expression, machine)
                || start.TypeArguments.Count != 0 && (start.TypeArguments.Count != 1 || !info.MachineType(start.TypeArguments.Single())))
                return "factory-start-arg";
            if (call.GetSymbol() is { } method && !StartMethod(method)
                || start.GetSymbol() is { } symbol && !StartMethod(symbol)) return "factory-start-method";
            return SelectReceiver(Receiver(start.Target));
        }

        private string? SelectReceiver(Slot receiver)
        {
            started = receiver;
            if (started == Slot.None) return "factory-start-receiver";
            if (started == Slot.Field && current == Slot.Local) shape = "stored-field";
            return null;
        }

        private string? NativeStart(InvocationExpression call)
        {
            if (!NativeSlots(call, out var slots) || MethodToken(slots[3], info.BuilderType) is not { } token
                || !token.StartsWith("Start<", StringComparison.Ordinal)) return "factory-extra-statement";
            var path = string.Join(".", info.Type.Ancestors.OfType<TypeDeclaration>().Reverse()
                .Select(t => t.Name).Append(info.Type.Name));
            if (token != "Start<" + path + ">") return "factory-start-native:machine";
            if (StartRequirements() is { } error) return error;
            if (info.BuilderType.Annotation<TypeResolveResult>()?.Type is not { Kind: TypeKind.Struct } builder
                || builder.GetMethods(m => m.Name == "Start").Take(2).ToArray() is not [var method]
                || !StartMethod(method)) return "factory-start-native:signature";
            if (!Zero(slots[4]) || !NativeOperand(slots[1], out var receiver)
                || !NativeOperand(slots[2], out var argument) || !Known(argument, machine)) return "factory-start-native:operands";

            var slot = Receiver(receiver);
            if (slot == Slot.None && receiver.GetSymbol() is IField field
                && OffsetZeroStorage(info.BuilderType, e => Storage(e) != Slot.None, ref receiver, field.ReturnType))
            {
                slot = Storage(receiver);
                variants.Add("native-start-interior");
            }
            if (SelectReceiver(slot) is { } failure) return failure;
            variants.Add("native-start");
            return null;
        }

        private void CountCall(InvocationExpression call)
        {
            var method = call.GetSymbol() ?? call.Target.GetSymbol();
            var name = call.Target switch
            {
                MemberReferenceExpression member => member.MemberName,
                IdentifierExpression id => id.Identifier,
                _ => null,
            };
            var shape = name switch
            {
                "CallNative" when !NativeSlots(call, out _) => "native-unbound",
                "CallNative" when call.Arguments.Skip(1).Any(a => MethodToken(a, info.BuilderType) is not null) => "native-builder",
                "CallNative" when call.Arguments.Skip(1).Any(a => Intrinsic(a, "Asm", out _)) => "native-other",
                "CallNative" => "native-no-marker",
                "AwaitOnCompleted" or "AwaitUnsafeOnCompleted" or "Start" or "Create" or "SetStateMachine"
                    or "SetResult" or "SetException" or "MoveNext" => name,
                _ => "other",
            };
            var owner = method is IMethod { DeclaringType: { } type }
                ? BuilderOwner(type) ? "builder" : "other" : "unbound";
            ShapeCounters.Hit("async:factory:extra:call:callee:" + shape);
            ShapeCounters.Hit("async:factory:extra:call:owner:" + owner);
            if (started != Slot.None) ShapeCounters.Hit("async:factory:extra:call:after-start");
        }

        private Slot Storage(Expression e) => Known(e, receivers) ? current
            : fieldReady && MachineField(e, out var field) && field == info.Builder ? Slot.Field : Slot.None;

        private Slot Receiver(Expression value)
        {
            var direct = Storage(value);
            if (direct != Slot.None) return direct;
            if (!Reinterpret(value, info.BuilderType, e => Storage(e) != Slot.None, out var root)) return Slot.None;
            unsafeAs = true;
            return Storage(root);
        }
    }

    internal static bool RuntimeUnsafe(InvocationExpression call, MemberReferenceExpression cast)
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

    private sealed partial class AwaitPairing(AsyncStateMachineInfo info, MethodDeclaration factory)
    {
        internal BlockStatement Output { get; } = new();
        private readonly BlockStatement body = (BlockStatement)info.MoveNext.Body!.Clone();
        private readonly List<VariableDeclarationStatement> declarations = [];
        private readonly Dictionary<string, AstType> localTypes = new(StringComparer.Ordinal);
        private readonly HashSet<string> entryLocals = new(StringComparer.Ordinal);
        private string? alias;

        internal string? Rewrite()
        {
            var unprotected = !body.Descendants.OfType<TryCatchStatement>().Any();
            var missing = unprotected ? MissingFailure() : null;
            var failure = Recover(unprotected);
            // A successful dry run proves the result path, never the missing
            // exception path. Only a protected body can publish Output.
            if (ShapeCounters.Enabled)
            {
                var category = info.Kind == BuilderKind.Custom ? "custom" : "bcl";
                var scope = unprotected ? "no-catch" : "protected";
                ShapeCounters.Hit($"async:result:{category}:{scope}:" + (failure is null
                    ? "proven:" + resultShape : "declined:" + failure));
            }
            if (missing is null) return failure;
            if (missing == "completion:custom:unproven-leg:multiple-results" && failure is not null)
                return "completion:custom:" + failure;
            if (failure is null && info.Kind == BuilderKind.Custom)
                return "completion:custom:unproven-absence:await";
            return missing;
        }

        private string? Recover(bool unprotected)
        {
            if (NormalizeReentry() is { } conflict) return conflict;
            var nodes = body.Descendants.ToArray();
            foreach (var d in nodes.OfType<VariableDeclarationStatement>())
                foreach (var v in d.Variables)
                    if (info.Fields.ContainsKey(v.Name) || !localTypes.TryAdd(v.Name, d.Type)
                        || !localBindings.TryAdd(v.Name, v)) return "machine-shape";
            if (nodes.Any(n => n is LambdaExpression or AnonymousMethodExpression or LocalFunctionDeclarationStatement
                or UnaryOperatorExpression { Operator: UnaryOperatorType.Await })) return "machine-shape";
            FoldTerminalConstant();
            var stateWrites = nodes.OfType<AssignmentExpression>().Where(a => Field(a.Left, info.State)).ToArray();
            if (stateWrites.Any(a => a.Operator != AssignmentOperatorType.Assign || info.StateNumber(a.Right) is not >= -2))
                return "dispatch";

            if (Completion(unprotected, out var core, out var result) is { } completionError) return completionError;
            var leading = core.TakeWhile(s => s is VariableDeclarationStatement).ToArray();
            if (!ReadDeclarations(leading)) return "dispatch";
            core.RemoveRange(0, leading.Length);
            var dispatch = new AsyncDispatch(IsStateRead, info.StateNumber);
            if (dispatch.Read(core) is { } dispatchError) return dispatchError;
            var count = dispatch.Resumes.Count;
            if (stateWrites.Length != 2 * count + (unprotected ? 1 : 2)) return "dispatch";
            var calls = nodes.OfType<InvocationExpression>().ToArray();
            int Calls(string name) => calls.Count(c => c.Target is MemberReferenceExpression m && m.MemberName == name);
            if (Calls("GetAwaiter") != count) return "await-pairing:getawaiter";
            if (nodes.OfType<MemberReferenceExpression>().Count(m => m.MemberName == "IsCompleted") != count)
                return "await-pairing:iscompleted";
            if (Calls("GetResult") != count) return "await-pairing:getresult";
            if (Calls("AwaitUnsafeOnCompleted") + Calls("AwaitOnCompleted") != count) return "await-pairing:slow-path";

            var fresh = dispatch.Fresh;
            var position = 0;
            var recovered = new List<Statement>();
            for (var state = 0; state < count; state++)
            {
                var resume = dispatch.Resumes[state];
                var join = fresh.IndexOf(resume.Join, position);
                if (join < position + 2) return "dispatch:nonsequential";
                for (; position < join - 2; position++) recovered.Add(fresh[position]);
                if (MatchAwait(state, fresh[join - 2], fresh[join - 1], resume) is { } errorLeg) return errorLeg;
                recovered.Add(resume.Join);
                position = join + 1;
            }
            for (; position < fresh.Count; position++) recovered.Add(fresh[position]);
            if (recovered.Any(s => s is not (ExpressionStatement or VariableDeclarationStatement))) return "completion:partial";
            if (cleanupLocal is not null && !awaiterLocals.Contains(cleanupLocal)) return "completion:finally-local";
            if (!spills.SetEquals(info.Awaiters)) return "awaiter-field:unused";
            var expressions = nodes.OfType<Expression>().ToArray();
            if (expressions.Count(e => e switch
                {
                    IdentifierExpression id => info.Awaiters.Contains(id.Identifier),
                    MemberReferenceExpression { Target: ThisReferenceExpression } m => info.Awaiters.Contains(m.MemberName),
                    _ => false,
                }) != 3 * count) return "await-pairing:awaiter-escapes";
            if (expressions.Count(e => Field(e, info.Builder)) != count + (unprotected ? 1 : 2)) return "completion:extra-builder-call";
            if (nodes.Any(n => IsResidue(n) && !nativePlumbing.Contains(n))) return "plumbing-residue";

            // Keep the original receiver attached until every site and the
            // entire source tree have passed the protocol and residue checks.
            foreach (var (read, receiver) in suspensions.Values)
                read.ReplaceWith(new UnaryOperatorExpression(UnaryOperatorType.Await, receiver.Detach()));
            foreach (var statement in declarations)
                if (!awaiterLocals.Contains(statement.Variables.Single().Name)) Output.Add(statement.Detach());
            foreach (var statement in recovered) Output.Add(statement.Detach());
            Output.Add(result.Length == 0 ? new ReturnStatement() : new ReturnStatement(result[0].Detach()));
            if (RewriteLocals() is { } localError) return localError;
            if (unprotected) return null;
            if (ShapeCounters.Enabled)
                foreach (var variant in completionVariants) ShapeCounters.Hit("async:completion:variant:" + variant);
            if (count > 1) ShapeCounters.Hit(count == 2 ? "async:multi-await:two" : "async:multi-await:three-or-more");
            return null;
        }

        private readonly HashSet<string> awaiterLocals = new(StringComparer.Ordinal);
        private readonly HashSet<string> spills = new(StringComparer.Ordinal);
        private readonly Dictionary<Statement, (Expression Read, Expression Receiver)> suspensions = [];

        private string? MatchAwait(int state, Statement acquisition, Statement gate, AsyncDispatch.Resume resume)
        {
            if (!LocalWrite(acquisition, out var awaiter, out var acquire)
                || acquire is not InvocationExpression { Arguments.Count: 0, Target: MemberReferenceExpression
                    { MemberName: "GetAwaiter", TypeArguments.Count: 0 } get }
                || acquisition is not VariableDeclarationStatement && !entryLocals.Contains(awaiter)) return "await-pairing:getawaiter";
            if (gate is not IfElseStatement { FalseStatement: null, TrueStatement: BlockStatement slow,
                Condition: UnaryOperatorExpression { Operator: UnaryOperatorType.Not,
                    Expression: MemberReferenceExpression { MemberName: "IsCompleted", TypeArguments.Count: 0 } test } }
                || !Id(test.Target, awaiter)) return "await-pairing:iscompleted";
            if (slow.Statements.ToArray() is not [var suspend, var save, ExpressionStatement
                    { Expression: InvocationExpression { Target: MemberReferenceExpression
                        { MemberName: "AwaitUnsafeOnCompleted" or "AwaitOnCompleted" } schedule } continuation },
                    ReturnStatement { Expression: null }]
                || Store(save) is not { } spill || !Id(spill.Right, awaiter)
                || continuation.Arguments.ToArray() is not [DirectionExpression { FieldDirection: FieldDirection.Ref } first,
                    DirectionExpression { FieldDirection: FieldDirection.Ref, Expression: ThisReferenceExpression }]
                || !Id(first.Expression, awaiter)) return "await-pairing:slow-path";
            if (!StateStore(suspend, state)) return "dispatch:nonsequential";
            if (!MachineField(schedule.Target, info.Builder)) return "await-pairing:builder-receiver";

            var field = spill.Left switch
            {
                IdentifierExpression { TypeArguments.Count: 0 } id => id.Identifier,
                MemberReferenceExpression { Target: ThisReferenceExpression, TypeArguments.Count: 0 } m => m.MemberName,
                _ => null,
            };
            if (field is null || !info.Awaiters.Contains(field) || !MachineField(spill.Left, field)) return "await-pairing:slow-path";
            var type = info.Fields[field];
            var arguments = Arguments(type);
            if (arguments.Length > 1 || info.Kind != BuilderKind.Custom && !IsBcl(type, Services + "TaskAwaiter", arguments.Length)
                || !TaskReceiver(get.Target, arguments) || !MatchesResolved(acquire, type) || !LocalType(awaiter, type, acquisition))
                return "await-pairing:getawaiter";
            if (schedule.TypeArguments.Count != 0 && (schedule.TypeArguments.Count != 2
                || !SameType(schedule.TypeArguments.First(), type) || !info.MachineType(schedule.TypeArguments.Last())))
                return "await-pairing:slow-path";
            if (resume.Steps is not [var load, var clear, var reset]
                || Store(load) is not { } restore || !Id(restore.Left, awaiter) || !MachineField(restore.Right, field)
                || Store(clear) is not { Right: DefaultValueExpression value } zero || !MachineField(zero.Left, field)
                || value.Type is not null && !SameType(value.Type, type)
                || !StateStore(reset, -1)) return "await-pairing:resume";

            var consumed = resume.Join;
            var read = (consumed as ExpressionStatement)?.Expression;
            var awaitedType = arguments.SingleOrDefault();
            if (Store(consumed) is { } store && info.HoistedLocals.Any(p => Field(store.Left, p.Key)))
            {
                if (awaitedType is null || DeclaredType(store.Left) is not { } destination || !SameType(destination, awaitedType))
                    return "await-pairing:getresult";
                read = store.Right;
            }
            else if (LocalWrite(consumed, out var destination, out var written))
            {
                if (awaitedType is null || !LocalType(destination, awaitedType, consumed)) return "await-pairing:getresult";
                read = written;
            }
            if (read is not InvocationExpression { Arguments.Count: 0,
                    Target: MemberReferenceExpression { MemberName: "GetResult", TypeArguments.Count: 0 } result }
                || !Id(result.Target, awaiter) || awaitedType is not null && !MatchesResolved(read, awaitedType))
                return "await-pairing:getresult";

            awaiterLocals.Add(awaiter);
            spills.Add(field);
            suspensions.Add(consumed, (read, get.Target));
            return null;
        }

        private bool IsStateRead(Expression? value) => alias is null
            ? value is not null && MachineField(value, info.State)
            : value is IdentifierExpression id && Id(id, alias) && LocalIdentity(id);

        private bool ReadDeclarations(IEnumerable<Statement> statements)
        {
            foreach (var s in statements)
            {
                if (s is not VariableDeclarationStatement { Variables.Count: 1 } d) return false;
                var v = d.Variables.Single();
                if (v.Initializer is { } init && MachineField(init, info.State) && alias is null
                    && (SameType(d.Type, info.Fields[info.State]) || IsVar(d.Type)))
                    alias = v.Name;
                else if (!IsVar(d.Type) && (v.Initializer is null || v.Initializer is DefaultValueExpression def
                    && (def.Type is null || SameType(def.Type, d.Type))))
                {
                    declarations.Add(d);
                    entryLocals.Add(v.Name);
                }
                else return false;
            }
            return true;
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
            if (Store(s) is { Left: IdentifierExpression { TypeArguments.Count: 0 } id, Right: var rhs }
                && id.GetSymbol() is not IMember)
            {
                name = id.Identifier;
                value = rhs;
                return true;
            }
            name = "";
            value = null;
            return false;
        }

        private bool LocalType(string name, AstType expected, Statement write) =>
            !info.Fields.ContainsKey(name) && name != alias && localTypes.TryGetValue(name, out var local)
            && (SameType(local, expected) || write is VariableDeclarationStatement && IsVar(local));

        private AstType? DeclaredType(Expression e)
        {
            foreach (var field in info.Fields)
                if (Field(e, field.Key)) return field.Value;
            return e is IdentifierExpression id ? localTypes.GetValueOrDefault(id.Identifier) : null;
        }

        private bool TaskReceiver(Expression e, AstType[] args)
        {
            if (e is InvocationExpression { Target: MemberReferenceExpression { MemberName: "ConfigureAwait" } }) return false;
            if (info.Kind == BuilderKind.Custom) return true;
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

        private static bool IntrinsicName(string name) => name is "NativeIntrinsics" or "Stmt" or "Asm"
            or "CallNative" or "Reinterpret" or "AsRef" or "AsPointer" or "__ldftn";

        private static bool IsResidue(AstNode node) => node switch
        {
            SimpleType s => s.Identifier == "NativeIntrinsics",
            MemberType m => m.MemberName == "NativeIntrinsics",
            IdentifierExpression id => IntrinsicName(id.Identifier),
            MemberReferenceExpression m => IntrinsicName(m.MemberName) || m.Target is null || NativeIntrinsicsAst.IsTarget(m.Target),
            _ => false,
        };

        // A MoveNext stack slot is fresh on every invocation. The receiver
        // reads the old slots before suspension. GetResult writes a new value
        // after it, including when a later await reuses a destination slot.
        private bool StackValuesSurvive()
        {
            var stack = Output.Descendants.OfType<VariableInitializer>().Select(v => v.Name).ToHashSet(StringComparer.Ordinal);
            var declared = new HashSet<string>(StringComparer.Ordinal);
            var assigned = new HashSet<string>(StringComparer.Ordinal);
            foreach (var statement in Output.Statements)
            {
                var write = Store(statement)?.Left as IdentifierExpression;
                foreach (var id in statement.Descendants.OfType<IdentifierExpression>())
                    if (id != write && stack.Contains(id.Identifier) && !assigned.Contains(id.Identifier)) return false;
                if (suspensions.ContainsKey(statement)) assigned.Clear();
                if (write is not null && stack.Contains(write.Identifier))
                {
                    if (!declared.Contains(write.Identifier)) return false;
                    assigned.Add(write.Identifier);
                }
                if (statement is VariableDeclarationStatement declaration)
                {
                    if (declaration.Variables.Count != 1 || declaration.Modifiers != Modifiers.None) return false;
                    var variable = declaration.Variables.Single();
                    declared.Add(variable.Name);
                    if (variable.Initializer is not null) assigned.Add(variable.Name);
                }
            }
            return true;
        }

        private string? RewriteLocals()
        {
            var names = factory.Parameters.Select(p => p.Name).ToHashSet(StringComparer.Ordinal);
            // A renamed copy must not capture an unrelated simple name from MoveNext.
            if (Output.Descendants.OfType<IdentifierExpression>().Any(id => names.Contains(id.Identifier)
                && !info.Copies.ContainsKey(id.Identifier))) return "plumbing-residue";
            foreach (var v in Output.Descendants.OfType<VariableInitializer>())
                if (!names.Add(v.Name) || info.Fields.ContainsKey(v.Name) || v.Name == alias || awaiterLocals.Contains(v.Name)) return "plumbing-residue";
            if (Output.Descendants.OfType<IdentifierExpression>().Any(id => awaiterLocals.Contains(id.Identifier)))
                return "await-pairing:awaiter-escapes";
            if (Output.Descendants.OfType<IdentifierExpression>().Any(id => id.Identifier == alias || id.Identifier == info.Type.Name)
                || Output.Descendants.OfType<AstType>().Any(info.MachineType)
                || Output.Descendants.Any(n => n is BaseReferenceExpression or DeclarationExpression or OutVarDeclarationExpression))
                return "plumbing-residue";

            if (!StackValuesSurvive()) return "plumbing-residue";

            // Reserve unqualified member names too, so a generated declaration
            // cannot capture an existing method or field reference.
            names.UnionWith(Output.Descendants.OfType<IdentifierExpression>().Select(id => id.Identifier));
            var mapped = new Dictionary<string, string>(info.Copies);
            var outerRefs = new List<Expression>();
            var locals = new List<VariableDeclarationStatement>();
            string AddLocal(string field, Expression? initializer)
            {
                var local = info.HoistedLocals[field];
                var stem = local.Name != "await" && Provenance.NameSanitizer.IsLegalIdentifier(local.Name) ? local.Name : "saved";
                var name = stem;
                for (var i = 2; !names.Add(name); i++) name = stem + i;
                mapped.Add(field, name);
                locals.Add(new VariableDeclarationStatement(local.Type.Clone(), name, initializer));
                return name;
            }
            foreach (var (field, initializer) in info.Initializers) AddLocal(field, initializer);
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
                        if (!info.HoistedLocals.ContainsKey(field)) return "plumbing-residue";
                        if (e != write || Store(statement)!.Right.DescendantsAndSelf.OfType<Expression>().Any(x => Field(x, field)))
                            return "hoisted-read-before-store";
                        name = AddLocal(field, null);
                    }
                    e.ReplaceWith(new IdentifierExpression(name));
                }
            }
            foreach (var reference in outerRefs) reference.ReplaceWith(new ThisReferenceExpression());
            foreach (var local in locals) Output.Statements.InsertBefore(Output.Statements.First(), local);
            if (Output.Descendants.Any(IsResidue)
                || Output.Descendants.OfType<ThisReferenceExpression>().Count() != outerRefs.Count
                || Output.Descendants.OfType<Identifier>().Any(id => id.Name is "<>1__state" or "__1__state"
                    or "<>4__this" or "__4__this" or "<>t__builder" or "__t__builder"
                    || id.Name.StartsWith("<>u__", StringComparison.Ordinal) || id.Name.StartsWith("__u__", StringComparison.Ordinal))
                || CoroutineTransform.IteratorRefUnsafeShape(factory, Output) is not null)
                return "plumbing-residue";
            return Output.Descendants.OfType<UnaryOperatorExpression>().Count(u => u.Operator == UnaryOperatorType.Await) == suspensions.Count
                ? null : "no-await-recovered";
        }
    }
}
