using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.CSharp.Syntax.PatternMatching;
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
    // The lift sometimes spills `this` to a local before the base call; the receiver is still the
    // base reference even though it no longer prints as one.
    private static bool IsBaseReceiver(Expression? target, Statement statement)
    {
        target = target is null ? null : Unwrap(target);
        if (target is BaseReferenceExpression) return true;
        if (target is ThisReferenceExpression) return statement.GetParent<ConstructorDeclaration>() is not null;
        if (target is IdentifierExpression id)
        {
            for (var s = statement.PrevSibling; s is not null; s = s.PrevSibling)
            {
                if (s is not VariableDeclarationStatement { Variables.Count: 1 } decl) continue;
                var v = decl.Variables.SingleNode();
                if (v.Name != id.Identifier) continue;
                return v.Initializer is ThisReferenceExpression or BaseReferenceExpression;
            }
        }
        return false;
    }


    internal static void CountCtorReceiver(string decision, InvocationExpression call)
    {
        if (!Diagnostics.ShapeCounters.Enabled) return;
        var bucket = call.Arguments.Count switch { 0 => "args-0", 1 => "args-1", _ => "args-2plus" };
        var effect = call.Arguments.Any(a => a.DescendantsAndSelf.Any(n =>
            n is InvocationExpression or ObjectCreateExpression or AssignmentExpression
                or UnaryOperatorExpression { Operator: UnaryOperatorType.Increment or UnaryOperatorType.Decrement
                    or UnaryOperatorType.PostIncrement or UnaryOperatorType.PostDecrement }
                or DirectionExpression))
            ? "effect" : "pure";
        Diagnostics.ShapeCounters.Hit($"ctor-receiver:{decision}:{bucket}:{effect}");
        // Loss accounting: every ctor receiver call must land in exactly one
        // bucket. incoming = applied + retained + declined + unaccounted,
        // and unaccounted has no producer: a removal without a decision
        // here is a silent-loss bug, visible as incoming exceeding the sum.
        var category = decision.StartsWith("applied:", StringComparison.Ordinal) ? "applied"
            : decision.StartsWith("decline=", StringComparison.Ordinal) ? "retained"
            : decision;
        Diagnostics.ShapeCounters.Hit($"loss:ctor:{category}");
        Diagnostics.ShapeCounters.Hit("loss:ctor:incoming");
    }

    internal sealed class DeferredConstructor;

    private static void EmitConstructorResidue(InvocationExpression call, MemberReferenceExpression target,
        ExpressionStatement statement, string reason)
    {
        CountCtorReceiver($"decline={reason}", call);
        // Stmt takes a single string and throws. Evaluate the receiver and operands
        // first, once in source order, without extracting calls from lazy expressions.
        var residue = new StatementResidue(statement);
        var receiver = Operand(target.Target, isReceiver: true);
        var arguments = call.Arguments.ToArray().Select(a => Operand(a)).ToArray();
        residue.Emit($"unresolved constructor on {receiver}({string.Join(", ", arguments)}) [{reason}]");

        string Operand(Expression value, bool isReceiver = false)
        {
            value = UnwrapParens(value);
            if (isReceiver && value is InvocationExpression { Arguments.Count: 1,
                    Target: MemberReferenceExpression { MemberName: "Reinterpret", TypeArguments.Count: 1 } cast }
                reinterpret && NativeIntrinsicsAst.IsTarget(cast.Target))
                return $"Reinterpret<{cast.TypeArguments.Single()}>({Operand(reinterpret.Arguments.Single(), isReceiver: true)})";
            // A method group is not a value that can initialize a var local.
            // Only an instance target can require evaluation here.
            if (Unwrap(value) is InvocationExpression { Target: IdentifierExpression { Identifier: "__ldftn" },
                    Arguments.Count: 1 } address)
            {
                var group = address.Arguments.Single();
                return group is MemberReferenceExpression member
                    ? $"ldftn({Operand(member.Target, isReceiver: true)}.{member.MemberName})"
                    : $"ldftn({Operand(group, isReceiver: true)})";
            }
            if (value.GetSymbol() is IMethod && value is MemberReferenceExpression method)
                return $"{Operand(method.Target, isReceiver: true)}.{method.MemberName}";
            if (value is NamedArgumentExpression named)
                return named.Name + ": " + Operand(named.Expression);
            if (value is DirectionExpression direction)
            {
                // Taking the address of an out local must not read it.
                if (direction.Expression is IdentifierExpression or DeclarationExpression)
                    return direction.ToString();
                return direction.FieldDirection.ToString().ToLowerInvariant() + " " + Operand(direction.Expression);
            }
            if (value is BaseReferenceExpression or ThisReferenceExpression or TypeReferenceExpression
                or PrimitiveExpression or NullReferenceExpression or DefaultValueExpression
                or OutVarDeclarationExpression or LambdaExpression or AnonymousMethodExpression
                || value is IdentifierExpression id && (id.GetSymbol() is IVariable
                    || isReceiver && id.GetSymbol() is not IProperty
                    || DeclaredTypeTextFor(call, id.Identifier) is not null))
                return value.ToString();

            // Compiler-generated type names (e.g. <>c) are not legal C# identifiers;
            // the declaration prints sanitized (__c), so respell residue types the same way.
            foreach (var type in AstWalk.Collect<AstType>(value))
            {
                switch (type)
                {
                    case SimpleType simple when simple.Identifier is { } identifier
                        && (identifier.Contains('<') || identifier.Contains('>')):
                        simple.Identifier = SanitizeGeneratedName(identifier);
                        break;
                    case MemberType member when member.MemberName.Contains('<') || member.MemberName.Contains('>'):
                        member.MemberName = SanitizeGeneratedName(member.MemberName);
                        break;
                }
            }
            static string SanitizeGeneratedName(string name) =>
                name.Replace("<>", "__").Replace("<", "_").Replace(">", "_");
            return residue.Evaluate(value);
        }
    }

    private static void RewriteCtorStatement(InvocationExpression call, MemberReferenceExpression target, List<Expression> args, ExpressionStatement s)
    {
        // Keep explicit base calls until native housekeeping and dead locals
        // have been removed from the prefix of the constructor body.
        if (s.Parent is BlockStatement { Parent: ConstructorDeclaration } && IsBaseReceiver(target.Target, s))
        {
            call.AddAnnotation(new DeferredConstructor());
            return;
        }
        if (target.Target is IdentifierExpression local && s.PrevSibling is VariableDeclarationStatement { Variables.Count: 1 } d
            && d.Variables.SingleNode().Name == local.Identifier && d.Variables.SingleNode().Initializer is ObjectCreateExpression { Arguments.Count: 0 } oce0)
        {
            if (call.Annotation<InvocationResolveResult>()?.Member is not IMethod { IsConstructor: true } ctorM
                || oce0.Annotation<ResolveResult>()?.Type is not { } created
                || !created.Equals(ctorM.DeclaringType))
            {
                EmitConstructorResidue(call, target, s, "fresh-local-mismatch");
                return;
            }
            CountCtorReceiver("applied:fresh-local-construction", call);
            foreach (var a in args) oce0.Arguments.Add(a.Detach());
            s.Remove();
            return;
        }
        if (target.Target is InvocationExpression { Arguments.Count: 1, Target: MemberReferenceExpression { MemberName: "Reinterpret" } reinterp } outer
            && reinterp.TypeArguments.Count == 1 && NativeIntrinsicsAst.IsTarget(reinterp.Target)
            && outer.Arguments.FirstOrNull() is IdentifierExpression or MemberReferenceExpression)
        {
            var ctorType = reinterp.TypeArguments.SingleNode();
            var loc = outer.Arguments.SingleNode();
            if (args.Count == 0 && ctorType is PrimitiveType { Keyword: "object" } && loc is IdentifierExpression)
            {
                // System.Object's base constructor on existing storage does not create or assign a new object.
                CountCtorReceiver("applied:object-base-elided", call);
                s.Remove();
                return;
            }
            var isDelegate = args.Count == 2 && (ctorType.Annotation<TypeResolveResult>()?.Type.Kind == TypeKind.Delegate
                || Unwrap(args[1]) is InvocationExpression { Target: IdentifierExpression { Identifier: "__ldftn" }, Arguments.Count: 1 });
            Expression? rhs = null;
            if (isDelegate)
            {
                var fn = UnwrapLdftn(args[1]);
                if (fn is IdentifierExpression or MemberReferenceExpression)
                {
                    var recv = args[0];
                    while (true)
                    {
                        while (recv is ParenthesizedExpression pe) recv = pe.Expression;
                        if (recv is CastExpression { Type: PrimitiveType { Keyword: "object" } } objCast) { recv = objCast.Expression; continue; }
                        if (recv is InvocationExpression { Target: MemberReferenceExpression { MemberName: "Reinterpret" } mr, Arguments.Count: 1 }
                            && NativeIntrinsicsAst.IsTarget(mr.Target) && mr.TypeArguments.FirstOrNull() is PrimitiveType { Keyword: "object" })
                        {
                            recv = mr.Parent is InvocationExpression inv ? inv.Arguments.SingleNode() : recv;
                            continue;
                        }
                        break;
                    }
                    if (recv is not NullReferenceExpression and not DefaultValueExpression and not PrimitiveExpression { Value: 0 or 0L }
                        && recv.Annotation<ResolveResult>()?.Type is { IsReferenceType: false })
                    {
                        EmitConstructorResidue(call, target, s, "reinterpret-delegate-value-receiver");
                        return;
                    }
                    else
                    {
                        if (recv is not (NullReferenceExpression or DefaultValueExpression or PrimitiveExpression { Value: 0 or 0L })
                            && fn is MemberReferenceExpression { Target: not TypeReferenceExpression })
                        {
                            EmitConstructorResidue(call, target, s, "reinterpret-delegate-receiver");
                            return;
                        }
                        var delArg = recv is NullReferenceExpression or DefaultValueExpression or PrimitiveExpression { Value: 0 or 0L }
                            ? fn.Clone()
                            : fn is IdentifierExpression fid ? new MemberReferenceExpression(recv.Detach(), fid.Identifier,
                                fid.TypeArguments.Select(t => t.Clone()).ToArray())
                            : new MemberReferenceExpression(recv.Detach(), ((MemberReferenceExpression)fn).MemberName,
                                ((MemberReferenceExpression)fn).TypeArguments.Select(t => t.Clone()).ToArray());
                        rhs = new ObjectCreateExpression(ctorType.Clone(), delArg);
                    }
                }
                else
                {
                    EmitConstructorResidue(call, target, s, "reinterpret-delegate-target");
                    return;
                }
            }
            else if (ctorType.Annotation<TypeResolveResult>()?.Type.GetDefinition()?.IsAbstract == true
                || (s.GetParent<SyntaxTree>() is { } stTree && IsAbstractTypeInTree(stTree, ctorType)))
            {
                EmitConstructorResidue(call, target, s, "reinterpret-abstract");
                return;
            }
            else
            {
                var oce = new ObjectCreateExpression(ctorType.Clone());
                foreach (var a in args) oce.Arguments.Add(a.Detach());
                rhs = oce;
            }
            if (rhs is not null)
            {
                var locType = loc.Annotation<ResolveResult>()?.Type;
                var ctorResolved = ctorType.Annotation<TypeResolveResult>()?.Type;
                var needsReinterp = locType is not null
                    && !locType.IsKnownType(KnownTypeCode.Object)
                    && locType.Kind != TypeKind.Unknown
                    && !(isDelegate && locType.Kind == TypeKind.Delegate)
                    && !(ctorResolved is not null && locType.Equals(ctorResolved));
                if (needsReinterp)
                {
                    var astBuilder = new TypeSystemAstBuilder();
                    rhs = new InvocationExpression(
                        NativeIntrinsicsAst.ReinterpretReference(astBuilder.ConvertType(locType!)),
                        rhs);
                }
                CountCtorReceiver("applied:reinterpret-construction", call);
                s.Expression = new AssignmentExpression(loc.Detach(), rhs);
                return;
            }
        }
        EmitConstructorResidue(call, target, s, "fallthrough");
    }

    private static bool IsNativeHousekeepingStatement(Statement stmt)
    {
        switch (stmt)
        {
            case ExpressionStatement { Expression: InvocationExpression inv } when IsNativeHousekeepingCall(inv):
                return true;
            case IfElseStatement { Condition: var condition, FalseStatement: null }
                when AstWalk.HasAny(condition, n => n is InvocationExpression inv && IsNativeHousekeepingCall(inv)):
                return true;
            default:
                return false;
        }
    }

    private static bool IsNativeHousekeepingCall(InvocationExpression inv) => inv.Annotation<StatementResidue.Retained>() is null && inv.Target switch
    {
        IdentifierExpression id => id.Identifier is "Stmt" or "Asm" or "CallNative" or "Reinterpret",
        MemberReferenceExpression mr => mr.MemberName is "Stmt" or "Asm" or "CallNative" or "Reinterpret",
        _ => false,
    };

    internal static void RestoreBaseConstructorInitializers(SyntaxTree tree)
    {
        foreach (var ctor in AstWalk.Collect<ConstructorDeclaration>(tree))
        {
            var safePrefix = true;
            var ownFieldNames = ctor.GetParent<TypeDeclaration>() is { } enclosingDecl
                ? enclosingDecl.Members.OfType<FieldDeclaration>().SelectMany(f => f.Variables).Select(v => v.Name).ToHashSet(StringComparer.Ordinal)
                : new HashSet<string>(StringComparer.Ordinal);
            if (ctor.Body is null) continue;
            foreach (var stmt in ctor.Body.Statements.ToArray())
            {
                if (stmt is ExpressionStatement { Expression: InvocationExpression
                    { Target: MemberReferenceExpression { MemberName: ".ctor" or "_ctor" } member } call } statement)
                {
                    if (!IsBaseReceiver(member.Target, stmt))
                        EmitConstructorResidue(call, member, statement, "fallthrough");
                    else if (ctor.Initializer is null && safePrefix && call.Arguments.All(a => IsInitializerArgument(a, ctor)))
                    {
                        CountCtorReceiver("applied:base-initializer-restored", call);
                        var initializer = new ConstructorInitializer { ConstructorInitializerType = ConstructorInitializerType.Base };
                        foreach (var argument in call.Arguments.ToArray()) initializer.Arguments.Add(argument.Detach());
                        ctor.Initializer = initializer;
                        stmt.Remove();
                    }
                    else if (ctor.Initializer is { ConstructorInitializerType: ConstructorInitializerType.Base } existing
                        && member.Target is BaseReferenceExpression
                        && existing.Annotation<CallInstruction>() is { Method.IsConstructor: true } source
                        && ReferenceEquals(source, call.Annotation<CallInstruction>())
                        && existing.Arguments.Count == call.Arguments.Count
                        && existing.Arguments.Zip(call.Arguments).All(pair => SameArgument(pair.First, pair.Second)))
                    {
                        // Two calls to the same overload can still have separate effects.
                        // Only two views of the same lifted instruction can be duplicates.
                        CountCtorReceiver("applied:duplicate-base-call-removed", call);
                        stmt.Remove();
                    }
                    else
                    {
                        var reason = ctor.Initializer is not null ? "initializer-present"
                            : !safePrefix ? "unsafe-prefix" : "non-initializer-argument";
                        EmitConstructorResidue(call, member, statement, $"base-call:{reason}");
                    }
                    safePrefix = false;
                    continue;
                }
                safePrefix &= stmt is VariableDeclarationStatement declaration
                    && declaration.Variables.All(v => v.Initializer is null
                        || v.Initializer is DefaultValueExpression or ThisReferenceExpression or BaseReferenceExpression
                        || IsInitializerArgument(v.Initializer, ctor))
                    // Compiler-emitted field initializers precede the base call by language rule, so a
                    // leading field store does not block restoring the initializer. The same holds for
                    // `this` spill assignments and native housekeeping calls in the prefix. Implicit-this
                    // field stores print as bare identifiers, so those match by field name too.
                    || stmt is ExpressionStatement { Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: MemberReferenceExpression } }
                    || stmt is ExpressionStatement { Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: IdentifierExpression id } } && ownFieldNames.Contains(id.Identifier)
                    || stmt is ExpressionStatement { Expression: AssignmentExpression { Right: ThisReferenceExpression or BaseReferenceExpression } }
                    || IsNativeHousekeepingStatement(stmt);
            }
        }

        static bool SameArgument(Expression left, Expression right) =>
            left.IsMatch(right) && (left is PrimitiveExpression or NullReferenceExpression
                || left is IdentifierExpression && left.Annotation<ILVariableResolveResult>()?.Variable
                    is { Kind: ICSharpCode.Decompiler.IL.VariableKind.Parameter } parameter
                && ReferenceEquals(parameter, right.Annotation<ILVariableResolveResult>()?.Variable));

        // A base-initializer argument may be any expression that cannot observe
        // the unconstructed instance: literals, constructor parameters, and
        // pure combinations / static-shaped calls over those. Anything touching
        // `this`/`base`, an unknown local, or a member of an unknown receiver
        // declines, because moving it into the initializer could change what
        // it reads or when it runs.
        static bool IsInitializerArgument(Expression argument, ConstructorDeclaration ctor) => argument switch
        {
            NamedArgumentExpression named => IsInitializerArgument(named.Expression, ctor),
            DirectionExpression direction => direction.Expression is IdentifierExpression id
                && ctor.Parameters.Any(p => p.Name == id.Identifier),
            NullReferenceExpression or PrimitiveExpression or DefaultValueExpression => true,
            IdentifierExpression identifier => ctor.Parameters.Any(p => p.Name == identifier.Identifier),
            ParenthesizedExpression paren => IsInitializerArgument(paren.Expression, ctor),
            CastExpression cast => IsInitializerArgument(cast.Expression, ctor),
            BinaryOperatorExpression binary => binary.Left is { } left && binary.Right is { } right
                && IsInitializerArgument(left, ctor) && IsInitializerArgument(right, ctor),
            UnaryOperatorExpression unary => unary.Operator is not (UnaryOperatorType.Increment
                    or UnaryOperatorType.Decrement or UnaryOperatorType.PostIncrement
                    or UnaryOperatorType.PostDecrement or UnaryOperatorType.AddressOf
                    or UnaryOperatorType.Dereference)
                && IsInitializerArgument(unary.Expression, ctor),
            ConditionalExpression conditional => conditional.TrueExpression is { } trueExpr
                && conditional.FalseExpression is { } falseExpr
                && IsInitializerArgument(conditional.Condition, ctor)
                && IsInitializerArgument(trueExpr, ctor)
                && IsInitializerArgument(falseExpr, ctor),
            MemberReferenceExpression member => member.Target is TypeReferenceExpression,
            InvocationExpression invocation => invocation.Target is MemberReferenceExpression { Target: TypeReferenceExpression }
                && invocation.Arguments.All(a => IsInitializerArgument(a, ctor)),
            ObjectCreateExpression create => create.Arguments.All(a => IsInitializerArgument(a, ctor))
                && create.Initializer is null,
            _ => false,
        };
    }

    private static void RestoreNullableFieldReads(SyntaxTree tree, Il2CppStudio.Core.Metadata.MetadataModel? model)
    {
        if (model is null) return;
        foreach (var cast in AstWalk.Collect<CastExpression>(tree))
        {
            var value = UnwrapParens(cast.Expression);
            if (cast.Type is not ComposedType { HasNullableSpecifier: true } nullable
                || nullable.Annotation<TypeResolveResult>()?.Type is not ParameterizedType destination
                || value.Annotation<ResolveResult>()?.Type is not ParameterizedType { Kind: TypeKind.Struct } source
                || source.GetDefinition() is not { } definition
                || source.GetFields().FirstOrDefault(f => !f.IsStatic) is not { } field
                || !Equals(field.ReturnType, destination)
                || model.Types.FirstOrDefault(t => t.FullName == definition.ReflectionName) is not { } layout
                || (layout.Flags & 0x18) != 0x08)
                continue;
            // A load of the first sequential field can arrive as a cast of the
            // enclosing struct if the native address was folded into the array load.
            cast.ReplaceWith(new MemberReferenceExpression(value.Detach(), field.Name));
        }
    }

    /// <summary>
    /// ILSpy labels an argument with the parameter name the call was resolved against, but the emitted declarations come
    /// from the lifted stub, which can name that parameter differently (<c>SetVisible(value: true)</c> against
    /// <c>SetVisible(bool isVisible)</c> — CS1739). When no declaration of that name and arity anywhere in the tree has
    /// the label at that position, the label is the stale one and the positional form is what binds.
    ///
    /// Only <c>value</c> is dropped by default: it is the name a property setter's parameter carries, so a label with
    /// that name on a method call can never be the callee's real parameter — the lifter produced it by resolving the
    /// call through a setter. Other mismatched labels stay, because dropping them was measured to regress assembly
    /// builds where the label carried the argument's real position.
    ///
    /// A call to a method of the containing type is emitted with a bare identifier (<c>SetConsumeActive(value: false)</c>)
    /// or through <c>base</c>, not as a member reference, so those targets are matched by their simple name too.
    /// </summary>
    internal static void DropUnmatchedArgumentLabels(SyntaxTree tree, string? restrictToLabel = "value")
    {
        var declarations = new Dictionary<(string Name, int Arity), List<AstNodeCollection<ParameterDeclaration>>>();
        AstWalk.ForEachNode(tree, n =>
        {
            if (n is not MethodDeclaration method) return;
            var key = (method.Name, method.Parameters.Count);
            if (!declarations.TryGetValue(key, out var list)) declarations[key] = list = new();
            list.Add(method.Parameters);
        });
        foreach (var invocation in AstWalk.Collect<InvocationExpression>(tree))
        {
            var callee = invocation.Target switch
            {
                MemberReferenceExpression member => member.MemberName,
                IdentifierExpression identifier => identifier.Identifier,
                BaseReferenceExpression => (invocation.Target.Parent as MemberReferenceExpression)?.MemberName,
                _ => null,
            };
            if (callee is null) continue;
            if (!invocation.Arguments.Any(a => a is NamedArgumentExpression)) continue;
            // A single-parameter method on a typed receiver has no named-argument ordering
            // ambiguity when every overload has been ruled out.
            if (invocation.Arguments.Count == 1
                && invocation.Arguments.Single() is NamedArgumentExpression single
                && invocation.Target is MemberReferenceExpression { TypeArguments.Count: 0 } memberTarget
                && CompilePatterns.InferExprType(memberTarget.Target) is { Kind: TypeKind.Class or TypeKind.Struct or TypeKind.Interface } receiver)
            {
                var methods = receiver.GetMethods(m => m.Name == callee).Take(2).ToArray();
                if (methods is [ { IsStatic: false, TypeParameters.Count: 0, Parameters.Count: 1 } method ]
                    && method.Parameters[0].Name != single.Name)
                {
                    single.ReplaceWith(single.Expression.Detach());
                    continue;
                }
            }
            if (!declarations.TryGetValue((callee, invocation.Arguments.Count), out var candidates))
            {
                // The callee is declared in another type of this assembly (`base.X(…)`, whose tree is printed
                // separately), so its parameters cannot be checked here. A one-argument call cannot have a
                // named/positional ordering problem, so the sentinel label can still go.
                if (invocation.Arguments.Count == 1 && restrictToLabel is not null
                    && invocation.Arguments.Single() is NamedArgumentExpression { Name: var loneName } lone
                    && loneName == restrictToLabel)
                {
                    lone.ReplaceWith(lone.Expression.Detach());
                }
                continue;
            }
            // Repeated labels cannot bind. Use positional arguments only when every surviving
            // recognized label already agrees with its slot across the declaration candidates.
            var arguments = invocation.Arguments.ToList();
            var names = arguments.OfType<NamedArgumentExpression>().ToList();
            if (invocation.Target is IdentifierExpression or MemberReferenceExpression { Target: ThisReferenceExpression }
                && names.Select(n => n.Name).Distinct(StringComparer.Ordinal).Count() != names.Count
                && candidates.All(parameters => arguments.Select((argument, position) => (argument, position))
                    .All(pair => pair.argument is not NamedArgumentExpression named
                        || parameters.ElementAt(pair.position).Name == named.Name
                        || !parameters.Any(parameter => parameter.Name == named.Name))))
            {
                foreach (var named in names)
                    named.ReplaceWith(named.Expression.Detach());
                continue;
            }
            // A list with a single label has no ordering to disturb: the call site's arguments are in declaration
            // order, so the positional form binds the same thing. Any label that the declaration does not carry at
            // its own position is then a stale one. With several labels, only the sentinel is dropped.
            var labelsLeft = invocation.Arguments.OfType<NamedArgumentExpression>().Count();
            var index = 0;
            var namedBefore = false;
            foreach (var argument in invocation.Arguments.ToList())
            {
                var position = index++;
                if (argument is not NamedArgumentExpression named) continue;
                labelsLeft--;   // labels after this one are still named: `namedAfter`
                var onlyLabel = labelsLeft == 0 && !namedBefore;
                var isSentinel = onlyLabel || restrictToLabel is null || named.Name == restrictToLabel;
                // Dropping the label makes the argument positional. A named argument in front of it would then
                // precede a positional one (CS8323); a named argument behind it names a parameter by name, and the
                // newly positional argument may land on that very parameter (CS1744: `AssignLocal(value: a, symref: b)`
                // became `AssignLocal(a, symref: b)`). Both are left untouched, so only the last label can go.
                if (isSentinel && labelsLeft == 0 && !namedBefore
                    && !candidates.Any(p => position < p.Count && p.ElementAt(position).Name == named.Name))
                {
                    named.ReplaceWith(named.Expression.Detach());
                    continue;
                }
                namedBefore = true;
            }
        }
    }

    internal static bool IsDiscard(IdentifierExpression id) => id.Identifier == "_" && id.GetSymbol() is null
        && DeclaredTypeTextFor(id, "_") is null
        && id.GetParent<TypeDeclaration>()?.Members.OfType<FieldDeclaration>().Any(f => f.Variables.Any(v => v.Name == "_")) != true
        && !id.Ancestors.OfType<LambdaExpression>().Any(l => l.Parameters.Any(p => p.Name == "_"));

    internal static void PurgeDiscardsAndDeadStatements(SyntaxTree tree)
    {
        foreach (var s in AstWalk.Collect<ExpressionStatement>(tree))
        {
            if (!AstWalk.IsAttachedTo(s, tree) || s.Annotation<StatementResidue.Retained>() is not null) continue;
            var expression = UnwrapParens(s.Expression);
            var discard = expression is AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: IdentifierExpression id }
                && IsDiscard(id);
            if (discard) expression = UnwrapParens(((AssignmentExpression)expression).Right);

            if (expression is InvocationExpression { Arguments.Count: 0,
                    Target: IdentifierExpression { Identifier: "Finalize" } or MemberReferenceExpression { MemberName: "Finalize" } } finalize
                && finalize.GetSymbol() is not IMethod { IsStatic: true })
            {
                var residue = new StatementResidue(s);
                var receiver = finalize.Target is MemberReferenceExpression m ? residue.Operand(m.Target) : "this";
                residue.Emit($"unresolved Finalize on {receiver}", "silent:discard:finalize");
                continue;
            }
            if (expression is InvocationExpression structural && structural.Target is PointerReferenceExpression or MemberReferenceExpression)
            {
                var (name, receiver) = structural.Target is PointerReferenceExpression ptr
                    ? (ptr.MemberName, ptr.Target) : (((MemberReferenceExpression)structural.Target).MemberName,
                        ((MemberReferenceExpression)structural.Target).Target);
                if (name.Contains("IStructuralEquatable", StringComparison.Ordinal)
                    && (structural.Target is PointerReferenceExpression || name.Contains('.')))
                {
                    var residue = new StatementResidue(s);
                    var target = residue.Operand(receiver);
                    var args = structural.Arguments.ToArray().Select(residue.Operand);
                    residue.Emit($"unresolved {target}.{name}({string.Join(", ", args)})", "silent:discard:structural-call");
                    continue;
                }
            }
            if (expression is AssignmentExpression store && HasRvalueRoot(store.Left))
            {
                var residue = new StatementResidue(s);
                var target = UnwrapParens(store.Left) switch
                {
                    MemberReferenceExpression m => $"{residue.Operand(m.Target)}.{m.MemberName}",
                    IndexerExpression { Target: not null } ix => $"{residue.Operand(ix.Target)}[{string.Join(", ", ix.Arguments.ToArray().Select(residue.Operand))}]",
                    _ => residue.Operand(store.Left),
                };
                residue.Emit($"unresolved store {target} ({store.Operator}) {residue.Operand(store.Right)}", "silent:discard:rvalue-store");
                continue;
            }

            // A legal statement expression already evaluates its operands in
            // order. In particular, never strip the receiver of a delegate.
            if (StatementResidue.IsStatement(expression))
            {
                if (discard || expression != s.Expression) s.Expression = expression.Detach();
                continue;
            }
            if (expression is ObjectCreateExpression creation)
            {
                new StatementResidue(s).KeepConstruction(creation);
                continue;
            }
            if (StatementResidue.Inert(expression))
            {
                if (s.Parent is BlockStatement or SwitchSection || s.Parent is ForStatement loop && loop.EmbeddedStatement != s)
                    s.Remove();
                else s.ReplaceWith(new BlockStatement());
                continue;
            }
            // Extracting nested calls would make conditional evaluations
            // unconditional. Keep the complete tree, including conversions.
            var retained = new StatementResidue(s);
            retained.Emit($"unresolved discarded expression {retained.Operand(expression)}", "silent:discard:expression");
        }
    }

    private static bool HasRvalueRoot(Expression? e)
    {
        while (true)
        {
            e = Unwrap(e);
            if (e is DefaultValueExpression or NullReferenceExpression) return true;
            if (e is MemberReferenceExpression mre) { e = mre.Target; continue; }
            if (e is IndexerExpression ie) { e = ie.Target; continue; }
            return false;
        }
    }

}
