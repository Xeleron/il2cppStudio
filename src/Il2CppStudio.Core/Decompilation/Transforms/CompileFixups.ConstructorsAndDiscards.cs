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
    }

    internal sealed class DeferredConstructor;
    private sealed class ConstructorResidue;

    private static void EmitConstructorResidue(InvocationExpression call, MemberReferenceExpression target,
        ExpressionStatement statement, string reason)
    {
        CountCtorReceiver($"decline={reason}", call);
        // Stmt takes a single string and throws. Evaluate the receiver and operands
        // first, once in source order, without extracting calls from lazy expressions.
        var evaluations = new List<Statement>();
        var receiver = Operand(target.Target, isReceiver: true);
        var arguments = call.Arguments.ToArray().Select(a => Operand(a)).ToArray();
        var marker = new InvocationExpression(NativeIntrinsicsAst.Member("Stmt"),
            new PrimitiveExpression($"unresolved constructor on {receiver}({string.Join(", ", arguments)}) [{reason}]"));
        marker.AddAnnotation(new ConstructorResidue());
        statement.Expression = marker;
        if (evaluations.Count == 0) return;
        if (statement.Parent is BlockStatement block)
        {
            foreach (var evaluation in evaluations) block.Statements.InsertBefore(statement, evaluation);
        }
        else
        {
            // An embedded statement must keep the evaluations under the same guard.
            var replacement = new BlockStatement();
            statement.ReplaceWith(replacement);
            foreach (var evaluation in evaluations) replacement.Add(evaluation);
            replacement.Add(statement);
        }

        string Operand(Expression value, bool isReceiver = false)
        {
            value = UnwrapParens(value);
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

            var expression = value.Detach();
            // Compiler-generated type names (e.g. <>c) are not legal C# identifiers;
            // the declaration prints sanitized (__c), so respell residue types the same way.
            foreach (var type in AstWalk.Collect<AstType>(expression))
            {
                switch (type)
                {
                    case SimpleType simple when simple.Identifier.Contains('<') || simple.Identifier.Contains('>'):
                        simple.Identifier = SanitizeGeneratedName(simple.Identifier);
                        break;
                    case MemberType member when member.MemberName.Contains('<') || member.MemberName.Contains('>'):
                        member.MemberName = SanitizeGeneratedName(member.MemberName);
                        break;
                }
            }
            static string SanitizeGeneratedName(string name) =>
                name.Replace("<>", "__").Replace("<", "_").Replace(">", "_");
            Statement evaluation = expression is AssignmentExpression
                ? new ExpressionStatement(expression)
                : new VariableDeclarationStatement(new SimpleType("var"),
                    $"_ctorResidue{(statement.GetParent<SyntaxTree>() is { } root
                        ? AstWalk.Collect<VariableInitializer>(root).Count(v => v.Name.StartsWith("_ctorResidue", StringComparison.Ordinal))
                        : 0) + evaluations.Count + 1}", expression);
            evaluation.AddAnnotation(new ConstructorResidue());
            evaluations.Add(evaluation);
            return $"#{evaluations.Count}";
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
            foreach (var a in args) oce0.Arguments.Add(a.Detach());
            s.Remove();
            return;
        }
        if (target.Target is InvocationExpression { Target: MemberReferenceExpression { MemberName: "Reinterpret" } reinterp } outer
            && reinterp.TypeArguments.Count == 1
            && outer.Arguments.FirstOrNull() is IdentifierExpression or MemberReferenceExpression)
        {
            var ctorType = reinterp.TypeArguments.SingleNode();
            var loc = outer.Arguments.SingleNode();
            if (args.Count == 0 && ctorType is PrimitiveType { Keyword: "object" })
            {
                // System.Object's base constructor on existing storage does not create or assign a new object.
                s.Remove();
                return;
            }
            var isDelegate = args.Count == 2 && (ctorType.Annotation<TypeResolveResult>()?.Type.Kind == TypeKind.Delegate
                || !ReferenceEquals(UnwrapLdftn(args[1]), args[1]));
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
                            && mr.TypeArguments.FirstOrNull() is PrimitiveType { Keyword: "object" })
                        {
                            recv = mr.Parent is InvocationExpression inv ? inv.Arguments.SingleNode() : recv;
                            continue;
                        }
                        break;
                    }
                    if (recv is not NullReferenceExpression and not DefaultValueExpression and not PrimitiveExpression { Value: 0 or 0L }
                        && recv.Annotation<ResolveResult>()?.Type is { IsReferenceType: false })
                    {
                        rhs = new InvocationExpression(
                            NativeIntrinsicsAst.ReinterpretReference(ctorType.Clone()),
                            new DefaultValueExpression(new SimpleType("nint")));
                    }
                    else
                    {
                        var delArg = recv is NullReferenceExpression or DefaultValueExpression or PrimitiveExpression { Value: 0 or 0L }
                            ? fn.Clone()
                            : fn is IdentifierExpression fid ? new MemberReferenceExpression(recv.Detach(), fid.Identifier)
                            : fn is MemberReferenceExpression fmr && fmr.Target is TypeReferenceExpression ? new MemberReferenceExpression(recv.Detach(), fmr.MemberName)
                            : fn.Clone();
                        rhs = new ObjectCreateExpression(ctorType.Clone(), delArg);
                    }
                }
            }
            else if (ctorType.Annotation<TypeResolveResult>()?.Type.GetDefinition()?.IsAbstract == true
                || (s.GetParent<SyntaxTree>() is { } stTree && IsAbstractTypeInTree(stTree, ctorType)))
            {
                rhs = new InvocationExpression(
                    NativeIntrinsicsAst.ReinterpretReference(ctorType.Clone()),
                    new ObjectCreateExpression(new PrimitiveType("object")));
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

    private static bool IsNativeHousekeepingCall(InvocationExpression inv) => inv.Annotation<ConstructorResidue>() is null && inv.Target switch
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
            BinaryOperatorExpression binary => IsInitializerArgument(binary.Left, ctor)
                && IsInitializerArgument(binary.Right, ctor),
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

    private static void PurgeDiscardsAndDeadStatements(SyntaxTree tree)
    {
        foreach (var s in AstWalk.Collect<ExpressionStatement>(tree))
        {
            if (s.Parent is null || s.Annotation<ConstructorResidue>() is not null) continue;
            if (s.Expression is InvocationExpression { Arguments.Count: 0, Target: IdentifierExpression { Identifier: "Finalize" } or MemberReferenceExpression { MemberName: "Finalize" } })
            { s.Remove(); continue; }
            if (s.Expression is InvocationExpression { Target: PointerReferenceExpression ptrTarget } && ptrTarget.MemberName.Contains("IStructuralEquatable", StringComparison.Ordinal))
            { s.Remove(); continue; }
            if (IsDelegateCreation(Unwrap(s.Expression)))
            { s.Remove(); continue; }
            if (s.Expression is AssignmentExpression { Left: IdentifierExpression { Identifier: "_" } } da)
            {
                var rhs = Unwrap(da.Right);
                if (rhs is InvocationExpression { Target: PointerReferenceExpression pt } && pt.MemberName.Contains("IStructuralEquatable", StringComparison.Ordinal))
                    s.Remove();
                else if (!IsReinterpretCall(rhs) && rhs is InvocationExpression or ObjectCreateExpression && !IsDelegateCreation(rhs))
                    s.Expression = rhs.Detach();
                else s.Remove();
                continue;
            }
            if (s.Expression is AssignmentExpression daRval && HasRvalueRoot(daRval.Left))
            {
                var rhs = Unwrap(daRval.Right);
                if (!IsReinterpretCall(rhs) && rhs is InvocationExpression or ObjectCreateExpression && !IsDelegateCreation(rhs))
                    s.Expression = rhs.Detach();
                else
                    s.Remove();
                continue;
            }

            var expr = UnwrapParens(s.Expression);
            if (!IsReinterpretCall(expr) && expr is not (BinaryOperatorExpression or UnaryOperatorExpression { Operator: not (UnaryOperatorType.Increment or UnaryOperatorType.Decrement or UnaryOperatorType.PostIncrement or UnaryOperatorType.PostDecrement or UnaryOperatorType.Await) }
                or MemberReferenceExpression or IdentifierExpression or PrimitiveExpression or NullReferenceExpression
                or DefaultValueExpression or ConditionalExpression or CastExpression or AsExpression or IsExpression
                or TypeReferenceExpression or IndexerExpression)) continue;

            var sideEffects = new List<Expression>();
            if (!IsReinterpretCall(expr) && expr is InvocationExpression or ObjectCreateExpression or AssignmentExpression)
                sideEffects.Add(expr);
            AstWalk.Collect<Expression>(expr, e => !IsReinterpretCall(e) && e is InvocationExpression or ObjectCreateExpression or AssignmentExpression, sideEffects);
            if (sideEffects.Count == 0) { s.Remove(); continue; }
            var se0 = sideEffects[0];
            var hasEnclosingSideEffect = false;
            if (s.Parent is BlockStatement && sideEffects.Count == 1)
            {
                for (AstNode? a = se0.Parent; a is not null && a != expr; a = a.Parent)
                {
                    if (a is Expression ae && !IsReinterpretCall(ae) && ae is InvocationExpression or ObjectCreateExpression or AssignmentExpression)
                    {
                        hasEnclosingSideEffect = true;
                        break;
                    }
                }
            }
            if (s.Parent is BlockStatement && sideEffects.Count == 1 && !hasEnclosingSideEffect && !IsDelegateCreation(se0))
                s.Expression = se0.Detach();
            else s.Remove();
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
