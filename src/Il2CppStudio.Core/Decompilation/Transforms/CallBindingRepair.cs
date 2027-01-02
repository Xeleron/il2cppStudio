using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Resolver;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.IL;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>Preserves the managed call target recorded by ILSpy when shorthand can change C# overload resolution.</summary>
internal static class CallBindingRepair
{
    internal static void RestoreDirectBaseCalls(SyntaxTree tree)
    {
        foreach (var call in AstWalk.Collect<InvocationExpression>(tree))
        {
            if (call.Target is not MemberReferenceExpression target) continue;
            var receiver = target.Target;
            while (receiver is ParenthesizedExpression parens) receiver = parens.Expression;
            if (receiver is not CastExpression { Expression: ThisReferenceExpression } cast
                || call.Annotations.OfType<CallInstruction>().FirstOrDefault() is not { OpCode: OpCode.Call, Method: { IsVirtual: true } method }
                || method.Name != target.MemberName || cast.Type.Annotation<TypeResolveResult>()?.Type.Equals(method.DeclaringType) != true)
                continue;
            var owner = call.GetParent<TypeDeclaration>()?.GetSymbol() as ITypeDefinition;
            if (owner?.DirectBaseTypes.Any(b => b.Equals(method.DeclaringType)) == true)
                target.Target = new BaseReferenceExpression();
        }
    }

    public static void RestorePublicBooleanForwarders(SyntaxTree tree, Func<IMethod, bool> hasForwarder)
    {
        foreach (var call in AstWalk.Collect<InvocationExpression>(tree))
        {
            if (call.Parent is not ExpressionStatement
                || call.Target is not MemberReferenceExpression { TypeArguments.Count: 0 } target
                || call.Annotations.OfType<CallInstruction>().FirstOrDefault() is not
                    { OpCode: OpCode.CallVirt, Method: { Accessibility: Accessibility.Protected, Parameters.Count: 1 } method }
                || method.Name != target.MemberName
                || !method.Parameters[0].Type.IsKnownType(KnownTypeCode.Boolean)
                || !method.ReturnType.IsKnownType(KnownTypeCode.Void)
                || !method.DeclaringType.Equals(target.Target.Annotation<ResolveResult>()?.Type)
                || call.Arguments.Count != 1)
                continue;

            var caller = (call.GetParent<TypeDeclaration>()?.GetSymbol() as ITypeDefinition)
                ?? (call.GetParent<MethodDeclaration>()?.GetSymbol() as IMethod)?.DeclaringTypeDefinition;
            if (caller is null || caller.Equals(method.DeclaringType)
                || caller.GetAllBaseTypes().Any(t => t.Equals(method.DeclaringType)))
                continue;

            var argument = call.Arguments.SingleNode();
            var value = argument is NamedArgumentExpression named ? named.Expression : argument;
            if (value is not PrimitiveExpression { Value: true } || !hasForwarder(method)) continue;
            argument.Remove();
            call.RemoveAnnotations<ResolveResult>();
            call.RemoveAnnotations<CallInstruction>();
            target.RemoveAnnotations<ResolveResult>();
        }
    }

    public static void RestoreByRefValueConversions(SyntaxTree tree)
    {
        foreach (var declaration in AstWalk.Collect<VariableDeclarationStatement>(tree))
        {
            if (declaration.Type is ComposedType { HasRefSpecifier: true }
                || declaration.Type.Annotation<TypeResolveResult>()?.Type is not { } target)
                continue;
            foreach (var local in declaration.Variables)
            {
                if (local.Initializer is not DirectionExpression { FieldDirection: FieldDirection.Ref or FieldDirection.In } direction
                    || direction.Expression.Annotation<ResolveResult>()?.Type is not { } source
                    || direction.Annotations.OfType<CallInstruction>().FirstOrDefault() is not
                        { Method: { IsOperator: true, Name: "op_Implicit", Parameters.Count: 1 } conversion } instruction
                    || !conversion.ReturnType.Equals(target)
                    || conversion.Parameters[0].Type is not ByReferenceType input
                    || !input.ElementType.Equals(source))
                    continue;
                var cast = new CastExpression(declaration.Type.Clone(), direction.Expression.Detach());
                cast.AddAnnotation(instruction);
                local.Initializer = cast;
            }
        }
    }

    /// <summary>
    /// A by-ref-returning call used as a member-access target can be printed with an
    /// explicit ref wrapper, e.g. <c>(ref GetValue(m)).Field</c>, which is not valid
    /// C# in a value context. Member access through a ref return needs no wrapper — the
    /// ref return already makes it a variable — so drop the wrapper there.
    /// </summary>
    public static void DropRedundantRefWrappers(SyntaxTree tree)
    {
        foreach (var member in AstWalk.Collect<MemberReferenceExpression>(tree))
        {
            if (member.Target is DirectionExpression { FieldDirection: FieldDirection.Ref, Expression: { } inner })
                member.Target = inner.Detach();
        }
    }

    // Older metadata predates C# 11's implicit scoped lifetime on out parameters.
    // A method returning that very parameter by reference exposes its caller's storage.
    internal static void MarkReturnedOutParameters(SyntaxTree tree, LanguageVersion languageVersion = LanguageVersion.Latest)
    {
        // [UnscopedRef] only has meaning from C# 11 implicit scoped out.
        if (CSharpLanguageVersions.Normalize(languageVersion) < LanguageVersion.CSharp11_0) return;
        var candidates = AstWalk.Collect<MethodDeclaration>(tree)
            .Where(m => m.ReturnType is ComposedType { HasRefSpecifier: true }
                && m.Parameters.Any(p => p.ParameterModifier == ReferenceKind.Out))
            .Select(m => (Method: m, Returns: AstWalk.Collect<ReturnStatement>(m.Body)
                .Where(r => r.Ancestors.OfType<EntityDeclaration>().FirstOrDefault() == m
                    && !r.Ancestors.TakeWhile(n => n != m)
                        .Any(n => n is LambdaExpression or AnonymousMethodExpression or LocalFunctionDeclarationStatement))
                .ToArray()))
            .ToArray();
        var returned = new HashSet<(IMethod Method, int Index)>();
        bool changed;
        do
        {
            changed = false;
            foreach (var (method, returns) in candidates)
            {
                foreach (var (parameter, index) in method.Parameters.Select((p, i) => (p, i)))
                {
                    if (parameter.ParameterModifier != ReferenceKind.Out) continue;
                    var marked = parameter.Attributes.SelectMany(s => s.Attributes)
                        .Any(a => a.Type.ToString().EndsWith("UnscopedRef", StringComparison.Ordinal)
                            || a.Type.ToString().EndsWith("UnscopedRefAttribute", StringComparison.Ordinal));
                    if (!marked && !returns.Any(r => Exposes(r, parameter.Name, returned))) continue;
                    if (!marked)
                    {
                        var system = new MemberType(new SimpleType("global"), "System") { IsDoubleColon = true };
                        var type = new MemberType(new MemberType(new MemberType(system, "Diagnostics"), "CodeAnalysis"), "UnscopedRef");
                        parameter.Attributes.Add(new AttributeSection(new ICSharpCode.Decompiler.CSharp.Syntax.Attribute { Type = type }));
                    }
                    if (method.GetSymbol() is IMethod symbol && returned.Add(((IMethod)symbol.MemberDefinition, index)))
                        changed = true;
                }
            }
        } while (changed);

        static bool Exposes(ReturnStatement statement, string? parameter, HashSet<(IMethod Method, int Index)> returned)
        {
            if (statement.Expression is not DirectionExpression { FieldDirection: FieldDirection.Ref } direction)
                return false;
            if (direction.Expression is IdentifierExpression local) return local.Identifier == parameter;
            if (direction.Expression is not InvocationExpression invocation) return false;
            var callee = invocation.Annotation<InvocationResolveResult>()?.Member as IMethod
                ?? invocation.Annotations.OfType<CallInstruction>().FirstOrDefault()?.Method
                ?? invocation.Target.GetSymbol() as IMethod;
            if (callee?.MemberDefinition is not IMethod definition) return false;
            foreach (var (argument, index) in invocation.Arguments.Select((a, i) => (a, i)))
            {
                if (argument is DirectionExpression
                    { FieldDirection: FieldDirection.Out, Expression: IdentifierExpression id }
                    && id.Identifier == parameter && returned.Contains((definition, index)))
                    return true;
            }
            return false;
        }
    }

    // A private static method returning a ref-like value can keep the caller's
    // scalar refs scoped when the body only loads or stores their values.
    // In particular, a ref offset updated while slicing a span cannot become
    // part of the returned span.
    internal static void MarkValueOnlyRefParameters(SyntaxTree tree, LanguageVersion languageVersion = LanguageVersion.Latest)
    {
        // scoped ref parameters are C# 11; dropping scoped below that
        // widens lifetime permissively and is sound for value-only use.
        if (CSharpLanguageVersions.Normalize(languageVersion) < LanguageVersion.CSharp11_0) return;
        foreach (var method in AstWalk.Collect<MethodDeclaration>(tree))
        {
            if (method.GetSymbol() is not IMethod
                { IsStatic: true, Accessibility: Accessibility.Private, ReturnType: { } returnType }
                    symbol
                || method.Body is null || returnType.GetDefinition() is not { } definition
                || !definition.IsByRefLike && definition.ReflectionName is not ("System.Span`1" or "System.ReadOnlySpan`1"))
                continue;
            foreach (var (parameter, index) in method.Parameters.Select((parameter, index) => (parameter, index)))
            {
                if (parameter.ParameterModifier != ReferenceKind.Ref || parameter.IsScopedRef)
                    continue;
                var integral = NativeEscapeSanitizer.IsIntegralPrimitive(parameter.Type);
                if (!integral && (index >= symbol.Parameters.Count
                    || (symbol.Parameters[index].Type is ByReferenceType reference ? reference.ElementType : symbol.Parameters[index].Type)
                        is not { Kind: TypeKind.Struct })) continue;
                var uses = AstWalk.Collect<IdentifierExpression>(method.Body, id => id.Identifier == parameter.Name);
                if (uses.Count != 0 && uses.All(id => integral ? IsValueUse(id) : IsValueOnlyFieldUse(id)))
                    parameter.IsScopedRef = true;
            }
        }

        static bool IsValueUse(Expression value) => value.Parent is BinaryOperatorExpression or AssignmentExpression
            or CastExpression or UnaryOperatorExpression
            { Operator: UnaryOperatorType.Plus or UnaryOperatorType.Minus or UnaryOperatorType.BitNot };

        static bool IsValueOnlyFieldUse(IdentifierExpression receiver) =>
            receiver.Parent is MemberReferenceExpression member && member.Target == receiver
            && member.GetSymbol() is IField { IsStatic: false, DeclaringType.Kind: TypeKind.Struct } field
            && field.ReturnType.GetDefinition()?.KnownTypeCode is KnownTypeCode.Byte or KnownTypeCode.SByte
                or KnownTypeCode.Int16 or KnownTypeCode.UInt16 or KnownTypeCode.Int32 or KnownTypeCode.UInt32
                or KnownTypeCode.Int64 or KnownTypeCode.UInt64
            && IsValueUse(member);
    }

    public static void RestoreDelegateReceivers(SyntaxTree tree)
    {
        var typeBuilder = new TypeSystemAstBuilder { AlwaysUseGlobal = true };
        // A method group stored into an object slot (CS0428) needs the
        // concrete delegate conversion the original code used; the method
        // signature proves Action/Func shape.
        foreach (var assign in AstWalk.Collect<AssignmentExpression>(tree))
        {
            if (assign.Operator != AssignmentOperatorType.Assign) continue;
            var slotType = assign.Left.Annotation<ResolveResult>()?.Type;
            var objectSlot = slotType?.IsKnownType(KnownTypeCode.Object) == true
                || assign.Left is IndexerExpression indexer
                    && indexer.Target?.Annotation<ResolveResult>()?.Type is { } dictType
                    && dictType.FullName.StartsWith("System.Collections.Generic.Dictionary", StringComparison.Ordinal)
                    && dictType.TypeArguments.Count == 2
                    && dictType.TypeArguments[1].IsKnownType(KnownTypeCode.Object);
            if (!objectSlot) continue;
            List<AstType> typeArgs;
            bool isVoid;
            if (assign.Right.Annotation<MethodGroupResolveResult>()?.Methods.FirstOrDefault()
                is { } method)
            {
                if (method.Parameters.Any(p => p.ReferenceKind != ReferenceKind.None)) continue;
                isVoid = method.ReturnType.IsKnownType(KnownTypeCode.Void);
                typeArgs = method.Parameters.Select(p => typeBuilder.ConvertType(p.Type)).ToList();
                if (!isVoid) typeArgs.Add(typeBuilder.ConvertType(method.ReturnType));
            }
            else
            {
                // Annotations may already be gone; a unique same-named method
                // on the enclosing type proves the signature from the AST.
                var name = assign.Right switch
                {
                    IdentifierExpression id => id.Identifier,
                    MemberReferenceExpression { Target: ThisReferenceExpression } mr => mr.MemberName,
                    _ => null,
                };
                if (name is null) continue;
                var candidates = assign.GetParent<TypeDeclaration>()?.Members
                    .OfType<MethodDeclaration>().Where(m => m.Name == name).ToList();
                if (candidates is not { Count: 1 }) continue;
                var decl = candidates[0];
                if (decl.Parameters.Any(p => p.Type is null || p.ParameterModifier != ReferenceKind.None)) continue;
                isVoid = decl.ReturnType is ICSharpCode.Decompiler.CSharp.Syntax.PrimitiveType { Keyword: "void" };
                typeArgs = decl.Parameters.Select(p => (AstType)p.Type!.Clone()).ToList();
                if (!isVoid) typeArgs.Add((AstType)decl.ReturnType.Clone());
            }
            var delegateName = isVoid ? "Action" : "Func";
            var systemType = new MemberType(new SimpleType("global"), "System") { IsDoubleColon = true };
            AstType delegateType = typeArgs.Count == 0
                ? new MemberType(systemType, delegateName)
                : new MemberType(systemType, delegateName, typeArgs);
            assign.Right.ReplaceWith(new CastExpression(delegateType, assign.Right.Clone()));
            Diagnostics.ShapeCounters.Hit("method-group:explicit-delegate-cast-object-slot");
        }
        foreach (var call in AstWalk.Collect<InvocationExpression>(tree))
        {
            // Delegate.Combine/Remove take System.Delegate, which a method group
            // cannot convert to. The first argument's concrete delegate type is
            // the conversion the original code used; restore it explicitly.
            if (call.Target is MemberReferenceExpression { MemberName: "Combine" or "Remove" } combine
                && combine.Target.Annotation<ResolveResult>()?.Type.FullName == "System.Delegate"
                && call.Arguments.Count == 2)
            {
                var first = call.Arguments.First();
                var second = call.Arguments.Last();
                var combineDelegateType = first.Annotation<ResolveResult>()?.Type;
                if (combineDelegateType is { Kind: TypeKind.Delegate }
                    && second.Annotation<MethodGroupResolveResult>() is not null)
                {
                    var conversion = new ObjectCreateExpression(
                        typeBuilder.ConvertType(combineDelegateType), new NullReferenceExpression());
                    second.ReplaceWith(conversion);
                    conversion.Arguments.Clear();
                    conversion.Arguments.Add(second);
                    Diagnostics.ShapeCounters.Hit("delegate-combine:explicit-construction");
                    continue;
                }
            }
            if (call.Target is MemberReferenceExpression { MemberName: "Invoke",
                    Target: UnaryOperatorExpression { Operator: UnaryOperatorType.NullConditional } conditional }
                && conditional.Expression.Annotation<MethodGroupResolveResult>() is not null
                && call.Annotations.OfType<CallInstruction>().FirstOrDefault() is
                    { OpCode: OpCode.CallVirt, Method: { Name: "Invoke", DeclaringType: { Kind: TypeKind.Delegate } delegateType } })
            {
                // Inlining a delegate local can leave a method group as the receiver of ?.Invoke.
                // Preserve the typed delegate conversion that made the receiver a value in IL.
                var conversion = new ObjectCreateExpression(typeBuilder.ConvertType(delegateType), conditional.Expression.Detach());
                conditional.Expression = conversion;
            }
        }
    }

    public static void Apply(SyntaxTree tree)
    {
        var typeBuilder = new TypeSystemAstBuilder { AlwaysUseGlobal = true };
        foreach (var access in AstWalk.Collect<MemberReferenceExpression>(tree))
        {
            if (access.Target is ThisReferenceExpression
                && access.Annotation<MemberResolveResult>()?.Member is IField { IsStatic: false } field
                && access.GetParent<TypeDeclaration>()?.GetSymbol() is ITypeDefinition owner
                && !Equals(owner, field.DeclaringTypeDefinition))
            {
                var hiddenByOwner = owner.Fields.Any(f => f.Name == field.Name);
                var hiddenByBase = false;
                for (var current = owner.DirectBaseTypes.FirstOrDefault(b => b.Kind == TypeKind.Class);
                    current is not null; current = current.DirectBaseTypes.FirstOrDefault(b => b.Kind == TypeKind.Class))
                {
                    if (current.GetDefinition() is not { } definition) break;
                    if (Equals(definition, field.DeclaringTypeDefinition))
                    {
                        if (hiddenByBase && (field.Accessibility == Accessibility.Public
                            || field.Accessibility is Accessibility.Internal or Accessibility.ProtectedOrInternal
                                && field.ParentModule?.AssemblyName == owner.ParentModule?.AssemblyName))
                            access.Target = new CastExpression(typeBuilder.ConvertType(current), new ThisReferenceExpression());
                        else if (hiddenByOwner && !hiddenByBase)
                            access.Target = new BaseReferenceExpression();
                        break;
                    }
                    hiddenByBase |= definition.Fields.Any(f => f.Name == field.Name);
                }
            }
            if (access.Parent is null || access.Target is null
                || access.Parent is InvocationExpression invocation && invocation.Target == access
                || !CompilePatterns.IsBooleanContext(access))
                continue;
            if (IsUniqueZeroArgMethodGroup(access, tree))
            {
                var methodCall = new InvocationExpression();
                access.ReplaceWith(methodCall);
                methodCall.Target = access;
            }
        }

        foreach (var call in AstWalk.Collect<InvocationExpression>(tree))
        {
            if (call.Target is PointerReferenceExpression pointer
                && call.Arguments.Count == 1 && call.Arguments.SingleNode() is NullReferenceExpression nullArgument
                && (call.Annotation<InvocationResolveResult>()?.Member as IMethod
                    ?? call.Annotations.OfType<CallInstruction>().FirstOrDefault()?.Method) is { } bound
                && pointer.MemberName == bound.Name)
            {
                var pointerTarget = pointer.Target;
                while (pointerTarget is ParenthesizedExpression parens) pointerTarget = parens.Expression;
                var pointerType = pointerTarget.Annotation<ResolveResult>()?.Type as PointerType;
                if (pointerType?.ElementType.GetMethods(m => m.Name == bound.Name && m.Parameters.Count == 1).ToArray()
                    is { Length: > 1 } overloads
                    && overloads.FirstOrDefault(m => Equals(m.MemberDefinition, bound.MemberDefinition)) is { } exact
                    && exact.Parameters[0] is { ReferenceKind: ReferenceKind.None, Type.IsReferenceType: true } parameter)
                    nullArgument.ReplaceWith(new CastExpression(typeBuilder.ConvertType(parameter.Type), new NullReferenceExpression()));
                continue;
            }
            if (call.Target is not MemberReferenceExpression target
                || call.Annotation<InvocationResolveResult>()?.Member is not IMethod method
                || method.Name != target.MemberName)
                continue;

            var hasMethodGroupArg = false;
            foreach (var arg in call.Arguments)
                if (arg.Annotation<MethodGroupResolveResult>() is not null) { hasMethodGroupArg = true; break; }
            if (target.TypeArguments.Count == 0
                && (hasMethodGroupArg
                    || HasUninferableTypeParameter(method, call)))
            {
                // The syntax-resolved method may carry only the open definition's type
                // parameters (the lifter's CallInstruction knows the exact instantiation
                // from the IL): prefer whichever source yields concrete arguments,
                // since an untyped lambda cannot witness them.
                var spellingSource = method.TypeArguments.Count > 0
                    && method.TypeArguments.All(t => t.Kind is not (TypeKind.Unknown or TypeKind.TypeParameter)
                        && !t.ReflectionName.Contains("<>f__AnonymousType", StringComparison.Ordinal))
                    ? method
                    : call.Annotations.OfType<CallInstruction>().FirstOrDefault()?.Method;
                if (spellingSource is { TypeArguments.Count: > 0 })
                {
                    foreach (var type in spellingSource.TypeArguments)
                        target.TypeArguments.Add(typeBuilder.ConvertType(type));
                }
            }

            var count = call.Arguments.Count;
            if (count < method.Parameters.Count && call.Arguments.All(a => a is not NamedArgumentExpression)
                && method.Parameters.Skip(count).All(p => p.IsOptional && p.HasConstantValueInSignature)
                && method.DeclaringType.GetMethods(m => m.Name == method.Name && m.IsStatic == method.IsStatic
                    && m.TypeParameters.Count == method.TypeParameters.Count).Any(other =>
                        !other.Equals(method) && other.Parameters.Count >= count
                        && other.Parameters.Skip(count).All(p => p.IsOptional)
                        && other.Parameters.Take(count).Select(p => p.Type)
                            .SequenceEqual(method.Parameters.Take(count).Select(p => p.Type))))
            {
                foreach (var parameter in method.Parameters.Skip(count))
                    call.Arguments.Add(typeBuilder.ConvertConstantValue(parameter.Type, parameter.GetConstantValue()));
            }

            var original = call.Annotations.OfType<CallInstruction>().FirstOrDefault()?.Method ?? method;
            if (count == 0 && original.Parameters.Count == 0 && !original.IsStatic
                && target.Target.Annotation<ResolveResult>()?.Type is { Kind: TypeKind.Class } receiver
                && !receiver.Equals(original.DeclaringType)
                && receiver.GetAllBaseTypes().Any(t => t.Equals(original.DeclaringType))
                && receiver.GetMethods(m => m.Name == original.Name && !m.IsStatic && m.Parameters.Count == 0)
                    .Any(m => m.DeclaringType.Equals(receiver) && !m.ReturnType.Equals(original.ReturnType)))
            {
                target.Target = new CastExpression(typeBuilder.ConvertType(original.DeclaringType), target.Target.Detach());
            }
        }
    }

    private static bool IsUniqueZeroArgMethodGroup(MemberReferenceExpression access, SyntaxTree tree)
    {
        var receiverType = CompilePatterns.InferExprType(access.Target)
            ?? access.Target.GetSymbol() switch
            {
                IVariable variable => variable.Type,
                IMember member => member.ReturnType,
                _ => null,
            };
        if (receiverType is not null)
        {
            for (var current = receiverType; current is not null;
                current = current.DirectBaseTypes.FirstOrDefault(b => b.Kind == TypeKind.Class))
            {
                var def = current.GetDefinition();
                if (def is null) break;
                var hasFieldOrProperty = def.Fields.Any(f => f.Name == access.MemberName)
                    || def.Properties.Any(p => p.Name == access.MemberName);
                if (hasFieldOrProperty) return false;
                var methods = def.Methods.Where(m => m.Name == access.MemberName).ToList();
                if (methods.Count == 0) continue;
                return methods.Count(m => !m.IsStatic && m.Parameters.Count == 0 && m.TypeParameters.Count == 0) == 1;
            }
            return false;
        }
        return HasSyntacticZeroArgMethodGroup(access, tree);
    }

    private static bool HasSyntacticZeroArgMethodGroup(MemberReferenceExpression access, SyntaxTree tree)
    {
        var typeName = SyntacticReceiverTypeName(access.Target, tree);
        if (typeName is null) return false;
        var current = tree.Descendants.OfType<TypeDeclaration>().FirstOrDefault(td => td.Name == typeName);
        while (current is not null)
        {
            if (current.Members.OfType<FieldDeclaration>().Any(f => !f.Modifiers.HasFlag(Modifiers.Static)
                    && f.Variables.Any(v => v.Name == access.MemberName))
                || current.Members.OfType<PropertyDeclaration>().Any(p => p.Name == access.MemberName))
                return false;
            var methods = current.Members.OfType<MethodDeclaration>().Where(m => m.Name == access.MemberName).ToList();
            if (methods.Count > 0)
                return methods.Count(m => !m.Modifiers.HasFlag(Modifiers.Static)
                    && m.Parameters.Count == 0 && m.TypeParameters.Count == 0) == 1;
            var baseName = current.BaseTypes.Select(t => t switch
            {
                SimpleType s => s.Identifier,
                MemberType m => m.MemberName,
                _ => null,
            }).FirstOrDefault(n => n is not null);
            current = baseName is null ? null : tree.Descendants.OfType<TypeDeclaration>().FirstOrDefault(td => td.Name == baseName);
        }
        return false;
    }

    private static string? SyntacticReceiverTypeName(Expression target, SyntaxTree tree)
    {
        if (target is ThisReferenceExpression)
            return accessEnclosingType(target);
        if (target is IdentifierExpression id)
            return LocalTypeName(target, id.Identifier);
        if (target is MemberReferenceExpression mr && mr.Target is IdentifierExpression ownerId)
        {
            var ownerType = LocalTypeName(mr.Target, ownerId.Identifier);
            if (ownerType is null) return null;
            var ownerTd = tree.Descendants.OfType<TypeDeclaration>().FirstOrDefault(td => td.Name == ownerType);
            var field = ownerTd?.Members.OfType<FieldDeclaration>()
                .FirstOrDefault(f => f.Variables.Any(v => v.Name == mr.MemberName));
            return field?.ReturnType switch
            {
                SimpleType s => s.Identifier,
                MemberType m => m.MemberName,
                _ => null,
            };
        }
        return null;

        static string? accessEnclosingType(AstNode node) =>
            node.Ancestors.OfType<TypeDeclaration>().FirstOrDefault()?.Name;

        static string? LocalTypeName(AstNode origin, string name)
        {
            for (var node = origin; node.Parent is { } parent; node = parent)
            {
                if (parent is BlockStatement block)
                {
                    foreach (var statement in block.Statements)
                    {
                        if (ReferenceEquals(statement, node)) break;
                        if (statement is VariableDeclarationStatement vds)
                        {
                            foreach (var v in vds.Variables)
                            {
                                if (v.Name == name)
                                    return vds.Type switch
                                    {
                                        SimpleType s => s.Identifier,
                                        MemberType m => m.MemberName,
                                        _ => null,
                                    };
                            }
                        }
                    }
                }
            }
            return null;
        }
    }

    private static bool HasUninferableTypeParameter(IMethod method, InvocationExpression call)
    {
        if (method.MemberDefinition is not IMethod def || def.TypeParameters.Count == 0) return false;
        var inferred = new bool[def.TypeParameters.Count];
        for (var argIndex = 0; argIndex < call.Arguments.Count; argIndex++)
        {
            var rawArg = call.Arguments.ElementAt(argIndex);
            IParameter? param = null;
            var argExpr = rawArg;
            if (rawArg is NamedArgumentExpression nae)
            {
                argExpr = nae.Expression;
                param = def.Parameters.FirstOrDefault(p => p.Name == nae.Name);
            }
            else if (argIndex < def.Parameters.Count)
            {
                // A named in-position argument does not shift the positional argument indices.
                param = def.Parameters[argIndex];
            }
            if (param is null) continue;
            while (argExpr is ParenthesizedExpression pe) argExpr = pe.Expression;
            if (argExpr is DirectionExpression de) argExpr = de.Expression;
            if (argExpr is NullReferenceExpression or DefaultValueExpression { Type: null }
                or OutVarDeclarationExpression) continue;
            // An anonymous function with no explicit parameter types cannot witness the
            // delegate type's arguments for inference (CS0411): ILSpy spells lambdas as
            // LambdaExpression and block-bodied anonymous methods as
            // AnonymousMethodExpression — both must count as non-witnessing.
            if (argExpr is AnonymousMethodExpression anonymousMethod
                && anonymousMethod.Parameters.All(parameter => parameter.Type is null)
                && param.Type.GetDelegateInvokeMethod()?.ReturnType.IsKnownType(KnownTypeCode.Void) == true)
                continue;
            if (argExpr is LambdaExpression lambda && lambda.Parameters.All(parameter => parameter.Type is null)
                && param.Type.GetDelegateInvokeMethod()?.ReturnType.IsKnownType(KnownTypeCode.Void) == true)
                continue;
            MarkReferencedMethodTypeParameters(param.Type, inferred);
        }
        return inferred.Any(static ok => !ok);
    }

    private static void MarkReferencedMethodTypeParameters(IType type, bool[] inferred)
    {
        if (type is ITypeParameter { OwnerType: SymbolKind.Method } tp && (uint)tp.Index < (uint)inferred.Length)
        {
            inferred[tp.Index] = true;
            return;
        }
        foreach (var arg in type.TypeArguments)
            MarkReferencedMethodTypeParameters(arg, inferred);
        if (type is ArrayType at) MarkReferencedMethodTypeParameters(at.ElementType, inferred);
        else if (type is ByReferenceType br) MarkReferencedMethodTypeParameters(br.ElementType, inferred);
        else if (type is PointerType pt) MarkReferencedMethodTypeParameters(pt.ElementType, inferred);
    }
}
