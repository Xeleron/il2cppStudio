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

            var argument = call.Arguments.Single();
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

    public static void RestoreDelegateReceivers(SyntaxTree tree)
    {
        var typeBuilder = new TypeSystemAstBuilder { AlwaysUseGlobal = true };
        foreach (var call in AstWalk.Collect<InvocationExpression>(tree))
        {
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
        foreach (var call in AstWalk.Collect<InvocationExpression>(tree))
        {
            if (call.Target is not MemberReferenceExpression target
                || call.Annotation<InvocationResolveResult>()?.Member is not IMethod method
                || method.Name != target.MemberName)
                continue;

            if (target.TypeArguments.Count == 0 && method.TypeArguments.Count > 0
                && method.TypeArguments.All(t => t.Kind is not (TypeKind.Unknown or TypeKind.TypeParameter)
                    && !t.ReflectionName.Contains("<>f__AnonymousType", StringComparison.Ordinal))
                && call.Arguments.Any(arg => arg.Annotation<MethodGroupResolveResult>() is not null))
            {
                foreach (var type in method.TypeArguments)
                    target.TypeArguments.Add(typeBuilder.ConvertType(type));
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
}
