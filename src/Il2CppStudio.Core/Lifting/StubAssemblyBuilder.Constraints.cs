using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Il2CppStudio.Core.Diagnostics;

namespace Il2CppStudio.Core.Lifting;

public sealed partial class StubAssemblyBuilder
{
    // A declaration containing Box<T> must satisfy Box's bounds on that
    // exact slot. Collect dependencies first, since the referenced definition
    // can come later in the module and can itself forward the parameter.
    internal static void PropagateSignatureConstraints(ModuleDefinition module)
    {
        var edges = new Dictionary<GenericParameter, HashSet<GenericParameter>>();
        foreach (var owner in module.GetAllTypes())
        {
            if (owner.GenericParameters.Count != 0)
            {
                Visit((owner.BaseType as TypeSpecification)?.Signature);
                foreach (var implemented in owner.Interfaces) Visit((implemented.Interface as TypeSpecification)?.Signature);
                foreach (var field in owner.Fields) Visit(field.Signature?.FieldType);
                foreach (var parameter in owner.GenericParameters)
                    foreach (var bound in parameter.Constraints) Visit((bound.Constraint as TypeSpecification)?.Signature);
            }
            foreach (var method in owner.Methods)
            {
                if (method.Signature is not { } signature
                    || owner.GenericParameters.Count == 0 && method.GenericParameters.Count == 0) continue;
                Visit(signature.ReturnType, method);
                foreach (var parameter in signature.ParameterTypes) Visit(parameter, method);
                foreach (var parameter in method.GenericParameters)
                    foreach (var bound in parameter.Constraints) Visit((bound.Constraint as TypeSpecification)?.Signature, method);
            }

            void Visit(TypeSignature? signature, MethodDefinition? method = null)
            {
                while (signature is TypeSpecificationSignature wrapper) signature = wrapper.BaseType;
                if (signature is not GenericInstanceTypeSignature use) return;
                foreach (var argument in use.TypeArguments) Visit(argument, method);
                if (use.GenericType is not TypeDefinition definition || definition.DeclaringModule != module
                    || definition.GenericParameters.Count != use.TypeArguments.Count) return;
                for (var i = 0; i < use.TypeArguments.Count; ++i)
                {
                    if (use.TypeArguments[i] is not GenericParameterSignature slot) continue;
                    // C# inherits constraints for overrides and explicit implementations.
                    if (slot.ParameterType == GenericParameterType.Method && method is { IsVirtual: true }) continue;
                    var scope = slot.ParameterType == GenericParameterType.Type ? owner.GenericParameters : method?.GenericParameters;
                    if (scope is null || (uint)slot.Index >= (uint)scope.Count)
                    {
                        ShapeCounters.Hit("stub:constraint:declined:scope");
                        continue;
                    }
                    var required = definition.GenericParameters[i];
                    if (!edges.TryGetValue(required, out var targets)) edges.Add(required, targets = []);
                    targets.Add(scope[slot.Index]);
                }
            }
        }

        // Only named, closed bounds have invariant meaning across scopes.
        // Never copy an open !n to an unrelated owner or replace an actual
        // concrete type argument. A finite set of bounds also handles cycles.
        var work = new Queue<(GenericParameter Source, TypeDefinition Bound)>();
        var seen = new HashSet<(GenericParameter, TypeDefinition)>();
        foreach (var source in edges.Keys)
            foreach (var constraint in source.Constraints)
                if (constraint.Constraint is TypeDefinition bound && bound.DeclaringModule == module
                    && bound.GenericParameters.Count == 0 && (bound.IsInterface || !bound.IsSealed)
                    && bound.FullName is not ("System.Object" or "System.ValueType" or "System.Array"))
                    work.Enqueue((source, bound));
                else ShapeCounters.Hit("stub:constraint:declined:unresolved-bound");

        var inferred = new Dictionary<GenericParameter, HashSet<TypeDefinition>>();
        while (work.TryDequeue(out var item))
        {
            if (!seen.Add(item) || !edges.TryGetValue(item.Source, out var targets)) continue;
            foreach (var target in targets)
            {
                if (target.Constraints.Any(c => SignatureComparer.Default.Equals(c.Constraint, item.Bound))) continue;
                if (!inferred.TryGetValue(target, out var bounds)) inferred.Add(target, bounds = []);
                if (bounds.Add(item.Bound)) work.Enqueue((target, item.Bound));
            }
        }
        foreach (var (target, bounds) in inferred)
        {
            var classes = bounds.Count(t => !t.IsInterface);
            if (classes > 1 || classes == 1 && (target.HasNotNullableValueTypeConstraint || target.HasReferenceTypeConstraint
                || target.Constraints.Any(c => c.Constraint is not TypeDefinition { IsInterface: true })))
            {
                ShapeCounters.Hit("stub:constraint:declined:conflict");
                continue;
            }
            foreach (var bound in bounds)
            {
                var position = bound.IsInterface ? target.Constraints.Count : 0;
                target.Constraints.Insert(position, new GenericParameterConstraint(bound));
                ShapeCounters.Hit(bound.IsInterface ? "stub:constraint:interface" : "stub:constraint:base");
            }
        }
    }
}
