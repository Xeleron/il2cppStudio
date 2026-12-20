using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using static Il2CppStudio.Core.Decompilation.Transforms.CompileFixups;

namespace Il2CppStudio.Core.Decompilation.Transforms.ErasedArguments;

internal static class ErasedArgumentWitnesses
{
    internal readonly record struct ReinterpretWitness(IType Original, IType Recovered, bool FromNativeBits);

    internal static void Collect(Expression rawArg, Expression? unwrappedShape, IMethod defMethod, IType paramElem,
        Func<Expression, IType?> expressionType, ICompilation? compilation, string enclosingNs,
        Dictionary<int, List<IType>> shapeCandidates, Dictionary<int, List<IType>> strongCandidates,
        ref Dictionary<AstType, ReinterpretWitness>? repairedWrappers)
    {
        var shapeExpr = unwrappedShape ?? UnwrapParens(rawArg);
        var shapeType = expressionType(shapeExpr);
        if (shapeType is not null)
        {
            for (var j = 0; j < defMethod.TypeParameters.Count; j++)
            {
                var cand = ExtractShapeCandidate(paramElem, shapeType, j);
                if (cand is null || cand.IsKnownType(KnownTypeCode.Object) || IsUnusableTypeCandidate(cand)) continue;
                if (!shapeCandidates.TryGetValue(j, out var list)) shapeCandidates[j] = list = [];
                var key = cand is ITypeParameter ctp ? $"p:{ctp.Index}:{ctp.Owner}" : cand.FullName;
                if (!list.Any(c => (c is ITypeParameter cp ? $"p:{cp.Index}:{cp.Owner}" : c.FullName) == key)) list.Add(cand);
                if (unwrappedShape is null && !HasErasedObjectTypeArgument(cand))
                {
                    if (!strongCandidates.TryGetValue(j, out var strongList)) strongCandidates[j] = strongList = [];
                    if (!strongList.Any(c => (c is ITypeParameter cp ? $"p:{cp.Index}:{cp.Owner}" : c.FullName) == key)) strongList.Add(cand);
                }
            }
        }
        if (shapeExpr is CastExpression castShape)
        {
            // Cast nodes created by earlier passes often carry no annotations;
            // the printed cast type still spells the instantiation. Align its
            // type arguments with the parameter shape's by document order.
            var paramLeaves = TypeArgumentLeaves(new TypeSystemAstBuilder().ConvertType(paramElem));
            var castLeaves = TypeArgumentLeaves(castShape.Type);
            var operandType = expressionType(castShape.Expression);
            for (var j = 0; j < defMethod.TypeParameters.Count; j++)
            {
                var tpName = defMethod.TypeParameters[j].Name;
                var k = paramLeaves.FindIndex(n => n is SimpleType { Identifier: var id } && id == tpName);
                IType? cand = k >= 0 && k < castLeaves.Count
                    ? TypeFromPrinted(castLeaves[k], compilation, enclosingNs) : null;
                // A cast to an erased instantiation (e.g. `(Action<object>)act`)
                // keeps the concrete instantiation on its operand's static type.
                if ((cand is null || cand.IsKnownType(KnownTypeCode.Object))
                    && operandType is ParameterizedType { Kind: TypeKind.Delegate } operandDelegate
                    && paramElem is ParameterizedType { Kind: TypeKind.Delegate } parameterDelegate
                    && operandDelegate.GetDefinition()?.Equals(parameterDelegate.GetDefinition()) == true)
                    cand = ExtractShapeCandidate(paramElem, operandType, j);
                if (cand is null || cand.IsKnownType(KnownTypeCode.Object) || IsUnusableTypeCandidate(cand)) continue;
                if (!shapeCandidates.TryGetValue(j, out var list)) shapeCandidates[j] = list = [];
                var key = cand is ITypeParameter ctp ? $"p:{ctp.Index}:{ctp.Owner}" : cand.FullName;
                if (!list.Any(c => (c is ITypeParameter cp ? $"p:{cp.Index}:{cp.Owner}" : c.FullName) == key)) list.Add(cand);
                if (!strongCandidates.TryGetValue(j, out var strongList)) strongCandidates[j] = strongList = [];
                if (!strongList.Any(c => (c is ITypeParameter cp ? $"p:{cp.Index}:{cp.Owner}" : c.FullName) == key)) strongList.Add(cand);
            }
        }
        // A Reinterpret<T2> argument wrapper prints the real instantiation in its
        // type argument even though its operand register is erased; aligning T2's
        // leaves against the parameter shape recovers the witness (the Cast branch
        // above does the same for cast nodes). UnwrapErasedWrapper only handles
        // Reinterpret<object>, so concrete wrappers reach here intact.
        if (shapeExpr is InvocationExpression { Target: MemberReferenceExpression { MemberName: "Reinterpret", TypeArguments.Count: 1 } rw2 } reinterpretCall
            && rw2.TypeArguments.First() is { } reinterpretType)
        {
            // Resolve via annotation first; fall back to printed leaf alignment.
            var reinterpretResolved = reinterpretType.Annotation<TypeResolveResult>()?.Type
                ?? TypeFromPrinted(reinterpretType, compilation, enclosingNs);
            var reinterpretOpenDef = reinterpretResolved;
            // An open or erased annotation (definition with its own parameters)
            // cannot witness: align the printed leaves instead.
            if (reinterpretResolved is { Kind: TypeKind.Class or TypeKind.Struct or TypeKind.Interface }
                && reinterpretResolved.GetDefinition() is { } rDef
                && rDef.TypeParameters.Count > 0
                && reinterpretResolved is not ParameterizedType)
                reinterpretResolved = null;
            if (reinterpretResolved is not null)
            {
                var recovered = RecoverConstraintErasedArguments(reinterpretResolved);
                if (reinterpretResolved is ParameterizedType && HasErasedObjectTypeArgument(reinterpretResolved)
                    && NativeIntrinsicsAst.IsTarget(rw2.Target))
                {
                    var fromNativeBits = reinterpretCall.Arguments.Count == 1
                        && UnwrapParens(reinterpretCall.Arguments.Single()) is InvocationExpression
                        { Target: MemberReferenceExpression { MemberName: "Asm" or "CallNative" } source }
                        && NativeIntrinsicsAst.IsTarget(source.Target);
                    if (fromNativeBits || !recovered.Equals(reinterpretResolved))
                        (repairedWrappers ??= [])[reinterpretType] = new(reinterpretResolved, recovered, fromNativeBits);
                }
                reinterpretResolved = recovered;
                for (var j = 0; j < defMethod.TypeParameters.Count; j++)
                {
                    var cand = ExtractShapeCandidate(paramElem, reinterpretResolved, j);
                    if (cand is null || cand.IsKnownType(KnownTypeCode.Object) || IsUnusableTypeCandidate(cand)
                        || HasErasedObjectTypeArgument(cand)) continue;
                    if (!shapeCandidates.TryGetValue(j, out var list)) shapeCandidates[j] = list = [];
                    var key = cand is ITypeParameter ctp ? $"p:{ctp.Index}:{ctp.Owner}" : cand.FullName;
                    if (!list.Any(c => (c is ITypeParameter cp ? $"p:{cp.Index}:{cp.Owner}" : c.FullName) == key)) list.Add(cand);
                    if (!strongCandidates.TryGetValue(j, out var strongList)) strongCandidates[j] = strongList = [];
                    if (!strongList.Any(c => (c is ITypeParameter cp ? $"p:{cp.Index}:{cp.Owner}" : c.FullName) == key)) strongList.Add(cand);
                }
            }
            else
            {
                var paramLeaves = TypeArgumentLeaves(new TypeSystemAstBuilder().ConvertType(paramElem));
                var reinterpretLeaves = TypeArgumentLeaves(reinterpretType);
                var openDef = reinterpretOpenDef?.GetDefinition();
                for (var j = 0; j < defMethod.TypeParameters.Count; j++)
                {
                    var tpName = defMethod.TypeParameters[j].Name;
                    var k = paramLeaves.FindIndex(n => n is SimpleType { Identifier: var id } && id == tpName);
                    if (k < 0 || k >= reinterpretLeaves.Count) continue;
                    var cand = TypeFromPrinted(reinterpretLeaves[k], compilation, enclosingNs);
                    if ((cand is null || cand.IsKnownType(KnownTypeCode.Object)) && openDef is not null)
                    {
                        // An erased object argument to a generic definition whose parameter
                        // has a single class/interface bound is that bound's placeholder.
                        var topArgs = reinterpretType switch
                        {
                            SimpleType { TypeArguments.Count: > 0 } st => st.TypeArguments,
                            MemberType { TypeArguments.Count: > 0 } mt => mt.TypeArguments,
                            _ => null,
                        };
                        var topResolved = topArgs is not null && topArgs.Count == openDef.TypeParameters.Count
                            && k < openDef.TypeParameters.Count && topArgs.ElementAt(k) is { } topArg
                            ? TypeFromPrinted(topArg, compilation, enclosingNs) : null;
                        if (topArgs is not null && topArgs.Count == openDef.TypeParameters.Count
                            && k < openDef.TypeParameters.Count
                            && (topResolved is null || topResolved.IsKnownType(KnownTypeCode.Object)))
                        {
                            if (SingleConstraintBound(openDef.TypeParameters[k]) is { } bound) cand = bound;
                        }
                    }
                    if (cand is null || cand.IsKnownType(KnownTypeCode.Object) || IsUnusableTypeCandidate(cand)) continue;
                    if (!shapeCandidates.TryGetValue(j, out var list)) shapeCandidates[j] = list = [];
                    var key = cand is ITypeParameter ctp ? $"p:{ctp.Index}:{ctp.Owner}" : cand.FullName;
                    if (!list.Any(c => (c is ITypeParameter cp ? $"p:{cp.Index}:{cp.Owner}" : c.FullName) == key)) list.Add(cand);
                    if (!strongCandidates.TryGetValue(j, out var strongList)) strongCandidates[j] = strongList = [];
                    if (!strongList.Any(c => (c is ITypeParameter cp ? $"p:{cp.Index}:{cp.Owner}" : c.FullName) == key)) strongList.Add(cand);
                }
            }
        }
        // The witness may sit inside a lambda argument: a delegate body that casts its
        // receiver to the instantiation's type (a `ChildMenuWindow`-typed window cast to
        // the concrete window type before calling its members) pins the type parameter
        // even when the lifted signature itself carries no trace of it.
        var witnessLambdas = new List<AstNode>();
        if (shapeExpr is LambdaExpression or AnonymousMethodExpression) witnessLambdas.Add(shapeExpr);
        witnessLambdas.AddRange(shapeExpr.Descendants.OfType<LambdaExpression>());
        witnessLambdas.AddRange(shapeExpr.Descendants.OfType<AnonymousMethodExpression>());

        foreach (var witnessLambda in witnessLambdas.Distinct())
        {
            var lambdaCasts = witnessLambda.Descendants.OfType<CastExpression>().ToList();
            // Only a cast whose target satisfies some type parameter's
            // constraints can witness that parameter; other casts in the
            // body (numeric, unrelated) are noise.
            for (var j = 0; j < defMethod.TypeParameters.Count; j++)
            {
                var typeParam = defMethod.TypeParameters[j];
                // A cast inside a delegate body only pins T when a concrete
                // constraint restricts T; an unconstrained parameter could be
                // any of the body's incidental casts (e.g. a numeric conversion).
                if (!typeParam.DirectBaseTypes.Any(b => !b.IsKnownType(KnownTypeCode.Object))) continue;
                var fitting = lambdaCasts
                    .Select(c => c.Type.Annotation<TypeResolveResult>()?.Type
                        ?? TypeFromPrinted(c.Type, compilation, enclosingNs)
                        ?? TypeFromPrinted((c.Type as ComposedType)?.BaseType ?? c.Type, compilation, enclosingNs))
                    .Where(c => c is not null && !c.IsKnownType(KnownTypeCode.Object)
                        && c.Kind is TypeKind.Class or TypeKind.Struct or TypeKind.Interface
                        && CandidateFits(c, typeParam))
                    .DistinctBy(c => c!.FullName)
                    .ToList();
                if (fitting.Count == 1 && fitting[0] is { } nestedType)
                {
                    var cand = nestedType;
                    if (cand.IsKnownType(KnownTypeCode.Object) || IsUnusableTypeCandidate(cand)) continue;
                    if (!shapeCandidates.TryGetValue(j, out var list)) shapeCandidates[j] = list = [];
                    var key = cand is ITypeParameter ctp ? $"p:{ctp.Index}:{ctp.Owner}" : cand.FullName;
                    if (!list.Any(c => (c is ITypeParameter cp ? $"p:{cp.Index}:{cp.Owner}" : c.FullName) == key)) list.Add(cand);
                }
            }
        }
    }

    private static bool HasErasedObjectTypeArgument(IType type) =>
        type.IsKnownType(KnownTypeCode.Object) || type.TypeArguments.Any(HasErasedObjectTypeArgument);

    internal static bool RetargetErasedReinterpret(Expression argument, IType formal, IType target,
        Dictionary<AstType, ReinterpretWitness>? repairedWrappers)
    {
        if (repairedWrappers is null || UnwrapParens(argument) is not InvocationExpression { Arguments.Count: 1,
                Target: MemberReferenceExpression { MemberName: "Reinterpret", TypeArguments.Count: 1 } member }
            || !repairedWrappers.TryGetValue(member.TypeArguments.Single(), out var witness) || witness.Original.Equals(target)
            || (!witness.Recovered.Equals(target) && (!witness.FromNativeBits || !CanRefineErasedLeaves(witness.Original, formal, target)))) return false;
        var typeArgument = member.TypeArguments.Single();
        typeArgument.ReplaceWith(new TypeSystemAstBuilder().ConvertType(target));
        return true;
    }

    private static bool CanRefineErasedLeaves(IType original, IType formal, IType target)
    {
        if (original.Equals(target)) return true;
        if (formal is ITypeParameter { Owner: IMethod }) return original.IsKnownType(KnownTypeCode.Object);
        if (original is not ParameterizedType || formal is not ParameterizedType || target is not ParameterizedType
            || original.GetDefinition() is not { } definition || !definition.Equals(formal.GetDefinition())
            || !definition.Equals(target.GetDefinition()) || original.TypeArguments.Count != formal.TypeArguments.Count
            || formal.TypeArguments.Count != target.TypeArguments.Count) return false;
        for (var index = 0; index < original.TypeArguments.Count; index++)
        {
            if (!CanRefineErasedLeaves(original.TypeArguments[index], formal.TypeArguments[index], target.TypeArguments[index])) return false;
        }
        return true;
    }

    private static IType? SingleConstraintBound(ITypeParameter param)
    {
        if (param.HasValueTypeConstraint) return null;
        var bounds = param.DirectBaseTypes
            .Where(b => !b.IsKnownType(KnownTypeCode.Object)
                && b.Kind is TypeKind.Class or TypeKind.Interface
                && b.FullName is not ("System.ValueType" or "System.Enum"))
            .DistinctBy(b => b.FullName).ToList();
        return bounds.Count == 1 && CandidateFits(bounds[0], param) ? bounds[0] : null;
    }

    private static IType RecoverConstraintErasedArguments(IType type)
    {
        if (type is not ParameterizedType pt || pt.GetDefinition() is not { } def
            || def.TypeParameters.Count != pt.TypeArguments.Count) return type;
        var args = pt.TypeArguments.ToArray();
        var changed = false;
        for (var i = 0; i < args.Length; i++)
        {
            var updated = RecoverConstraintErasedArguments(args[i]);
            if (updated.IsKnownType(KnownTypeCode.Object) && SingleConstraintBound(def.TypeParameters[i]) is { } bound)
                updated = bound;
            if (!ReferenceEquals(updated, args[i]) && !updated.Equals(args[i])) { args[i] = updated; changed = true; }
        }
        return changed ? new ParameterizedType(def, args) : type;
    }

    internal static bool CandidateFits(IType candidate, ITypeParameter param)
    {
        if (IsUnusableTypeCandidate(candidate) || ContainsManagedReference(candidate)) return false;
        if (param.HasReferenceTypeConstraint && candidate.IsReferenceType != true) return false;
        if (param.HasValueTypeConstraint && candidate.IsReferenceType == true) return false;
        foreach (var b in param.DirectBaseTypes)
        {
            if (b.IsKnownType(KnownTypeCode.Object)) continue;
            if (candidate.Equals(b)) continue;
            if (!candidate.GetAllBaseTypes().Any(bt => bt.Equals(b) || bt.FullName == b.FullName)) return false;
        }
        return true;
    }

    private static bool ContainsManagedReference(IType type) =>
        type is ByReferenceType || type.TypeArguments.Any(ContainsManagedReference);

    private static List<AstType> TypeArgumentLeaves(AstType t) =>
        t.Descendants.OfType<AstType>().Where(n =>
            (n.Parent is SimpleType st && st.TypeArguments.Any(x => ReferenceEquals(x, n)))
            || (n.Parent is MemberType mt && mt.TypeArguments.Any(x => ReferenceEquals(x, n)))).ToList();

    private static IType? ExtractShapeCandidate(IType paramShape, IType argShape, int index)
    {
        if (paramShape is ITypeParameter tp && tp.Index == index) return argShape;
        if (paramShape is ByReferenceType br)
            return ExtractShapeCandidate(br.ElementType, argShape is ByReferenceType abr ? abr.ElementType : argShape, index);
        if (paramShape is ParameterizedType pp && argShape is ParameterizedType pa
            && pp.TypeArguments.Count == pa.TypeArguments.Count)
        {
            for (var k = 0; k < pp.TypeArguments.Count; k++)
            {
                var r = ExtractShapeCandidate(pp.TypeArguments[k], pa.TypeArguments[k], index);
                if (r is not null) return r;
            }
        }
        return null;
    }
}
