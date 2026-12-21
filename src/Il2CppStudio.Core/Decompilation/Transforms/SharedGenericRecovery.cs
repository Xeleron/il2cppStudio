using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>
/// IL2CPP shares one native body between every reference-type instantiation of a generic type or method, so lifted IL
/// frequently names an instantiation filled with <c>System.Object</c> where the IL2CPP source used a concrete type.
/// Such instantiations fail constraint checks (CS0311) and inherited protected access (CS1540). This pass recovers the
/// concrete type arguments from the two places the real ones survive:
/// <list type="bullet">
/// <item>the enclosing type's own instantiation of the same generic definition (self-typed state machines, base types),</item>
/// <item><c>Unsafe.As&lt;Real&lt;A&gt;, Shared&lt;object&gt;&gt;(ref value)</c> at generic call sites (shared method arguments).</item>
/// </list>
/// </summary>
public static class SharedGenericRecovery
{
    public static void Apply(SyntaxTree tree, ICompilation? compilation = null)
    {
        foreach (var td in AstWalk.Collect<TypeDeclaration>(tree))
            if (td.Parent is not TypeDeclaration)
                VisitType(td);
        RestoreConstrainedReceiverCasts(tree);
        RestoreConstructorArgumentTypes(tree);
        RestoreExplicitGenericArgumentCasts(tree);
        RestoreErasedArgumentCasts(tree);
        RewriteSharedCallSites(tree);
        RecoverConstrainedInstantiations(tree);
        RecoverViolatedConstraintTypeArguments(tree, compilation);
        // Late B12 sweep: the earlier sub-passes (in particular the receiver-cast
        // and erased-cast restorations above, and passes inside CompileFixups
        // that concretize a Reinterpret carrier) can mint the concrete carrier
        // instantiation only after the first RepairErasedArguments call has run.
        // Re-run the first-half alignment on every remaining Unsafe.As so the
        // concretized carrier can supply TFrom. Idempotent: a repaired first
        // half is no longer object, so the gate skips it.
        {
            var enclosingNsLate = AstWalk.Collect<NamespaceDeclaration>(tree).FirstOrDefault()?.Name ?? "";
            foreach (var inv in AstWalk.Collect<InvocationExpression>(tree))
            {
                if (inv.Target is MemberReferenceExpression { MemberName: "As", TypeArguments.Count: 2 })
                    AlignUnsafeAsTypeArguments(inv, compilation, enclosingNsLate);
            }
        }
    }

    /// <summary>
    /// A constraint bound used as a type argument (an interface or abstract class under a
    /// <c>new()</c> constraint) does not bind (CS0310). When the enclosing type or the member's own
    /// casts name a concrete implementation of that bound that satisfies every constraint, that
    /// implementation is the type argument the shared generic code was erased from.
    /// </summary>
    private static void RecoverViolatedConstraintTypeArguments(SyntaxTree tree, ICompilation? compilation)
    {
        var enclosingNs = AstWalk.Collect<NamespaceDeclaration>(tree).FirstOrDefault()?.Name ?? "";
        IType? Resolve(AstType type)
        {
            var annotated = type.Annotation<TypeResolveResult>()?.Type;
            if (annotated is { Kind: not TypeKind.Unknown }) return annotated;
            if (type is SimpleType { TypeArguments.Count: 0 } tpSimple && !string.IsNullOrEmpty(tpSimple.Identifier))
            {
                for (AstNode? n = type.Parent; n is not null; n = n.Parent)
                {
                    if (n is MethodDeclaration md
                        && (md.GetSymbol() as IMethod)?.TypeParameters.FirstOrDefault(p => p.Name == tpSimple.Identifier) is { } mtp)
                        return mtp;
                    if (n is TypeDeclaration td
                        && (td.GetSymbol() as ITypeDefinition)?.TypeParameters.FirstOrDefault(p => p.Name == tpSimple.Identifier) is { } ttp)
                        return ttp;
                }
            }
            return compilation is null ? null : CompileFixups.TypeFromPrinted(type, compilation, enclosingNs);
        }

        IMethod? ResolveCalledMethod(MemberReferenceExpression mr)
        {
            var called = (mr.GetSymbol() as IMethod)
                ?? (mr.Parent?.Annotation<InvocationResolveResult>()?.Member as IMethod)
                ?? mr.Parent?.Annotations.OfType<ICSharpCode.Decompiler.IL.CallInstruction>().FirstOrDefault()?.Method;
            if (called is not null) return called;
            IType? receiverType = mr.Target switch
            {
                TypeReferenceExpression tre => Resolve(tre.Type),
                IdentifierExpression id => Resolve(new SimpleType(id.Identifier)),
                _ => mr.Target.Annotation<ResolveResult>()?.Type
                    ?? Resolve(new SimpleType(mr.Target.ToString())),
            };
            if (receiverType is null) return null;
            var candidates = receiverType.GetMethods(m => m.Name == mr.MemberName
                && m.TypeParameters.Count == mr.TypeArguments.Count).ToList();
            if (mr.Parent is InvocationExpression invCall)
            {
                var arityMatches = candidates.Where(m => m.Parameters.Count >= invCall.Arguments.Count
                    && m.Parameters.Skip(invCall.Arguments.Count).All(p => p.IsOptional)).ToList();
                candidates = arityMatches;
            }
            return candidates.Count == 1 ? candidates[0] : null;
        }

        bool HasNonObjectConstraint(ITypeParameter param) =>
            param.HasReferenceTypeConstraint || param.HasValueTypeConstraint || param.HasDefaultConstructorConstraint
            || param.DirectBaseTypes.Any(b => !b.IsKnownType(KnownTypeCode.Object));

        var sites = new List<(AstNode Node, AstNodeCollection<AstType> Args, ITypeParameter Param, int Index, IType ArgType,
            TypeDeclaration? Containing)>();
        void CollectSite(AstNode node, AstNodeCollection<AstType> args, IReadOnlyList<ITypeParameter> parameters)
        {
            if (parameters.Count != args.Count) return;
            for (var i = 0; i < args.Count; i++)
            {
                var param = parameters[i];
                var argType = Resolve(args.ElementAt(i));
                if (argType is null || argType.Kind == TypeKind.Unknown) continue;
                if (!param.HasDefaultConstructorConstraint)
                {
                    if ((!argType.IsKnownType(KnownTypeCode.Object) && argType.Kind != TypeKind.TypeParameter) || !HasNonObjectConstraint(param)) continue;
                }
                if (SatisfiesConstraints(argType, param)) continue;
                if (argType.Kind is not (TypeKind.Interface or TypeKind.TypeParameter) && argType.GetDefinition()?.IsAbstract != true
                    && !argType.IsKnownType(KnownTypeCode.Object))
                    continue;
                sites.Add((node, args, param, i, argType, node.GetParent<TypeDeclaration>()));
            }
        }
        foreach (var node in AstWalk.Collect<AstType>(tree))
        {
            switch (node)
            {
                case SimpleType { TypeArguments.Count: > 0 } st:
                {
                    var def = st.Annotation<TypeResolveResult>()?.Type?.GetDefinition()
                        ?? (compilation is null ? null : CompileFixups.TypeFromPrinted(st, compilation, enclosingNs)?.GetDefinition());
                    if (def is not null) CollectSite(node, st.TypeArguments, def.TypeParameters);
                    break;
                }
                case MemberType { TypeArguments.Count: > 0 } mt:
                {
                    var def = mt.Annotation<TypeResolveResult>()?.Type?.GetDefinition()
                        ?? (compilation is null ? null : CompileFixups.TypeFromPrinted(mt, compilation, enclosingNs)?.GetDefinition());
                    if (def is not null) CollectSite(node, mt.TypeArguments, def.TypeParameters);
                    break;
                }
            }
        }
        foreach (var mr in AstWalk.Collect<MemberReferenceExpression>(tree))
        {
            if (mr.TypeArguments.Count == 0 || mr.Parent is not InvocationExpression) continue;
            var called = ResolveCalledMethod(mr);
            if (called is not null) CollectSite(mr, mr.TypeArguments, called.TypeParameters);
        }
        foreach (var id in AstWalk.Collect<IdentifierExpression>(tree))
        {
            if (id.TypeArguments.Count == 0 || id.Parent is not InvocationExpression inv) continue;
            var called = (id.GetSymbol() as IMethod)
                ?? (inv.Annotation<InvocationResolveResult>()?.Member as IMethod)
                ?? inv.Annotations.OfType<ICSharpCode.Decompiler.IL.CallInstruction>().FirstOrDefault()?.Method;
            if (called is null && id.GetParent<TypeDeclaration>()?.GetSymbol() is IType enclosingType)
            {
                var candidates = enclosingType.GetMethods(m => m.Name == id.Identifier
                    && m.TypeParameters.Count == id.TypeArguments.Count
                    && m.Parameters.Count >= inv.Arguments.Count
                    && m.Parameters.Skip(inv.Arguments.Count).All(p => p.IsOptional)).ToList();
                if (candidates.Count == 1) called = candidates[0];
            }
            if (called is not null) CollectSite(id, id.TypeArguments, called.TypeParameters);
        }
        if (sites.Count == 0) return;

        var builder = new TypeSystemAstBuilder { AlwaysUseGlobal = true };
        var replacements = new Dictionary<(AstNode Node, int Index), IType>();
        foreach (var group in sites.GroupBy(s => (s.Containing, Member: s.Node.GetParent<EntityDeclaration>())))
        {
            var (scope, member) = group.Key;
            var selfCandidates = new List<IType>();
            var candidateTypes = new List<IType>();
            if (scope is not null)
            {
                if (scope.GetSymbol() is ITypeDefinition selfDefEarly)
                {
                    foreach (var tp in selfDefEarly.TypeParameters)
                    {
                        selfCandidates.Add(tp);
                        candidateTypes.Add(tp);
                    }
                }
                if (scope.GetSymbol() is IType selfType)
                {
                    selfCandidates.Add(selfType);
                    candidateTypes.Add(selfType);
                }
                if (scope.GetSymbol() is ITypeDefinition selfDef)
                {
                    for (var baseType = selfDef.DirectBaseTypes.FirstOrDefault(b => b.Kind == TypeKind.Class);
                         baseType is not null;
                         baseType = baseType.DirectBaseTypes.FirstOrDefault(b => b.Kind == TypeKind.Class))
                    {
                        selfCandidates.Add(baseType);
                        candidateTypes.Add(baseType);
                    }
                }
                foreach (var child in member is TypeDeclaration or null ? Enumerable.Empty<AstNode>() : member.Descendants)
                {
                    if (child.GetParent<EntityDeclaration>() != member) continue;
                    AstType? referenced = child switch
                    {
                        CastExpression cast => cast.Type,
                        ObjectCreateExpression create => create.Type,
                        DefaultValueExpression dv => dv.Type,
                        AsExpression asExpr => asExpr.Type,
                        IsExpression isExpr => isExpr.Type,
                        VariableDeclarationStatement vds => vds.Type,
                        ParameterDeclaration pd => pd.Type,
                        FieldDeclaration fd => fd.ReturnType,
                        TypeReferenceExpression tre => tre.Type,
                        IdentifierExpression id => null,
                        _ => null,
                    };
                    if (child is IdentifierExpression candId && candId.Annotation<ResolveResult>()?.Type is { } idType)
                    {
                        candidateTypes.Add(idType);
                        if (idType is ParameterizedType idPt)
                            candidateTypes.AddRange(idPt.TypeArguments);
                    }
                    if (referenced is null) continue;
                    var resolved = Resolve(referenced);
                    if (resolved is not null)
                    {
                        candidateTypes.Add(resolved);
                        if (resolved is ParameterizedType resPt)
                            candidateTypes.AddRange(resPt.TypeArguments);
                    }
                }
            }
            foreach (var site in group)
            {
                if (site.Node.Parent is CastExpression siteCast && siteCast.Type == site.Node)
                {
                    Expression inner = siteCast.Expression;
                    while (inner is ParenthesizedExpression pe) inner = pe.Expression;
                    if (inner is CastExpression { Type: PrimitiveType { Keyword: "object" }, Expression: { } unboxed })
                    {
                        inner = unboxed;
                        while (inner is ParenthesizedExpression pe2) inner = pe2.Expression;
                    }
                    var castSrc = inner.Annotation<ResolveResult>()?.Type
                        ?? inner.Annotation<LocalResolveResult>()?.Type;
                    if (castSrc is not null && SatisfiesConstraints(castSrc, site.Param) && IsAssignableToBound(castSrc, site.ArgType))
                    {
                        replacements[(site.Node, site.Index)] = castSrc;
                        continue;
                    }
                }
                // The enclosing type (or a base type) is the strongest witness for a self-typed
                // state machine or display class; prefer it over incidental local types.
                var preferred = selfCandidates.FirstOrDefault(c =>
                    SatisfiesConstraints(c, site.Param) && IsAssignableToBound(c, site.ArgType));
                if (preferred is not null)
                {
                    replacements[(site.Node, site.Index)] = preferred;
                    continue;
                }
                var matching = candidateTypes
                    .Where(c => SatisfiesConstraints(c, site.Param))
                    .Where(c => IsAssignableToBound(c, site.ArgType))
                    .Distinct().ToArray();
                if (matching is [var replacement])
                    replacements[(site.Node, site.Index)] = replacement;
                else if (matching.Length > 1
                    && matching.Where(c => c.Kind != TypeKind.Interface && c.GetDefinition()?.IsAbstract != true).ToArray() is [var concrete])
                    replacements[(site.Node, site.Index)] = concrete;
            }
        }
        foreach (var site in sites)
        {
            if (!replacements.TryGetValue((site.Node, site.Index), out var replacement)) continue;
            var argNode = site.Args.ElementAt(site.Index);
            if (argNode.Parent is null) continue;
            argNode.ReplaceWith(builder.ConvertType(replacement));
            site.Node.RemoveAnnotations<TypeResolveResult>();
            if (site.Node is MemberReferenceExpression or IdentifierExpression) site.Node.RemoveAnnotations<ResolveResult>();
        }

        static bool IsAssignableToBound(IType candidate, IType bound)
        {
            if (bound.IsKnownType(KnownTypeCode.Object) || bound.Kind == TypeKind.TypeParameter) return true;
            if (candidate.Equals(bound)) return false;
            if (bound.Kind == TypeKind.Interface || bound.GetDefinition()?.IsAbstract == true)
                return candidate.GetAllBaseTypes().Any(bt => bt.Equals(bound)
                    || bt.GetDefinition()?.Equals(bound.GetDefinition()) == true
                        && TypeArgumentsEqual(bt, bound));
            return false;
        }
    }

    // A printed concrete method type argument determines the exact parameter
    // type for M<T>(T). The shared body may still box a correctly typed value
    // into the erased object carrier before passing it to that parameter.
    private static void RestoreExplicitGenericArgumentCasts(SyntaxTree tree)
    {
        foreach (var call in AstWalk.Collect<InvocationExpression>(tree))
        {
            if (call.Target is not MemberReferenceExpression { TypeArguments.Count: 1 } target
                || !call.Arguments.Any(a => a is InvocationExpression
                    { Target: MemberReferenceExpression { MemberName: "Reinterpret", TypeArguments.Count: 1 } }))
                continue;
            var original = call.Annotation<InvocationResolveResult>()?.Member as IMethod
                ?? target.GetSymbol() as IMethod
                ?? call.Annotations.OfType<ICSharpCode.Decompiler.IL.CallInstruction>().FirstOrDefault()?.Method;
            if (original?.MemberDefinition is not IMethod method || method.TypeParameters.Count != 1
                || call.Arguments.Count > method.Parameters.Count || call.Arguments.Any(a => a is NamedArgumentExpression))
                continue;
            var printedType = target.TypeArguments.Single();
            foreach (var (argument, index) in call.Arguments.Select((a, i) => (a, i)).ToArray())
            {
                if (!Equals(method.Parameters[index].Type, method.TypeParameters[0])
                    || argument is not InvocationExpression
                        { Target: MemberReferenceExpression { MemberName: "Reinterpret", TypeArguments.Count: 1 } shim, Arguments.Count: 1 } wrapper
                    || shim.TypeArguments.Single() is not PrimitiveType { Keyword: "object" }
                    || shim.Target.ToString() is not ("NativeIntrinsics" or "Il2CppStudio.Native.NativeIntrinsics"))
                    continue;
                var value = wrapper.Arguments.Single();
                if (value.Annotation<ResolveResult>()?.Type is not { } concrete) continue;
                var equalType = Equals(printedType.Annotation<TypeResolveResult>()?.Type, concrete)
                    || printedType is PrimitiveType primitive && concrete.GetDefinition() is { } definition
                        && KnownTypeReference.GetCSharpNameByTypeCode(definition.KnownTypeCode) == primitive.Keyword;
                if (equalType) wrapper.ReplaceWith(value.Detach());
            }
        }
    }

    // A concrete invariant argument such as Holder<Item> proves T in a call to
    // Apply<T>(Holder<T>, T). Remove an erased object cast on the companion
    // argument only when that argument already has the proven type.
    private static void RestoreErasedArgumentCasts(SyntaxTree tree)
    {
        foreach (var invocation in AstWalk.Collect<InvocationExpression>(tree))
        {
            if (invocation.Target is not MemberReferenceExpression target
                || target.TypeArguments.Count > 1
                || target.TypeArguments.Count == 1 && !IsObject(target.TypeArguments.Single())
                || !invocation.Arguments.Any(a => ErasedValue(ArgExpr(a)) != ArgExpr(a)))
                continue;
            var resolved = invocation.Annotation<InvocationResolveResult>()?.Member as IMethod
                ?? target.GetSymbol() as IMethod
                ?? invocation.Annotations.OfType<ICSharpCode.Decompiler.IL.CallInstruction>().FirstOrDefault()?.Method;
            if (resolved?.MemberDefinition is not IMethod method || method.TypeParameters.Count != 1
                || method.Parameters.Count < invocation.Arguments.Count)
                continue;

            var typeParameter = method.TypeParameters[0];
            var arguments = invocation.Arguments.ToArray();
            var matchedParams = new IParameter?[arguments.Length];
            var hasNamed = false;
            var mismatch = false;
            for (var i = 0; i < arguments.Length; i++)
            {
                if (arguments[i] is NamedArgumentExpression named)
                {
                    hasNamed = true;
                    matchedParams[i] = method.Parameters.FirstOrDefault(p => p.Name == named.Name);
                    if (matchedParams[i] is null) { mismatch = true; break; }
                }
                else if (i < method.Parameters.Count)
                {
                    matchedParams[i] = method.Parameters[i];
                }
                else
                {
                    mismatch = true;
                    break;
                }
            }
            if (mismatch) continue;

            IType? inferred = null;
            for (var i = 0; i < arguments.Length; i++)
            {
                if (matchedParams[i]!.Type is not ParameterizedType formal
                    || formal.GetDefinition() is not { Kind: TypeKind.Class or TypeKind.Struct or TypeKind.Delegate } owner
                    || formal.TypeArguments.Count != 1 || !IsMethodTypeParam(formal.TypeArguments[0], typeParameter)
                    || ArgumentType(ErasedValue(ArgExpr(arguments[i]))) is not ParameterizedType actual
                    || !Equals(actual.GetDefinition(), owner))
                    continue;
                var concrete = actual.TypeArguments[0];
                if (concrete.Kind is TypeKind.Unknown or TypeKind.TypeParameter || concrete.IsKnownType(KnownTypeCode.Object))
                    continue;
                if (inferred is not null && !inferred.Equals(concrete)) { inferred = null; break; }
                inferred = concrete;
            }
            if (inferred is null) continue;

            // Static storage on a shared generic owner can retain its object
            // instantiation even when the companion value supplies the owner.
            if (!hasNamed && method.Parameters.Count == arguments.Length
                && inferred is ParameterizedType shared && shared.TypeArguments.Any(t => t.IsKnownType(KnownTypeCode.Object))
                && RestoreStaticStorageArgument(method, arguments, typeParameter, shared))
                continue;

            var replacements = new List<(Expression Argument, Expression Value)>();
            var compatible = true;
            for (var i = 0; i < arguments.Length; i++)
            {
                var argExpr = ArgExpr(arguments[i]);
                var value = ErasedValue(argExpr);
                var formal = matchedParams[i]!.Type;
                var actual = ArgumentType(value);
                var replace = value != argExpr && (
                    IsMethodTypeParam(formal, typeParameter) && Equals(actual, inferred)
                    || formal is ParameterizedType container && actual is ParameterizedType closed
                    && Equals(container.GetDefinition(), closed.GetDefinition())
                    && container.TypeArguments.Count == 1 && IsMethodTypeParam(container.TypeArguments[0], typeParameter)
                    && Equals(closed.TypeArguments[0], inferred));
                if (replace)
                {
                    replacements.Add((argExpr, value));
                    continue;
                }
                if (!MentionsMethodTypeParameter(formal, typeParameter)) continue;
                // A companion argument that is not rewritten must already bind/promote to the inferred type;
                // otherwise removing the erased casts on the other arguments breaks inference (CS0411) or
                // conversion, e.g. `Add<T>(List<T>, T)` with `(List<object>)(object)list` and `default(object)`.
                if (compatible && argExpr is (NullReferenceExpression or DefaultValueExpression { Type: null }))
                {
                    var expectedIsReference = IsMethodTypeParam(formal, typeParameter)
                        ? inferred.IsReferenceType == true || NullableType.IsNullable(inferred)
                        : formal.IsReferenceType == true || NullableType.IsNullable(formal);
                    if (expectedIsReference) continue;
                }
                if (!MatchesInferredType(ArgumentType(argExpr), formal, inferred, typeParameter))
                {
                    compatible = false;
                    break;
                }
            }
            if (!compatible || replacements.Count == 0) continue;
            foreach (var (argument, value) in replacements)
                argument.ReplaceWith(value.Detach());
            if (target.TypeArguments.Count == 1)
                target.TypeArguments.Clear();
        }

        static bool IsMethodTypeParam(IType type, ITypeParameter expected) =>
            type is ITypeParameter tp && tp.OwnerType == expected.OwnerType && tp.Index == expected.Index;

        static bool MentionsMethodTypeParameter(IType type, ITypeParameter expected)
        {
            if (IsMethodTypeParam(type, expected)) return true;
            foreach (var arg in type.TypeArguments)
                if (MentionsMethodTypeParameter(arg, expected)) return true;
            return type switch
            {
                ArrayType at => MentionsMethodTypeParameter(at.ElementType, expected),
                ByReferenceType br => MentionsMethodTypeParameter(br.ElementType, expected),
                PointerType pt => MentionsMethodTypeParameter(pt.ElementType, expected),
                _ => false,
            };
        }

        static bool MatchesInferredType(IType? actual, IType formal, IType inferred, ITypeParameter expected)
        {
            if (IsMethodTypeParam(formal, expected))
                return actual is not null && Equals(actual, inferred);
            if (formal is ParameterizedType pf && actual is ParameterizedType pa
                && pf.TypeArguments.Count == pa.TypeArguments.Count
                && Equals(pf.GetDefinition(), pa.GetDefinition()))
            {
                for (var k = 0; k < pf.TypeArguments.Count; k++)
                    if (!MatchesInferredType(pa.TypeArguments[k], pf.TypeArguments[k], inferred, expected)) return false;
                return true;
            }
            if (formal is ArrayType fa && actual is ArrayType aa)
                return MatchesInferredType(aa.ElementType, fa.ElementType, inferred, expected);
            if (formal is ByReferenceType fb && actual is ByReferenceType ab)
                return MatchesInferredType(ab.ElementType, fb.ElementType, inferred, expected);
            if (formal is PointerType fp && actual is PointerType ap)
                return MatchesInferredType(ap.ElementType, fp.ElementType, inferred, expected);
            return !MentionsMethodTypeParameter(formal, expected);
        }

        static Expression ArgExpr(Expression argument) =>
            argument is NamedArgumentExpression named ? named.Expression : argument;

        static Expression ErasedValue(Expression argument)
        {
            while (true)
            {
                if (argument is ParenthesizedExpression paren)
                {
                    argument = paren.Expression;
                    continue;
                }
                if (argument is CastExpression { Type: PrimitiveType { Keyword: "object" } } boxed)
                {
                    argument = boxed.Expression;
                    continue;
                }
                if (argument is CastExpression outerCast && IsErasedSingleArgCast(outerCast))
                {
                    argument = outerCast.Expression;
                    continue;
                }
                if (argument is InvocationExpression
                    { Target: MemberReferenceExpression { MemberName: "Reinterpret", TypeArguments.Count: 1 } shim, Arguments.Count: 1 } read
                    && shim.Target.ToString() is "NativeIntrinsics" or "Il2CppStudio.Native.NativeIntrinsics"
                    && shim.TypeArguments.Single().Annotation<TypeResolveResult>()?.Type is ParameterizedType erased
                    && erased.TypeArguments.Count == 1 && erased.TypeArguments[0].IsKnownType(KnownTypeCode.Object))
                {
                    argument = read.Arguments.Single();
                    continue;
                }
                return argument;
            }
        }

        static bool IsErasedSingleArgCast(CastExpression cast)
        {
            if (cast.Type.Annotation<TypeResolveResult>()?.Type is ParameterizedType pt
                && pt.TypeArguments.Count == 1 && pt.TypeArguments[0].IsKnownType(KnownTypeCode.Object))
                return true;
            if (cast.Annotation<ResolveResult>()?.Type is ParameterizedType rpt
                && rpt.TypeArguments.Count == 1 && rpt.TypeArguments[0].IsKnownType(KnownTypeCode.Object))
                return true;
            return cast.Type is SimpleType { TypeArguments.Count: 1 } st && IsObject(st.TypeArguments.Single())
                || cast.Type is MemberType { TypeArguments.Count: 1 } mt && IsObject(mt.TypeArguments.Single());
        }

        static IType? ArgumentType(Expression expression)
        {
            while (expression is ParenthesizedExpression paren) expression = paren.Expression;
            var type = (expression as CastExpression)?.Type.Annotation<TypeResolveResult>()?.Type
                ?? expression.Annotation<ResolveResult>()?.Type
                ?? (expression.GetSymbol() as IMember)?.ReturnType;
            return type is ByReferenceType br ? br.ElementType : type;
        }
    }

    private static bool RestoreStaticStorageArgument(IMethod method, Expression[] arguments,
        ITypeParameter parameter, ParameterizedType shared)
    {
        if (arguments is not
            [
                CastExpression { Expression: MemberReferenceExpression { Target: TypeReferenceExpression } access } storage,
                CastExpression { Type: PrimitiveType { Keyword: "object" } } boxed,
            ]
            || !Equals(method.Parameters[1].Type, parameter)
            || method.Parameters[0].Type is not ParameterizedType formal
            || formal.TypeArguments.Count != 1 || !Equals(formal.TypeArguments[0], parameter)
            || access.GetSymbol() is not IField { IsStatic: true } field)
            return false;
        var value = boxed.Expression;
        while (value is CastExpression { Type: PrimitiveType { Keyword: "object" } } inner)
            value = inner.Expression;
        if (value.Annotation<ResolveResult>()?.Type is not ParameterizedType closed
            || !Equals(closed.GetDefinition(), shared.GetDefinition()) || closed.Equals(shared)
            || !Equals(field.DeclaringType.GetDefinition(), closed.GetDefinition())
            || !closed.GetFields(f => f.Name == access.MemberName).Any(f =>
                Equals(f.MemberDefinition, field.MemberDefinition) && f.ReturnType is ParameterizedType type
                && Equals(type.GetDefinition(), formal.GetDefinition()) && type.TypeArguments.Count == 1
                && Equals(type.TypeArguments[0], closed)))
            return false;
        var builder = new TypeSystemAstBuilder { AlwaysUseGlobal = true, AddResolveResultAnnotations = true };
        access.Target = new TypeReferenceExpression(builder.ConvertType(closed));
        storage.ReplaceWith(access.Detach());
        boxed.ReplaceWith(value.Detach());
        return true;
    }

    // A double cast through object sometimes substitutes canonical object type
    // arguments even in slots whose constraints exclude object. The receiver
    // still carries the actual closed owner in its declared type hierarchy.
    internal static void RestoreConstrainedReceiverCasts(SyntaxTree tree)
    {
        foreach (var cast in AstWalk.Collect<CastExpression>(tree))
        {
            if (cast.Expression is not CastExpression { Type: PrimitiveType { Keyword: "object" } } boxed
                || cast.Type.Annotation<TypeResolveResult>()?.Type is not ParameterizedType shared
                || shared.GetDefinition() is not { } def)
                continue;
            // ILSpy flattens the outer parameters into a nested definition's parameter list.
            if (def.TypeParameters.Count != shared.TypeArguments.Count) continue;
            if (!def.TypeParameters.Where((_, i) => shared.TypeArguments[i].IsKnownType(KnownTypeCode.Object))
                .Any(p => p.DirectBaseTypes.Any(b => !b.IsKnownType(KnownTypeCode.Object)))) continue;
            var source = boxed.Expression.Annotation<ResolveResult>()?.Type;
            if (source is null)
            {
                source = boxed.Expression switch
                {
                    InvocationExpression srcInv => (srcInv.Target.GetSymbol() as IMethod)?.ReturnType,
                    MemberReferenceExpression srcMr => (srcMr.GetSymbol() as IField)?.ReturnType
                        ?? (srcMr.GetSymbol() as IProperty)?.ReturnType,
                    _ => null,
                };
            }
            // The closed owner may be the source type itself (GetAllBaseTypes excludes it), and
            // per-assembly duplicate copies carry different definition identities, so match by
            // arity-stripped full name as well as by definition.
            var closed = (source is ParameterizedType self ? new[] { self } : [])
                .Concat(source?.GetAllBaseTypes().OfType<ParameterizedType>() ?? [])
                .Where(t => t.GetDefinition()?.Equals(def) == true || SameGenericShape(t, shared, def))
                .GroupBy(t => t.FullName, StringComparer.Ordinal).Select(g => g.First()).ToArray();
            if (closed is not [var owner] || owner.Equals(shared)) continue;
            cast.Type = new TypeSystemAstBuilder { AlwaysUseGlobal = true, AddResolveResultAnnotations = true }.ConvertType(owner);
            cast.Expression = boxed.Expression.Detach();
        }
    }

    // The closed object type fixes the constructor parameter even when the lifted
    // member reference used a shared outer type for a nested argument type.
    private static void RestoreConstructorArgumentTypes(SyntaxTree tree)
    {
        foreach (var creation in AstWalk.Collect<ObjectCreateExpression>(tree))
        {
            if (creation.Arguments.Count != 1
                || creation.Arguments.Single() is not CastExpression
                {
                    Expression: CastExpression { Type: PrimitiveType { Keyword: "object" } } boxed,
                } cast
                || cast.Type is not MemberType erasedType
                || !cast.Type.Descendants.Any(t => t is PrimitiveType { Keyword: "object" })
                || boxed.Expression is not IdentifierExpression identifier)
                continue;
            var local = creation.GetParent<MethodDeclaration>()?.Descendants.OfType<VariableDeclarationStatement>()
                .Where(d => d.Variables.Any(v => v.Name == identifier.Identifier)).Take(2).ToArray();
            if (local is not [{ Type: MemberType sourceType }]
                || sourceType.MemberName != erasedType.MemberName
                || sourceType.Target.ToString() != creation.Type.ToString()
                || (sourceType.Annotation<TypeResolveResult>()?.Type
                    ?? identifier.Annotation<ResolveResult>()?.Type) is not ParameterizedType source
                || source.GetDefinition()?.DeclaringTypeDefinition is not { } outer
                || outer.TypeParameterCount == 0 || outer.TypeParameterCount > source.TypeArguments.Count
                || !source.TypeArguments.Any(t => t.Kind is not (TypeKind.Unknown or TypeKind.TypeParameter)
                    && !t.IsKnownType(KnownTypeCode.Object)))
                continue;
            var constructed = new ParameterizedType(outer, source.TypeArguments.Take(outer.TypeParameterCount));
            // The creation supplies one argument; trailing constructor parameters
            // are legal only when optional (e.g. a delegate ctor with a defaulted
            // second flag parameter).
            if (constructed.GetConstructors().Count(c => c.Parameters.Count >= creation.Arguments.Count
                && c.Parameters[0].Type.ReflectionName == source.ReflectionName
                && c.Parameters.Skip(creation.Arguments.Count).All(p => p.IsOptional)) != 1)
                continue;
            cast.ReplaceWith(boxed.Expression.Detach());
        }
    }

    private static string? StripArity(string? fullName)
    {
        if (fullName is null) return null;
        var tick = fullName.IndexOf('`');
        return tick < 0 ? fullName : fullName[..tick] + StripArity(fullName[(tick + 1)..].TrimStart('0', '1', '2', '3', '4', '5', '6', '7', '8', '9'));
    }

    // Same generic shape under a duplicated-assembly copy: same type name and arity, same
    // namespace past its first segment, and every non-erased type argument identical.
    private static bool SameGenericShape(ParameterizedType candidate, ParameterizedType shared, ITypeDefinition sharedDef)
    {
        var candDef = candidate.GetDefinition();
        if (candDef is null || candidate.TypeArguments.Count != shared.TypeArguments.Count) return false;
        if (!string.Equals(StripArity(candDef.Name), StripArity(sharedDef.Name), StringComparison.Ordinal)) return false;
        var candNs = StripArity(candDef.Namespace) ?? "";
        var sharedNs = StripArity(sharedDef.Namespace) ?? "";
        if (!string.Equals(candNs, sharedNs, StringComparison.Ordinal)
            && !string.Equals(NamespaceTail(candNs), NamespaceTail(sharedNs), StringComparison.Ordinal))
            return false;
        for (var i = 0; i < shared.TypeArguments.Count; i++)
        {
            if (shared.TypeArguments[i].IsKnownType(KnownTypeCode.Object)) continue;
            if (!shared.TypeArguments[i].Equals(candidate.TypeArguments[i])) return false;
        }
        return true;

        static string NamespaceTail(string ns)
        {
            var dot = ns.IndexOf('.');
            return dot < 0 ? ns : ns[(dot + 1)..];
        }
    }

    /// <summary>
    /// A shared body also names instantiations that no scope in the file can supply — <c>ResourceManagerCore&lt;object&gt;
    /// .ExtensionName</c>, a static member of a constrained generic type. C# rejects <c>object</c> there (CS0311), so the
    /// instantiation is rebuilt from the definition's own constraints: that instantiation is the one the constraint
    /// guarantees exists, and it carries the same (static, erased) member.
    /// </summary>
    private static void RecoverConstrainedInstantiations(SyntaxTree tree)
    {
        TypeSystemAstBuilder? builder = null;
        foreach (var node in AstWalk.Collect<AstType>(tree))
        {
            AstNodeCollection<AstType> args;
            switch (node)
            {
                case MemberType { TypeArguments.Count: > 0 } mt: args = mt.TypeArguments; break;
                case SimpleType { TypeArguments.Count: > 0 } st: args = st.TypeArguments; break;
                default: continue;
            }
            if (!IsAllObject(args)) continue;
            var def = node.Annotation<TypeResolveResult>()?.Type.GetDefinition();
            if (def is null || def.TypeParameters.Count != args.Count) continue;
            // Compiler-generated instantiations (state machines, display classes) and constrained
            // instantiations inside a generic method are the enclosing method's own parameter one level down;
            // an ordinary List<object> cast in the same body is a real object instantiation.
            var hasConstraint = def.TypeParameters.Any(tp => tp.HasDefaultConstructorConstraint
                || tp.HasReferenceTypeConstraint || tp.HasValueTypeConstraint
                || tp.DirectBaseTypes.Any(b => !b.IsKnownType(KnownTypeCode.Object)));
            if ((IsCompilerGeneratedType(def.Name) || hasConstraint)
                && EnclosingMethodTypeArguments(node, args.Count) is { } enclosing)
            {
                for (var i = 0; i < args.Count; i++)
                    args.ElementAt(i).ReplaceWith(enclosing[i].Clone());
                continue;
            }
            Recover(args, def.TypeParameters, ref builder);
        }

        // The same erasure reaches generic method calls: AddComponent<object>() cannot satisfy AddComponent<T>'s
        // constraint either.
        foreach (var inv in AstWalk.Collect<InvocationExpression>(tree))
        {
            if (inv.Target is not MemberReferenceExpression { TypeArguments.Count: > 0 } mr) continue;
            if (inv.Annotation<InvocationResolveResult>()?.Member is not IMethod method) continue;
            if (method.MemberDefinition is IMethod definition && definition.TypeParameters.Count != mr.TypeArguments.Count) continue;
            if (IsAllObject(mr.TypeArguments) && DropInferableTypeArguments(inv, mr, method)) continue;
            RecoverFromOwner(inv, mr, method.MemberDefinition as IMethod ?? method, ref builder);
            Recover(mr.TypeArguments, method.TypeParameters, ref builder);
        }
    }

    /// <summary>
    /// An erased <c>object</c> type argument on a call is this pass's own guess, not a fact from metadata: the shared
    /// body lost the instantiation. Guessing the constraint bound is wrong whenever the real argument is *narrower* than
    /// the parameter's declared shape — <c>Export&lt;T&gt;(List&lt;T&gt;)</c> called with a <c>List&lt;AchievementPacket&gt;</c>
    /// is <c>Export&lt;AchievementPacket&gt;</c>, not <c>Export&lt;PacketBase&gt;</c> (CS1503/CS0311). The arguments carry the
    /// instantiation, and C#'s own inference reads them better than any bound this pass can name, so the argument list is
    /// dropped and inference decides. Only calls whose parameter list actually feeds a type parameter qualify; a call like
    /// <c>AddComponent&lt;object&gt;()</c> has nothing to infer from and keeps the constraint bound.
    /// </summary>
    private static bool DropInferableTypeArguments(InvocationExpression inv, MemberReferenceExpression mr, IMethod method)
    {
        // The resolve result is the *instantiated* method (parameters already filled with the erased object), so the
        // parameter shapes are read from the generic definition.
        if (method.MemberDefinition is IMethod definition) method = definition;
        if (method.TypeParameters.Count == 0) return false;

        // Every method type parameter must be supplied by at least one passed argument that carries a type
        // (bare `null` / untyped `default` cannot drive C# type inference, causing CS0411).
        var inferred = new bool[method.TypeParameters.Count];
        for (var argIndex = 0; argIndex < inv.Arguments.Count; argIndex++)
        {
            var rawArg = inv.Arguments.ElementAt(argIndex);
            IParameter? param = null;
            var argExpr = rawArg;
            if (rawArg is NamedArgumentExpression nae)
            {
                argExpr = nae.Expression;
                param = method.Parameters.FirstOrDefault(p => p.Name == nae.Name);
            }
            else if (argIndex < method.Parameters.Count)
            {
                // A named in-position argument does not shift the positional argument indices.
                param = method.Parameters[argIndex];
            }
            if (param is null) continue;
            while (argExpr is ParenthesizedExpression pe) argExpr = pe.Expression;
            if (argExpr is DirectionExpression de) argExpr = de.Expression;
            if (argExpr is NullReferenceExpression or DefaultValueExpression { Type: null }
                or OutVarDeclarationExpression) continue;
            MarkReferencedTypeParameters(param.Type, method, inferred);
        }
        if (inferred.Any(static ok => !ok)) return false;

        RemoveErasedNullInference(inv, method);
        foreach (var typeArg in mr.TypeArguments.ToList()) typeArg.Remove();
        return true;
    }

    private static void MarkReferencedTypeParameters(IType type, IMethod method, bool[] inferred)
    {
        if (type is ITypeParameter { Owner: IMethod } tp)
        {
            for (var i = 0; i < method.TypeParameters.Count; i++)
                if (method.TypeParameters[i].Name == tp.Name) inferred[i] = true;
            return;
        }
        foreach (var arg in type.TypeArguments)
            MarkReferencedTypeParameters(arg, method, inferred);
        if (type is ArrayType at) MarkReferencedTypeParameters(at.ElementType, method, inferred);
        else if (type is ByReferenceType br) MarkReferencedTypeParameters(br.ElementType, method, inferred);
        else if (type is PointerType pt) MarkReferencedTypeParameters(pt.ElementType, method, inferred);
    }

    private static void RemoveErasedNullInference(InvocationExpression invocation, IMethod method)
    {
        if (method.TypeParameters is not [{ HasReferenceTypeConstraint: true } parameter]
            || invocation.Arguments.Any(arg => arg is NamedArgumentExpression))
            return;

        var defaults = new List<DefaultValueExpression>();
        var hasConstructedArgument = false;
        foreach (var (argument, index) in invocation.Arguments.Select((arg, index) => (arg, index)))
        {
            if (index >= method.Parameters.Count) return;
            var formal = method.Parameters[index].Type;
            if (formal is ITypeParameter { Owner: IMethod, Index: 0 }
                && argument is DefaultValueExpression erased && IsObject(erased.Type))
                defaults.Add(erased);

            if (formal is not ParameterizedType { TypeArguments: [ITypeParameter { Owner: IMethod, Index: 0 }] }
                || formal.GetDefinition() is not { Kind: TypeKind.Class } container
                || !Equals(formal.TypeArguments[0], parameter))
                continue;
            var printedType = argument switch
            {
                CastExpression cast => cast.Type,
                DefaultValueExpression dv => dv.Type,
                InvocationExpression { Target: MemberReferenceExpression { MemberName: "Reinterpret", TypeArguments.Count: 1 } shim }
                    when shim.Target.ToString() is "NativeIntrinsics" or "Il2CppStudio.Native.NativeIntrinsics"
                    => shim.TypeArguments.First(),
                _ => null,
            };
            var typeArguments = printedType switch
            {
                SimpleType simple when simple.Identifier == container.Name => simple.TypeArguments,
                MemberType member when member.MemberName == container.Name => member.TypeArguments,
                _ => null,
            };
            if (typeArguments?.Count == 1 && !IsObject(typeArguments.First()))
                hasConstructedArgument = true;
        }

        // The constructed parameter supplies T. A typed null would also infer object
        // for the value parameter and conflict with that evidence.
        if (hasConstructedArgument)
            foreach (var erased in defaults)
                erased.ReplaceWith(new NullReferenceExpression());
    }

    /// <summary>True when <paramref name="type"/> mentions one of <paramref name="method"/>'s own type parameters.</summary>
    private static bool MentionsTypeParameter(IType type, IMethod method)
    {
        // The resolved method instance and the parameter's type-parameter owner can be different objects, so the type
        // parameter is identified by its name within the method rather than by reference.
        if (type is ITypeParameter { Owner: IMethod } tp)
            return method.TypeParameters.Any(p => p.Name == tp.Name);
        foreach (var arg in type.TypeArguments)
            if (MentionsTypeParameter(arg, method)) return true;
        return false;
    }

    /// <summary>
    /// An erased instantiation inside a generic method is usually that method's own type parameter one level down:
    /// <c>new _Foo_d__16&lt;object&gt;()</c> inside <c>Foo&lt;T&gt;</c> is <c>_Foo_d__16&lt;T&gt;</c>. The constraint bound is
    /// narrower than that and manufactures CS0311/CS0266 against the real instantiation, so the enclosing parameter
    /// wins whenever the shapes line up. A genuine <c>Foo&lt;object&gt;</c> cannot be what the source wrote when
    /// <c>Foo</c>'s parameter is constrained to a non-object type (that is the only case <see cref="Recover"/> acts on).
    /// </summary>
    private static List<AstType>? EnclosingMethodTypeArguments(AstNode node, int arity)
    {
        for (var p = node.Parent; p is not null; p = p.Parent)
        {
            if (p is MethodDeclaration md && md.TypeParameters.Count == arity && md.TypeParameters.All(tp => IsTypedParameter(md, tp)))
                return md.TypeParameters.Select(tp => (AstType)new SimpleType(tp.Name)).ToList();
            if (p is TypeDeclaration) return null;   // a type's own parameter is not what this erased slot came from
        }
        return null;
    }

    // Constraints belong to the declaring type or method, not to the type parameter node.
    private static bool IsCompilerGeneratedType(string name) =>
        name.StartsWith('_') || name.StartsWith('<') || name.StartsWith("__c", StringComparison.Ordinal);

    private static bool IsTypedParameter(MethodDeclaration method, TypeParameterDeclaration tp) =>
        method.Constraints.Any(c => c.TypeParameter.Identifier == tp.Name && c.BaseTypes.Any(t => !IsObject(t)));

    /// <summary>An erased type argument on a call with no inference-bearing arguments
    /// (<c>Register&lt;T&gt;()</c> on an archetype-like receiver) still has a proof source:
    /// the closed owner the receiver was obtained through
    /// (<c>Entity&lt;Concrete&gt;.Archetype.Register&lt;object&gt;()</c>) or the enclosing
    /// type itself. The constraint bound <see cref="Recover"/> would substitute is wrong
    /// whenever that bound is abstract/interface (CS0310); a unique candidate satisfying
    /// every constraint wins instead.</summary>
    private static void RecoverFromOwner(InvocationExpression inv, MemberReferenceExpression mr, IMethod definition, ref TypeSystemAstBuilder? builder)
    {
        if (definition.TypeParameters.Count != mr.TypeArguments.Count) return;
        var owners = new List<IType?>();
        if (mr.Target is { } receiverExpr)
        {
            var recvMember = receiverExpr.Annotation<MemberResolveResult>()?.Member
                ?? (receiverExpr as MemberReferenceExpression)?.GetSymbol() as IMember;
            owners.Add(recvMember?.DeclaringType);
            owners.Add(receiverExpr.Annotation<ResolveResult>()?.Type);
        }
        var enclosing = inv.GetParent<TypeDeclaration>()?.GetSymbol() as IType;
        var candidates = new List<IType>();
        foreach (var owner in owners)
        {
            if (owner is null) continue;
            if (owner is ParameterizedType pt) candidates.AddRange(pt.TypeArguments);
            candidates.Add(owner);
        }
        var enclosingCandidates = new List<IType>();
        if (enclosing is not null) enclosingCandidates.Add(enclosing);
        for (var i = 0; i < mr.TypeArguments.Count; i++)
        {
            var param = definition.TypeParameters[i];
            var hasConstraint = param.HasDefaultConstructorConstraint || param.HasReferenceTypeConstraint
                || param.HasValueTypeConstraint || param.DirectBaseTypes.Any(b => !b.IsKnownType(KnownTypeCode.Object));
            if (!hasConstraint) continue;
            // The erased argument may already have been substituted with the
            // constraint bound by an earlier stage; a bound that itself violates
            // the constraints by kind (abstract or interface under a new()
            // constraint) is equally in need of the owner proof. A concrete
            // printed argument is never second-guessed from stub shape checks,
            // and a symbolic parameter is a legitimate spelling in its own scope.
            var printed = mr.TypeArguments.ElementAt(i);
            var printedType = printed.Annotation<TypeResolveResult>()?.Type;
            var violated = printedType is not null && printedType.Kind != TypeKind.TypeParameter
                && param.HasDefaultConstructorConstraint
                && (printedType.GetDefinition()?.IsAbstract == true || printedType.Kind == TypeKind.Interface);
            if (!IsObject(printed) && !violated) continue;
            var fitting = candidates
                .Where(c => SatisfiesConstraints(c, param))
                .GroupBy(c => c.FullName, StringComparer.Ordinal)
                .Select(g => g.First()).ToList();
            // The enclosing type is a proof only when no argument's type mentions
            // this parameter — otherwise an (erased) argument was meant to decide
            // it, and the enclosing type would manufacture a mismatch there.
            if (fitting.Count == 0 && !definition.Parameters.Any(p => MentionsTypeParameter(p.Type, definition, i)))
                fitting = enclosingCandidates
                    .Where(c => SatisfiesConstraints(c, param))
                    .GroupBy(c => c.FullName, StringComparer.Ordinal)
                    .Select(g => g.First()).ToList();
            if (fitting.Count != 1) continue;
            builder ??= new TypeSystemAstBuilder();
            mr.TypeArguments.ElementAt(i).ReplaceWith(builder.ConvertType(fitting[0]));
        }
    }

    private static bool MentionsTypeParameter(IType type, IMethod method, int index)
    {
        switch (type)
        {
            case ITypeParameter { Owner: IMethod } tp:
                return tp.Index == index && method.TypeParameters.Any(p => p.Name == tp.Name);
            case ByReferenceType br:
                return MentionsTypeParameter(br.ElementType, method, index);
            case PointerType pt:
                return MentionsTypeParameter(pt.ElementType, method, index);
            case ArrayType at:
                return MentionsTypeParameter(at.ElementType, method, index);
            default:
                foreach (var arg in type.TypeArguments)
                    if (MentionsTypeParameter(arg, method, index)) return true;
                return false;
        }
    }

    private static bool SatisfiesConstraints(IType candidate, ITypeParameter param)
    {
        if (candidate.Kind == TypeKind.Unknown || candidate.IsKnownType(KnownTypeCode.Object))
            return false;
        if (candidate is ITypeParameter tp)
        {
            if (param.HasReferenceTypeConstraint
                && !tp.HasReferenceTypeConstraint
                && !tp.DirectBaseTypes.Any(b => b.IsReferenceType == true && !b.IsKnownType(KnownTypeCode.Object)))
                return false;
            if (param.HasValueTypeConstraint && !tp.HasValueTypeConstraint)
                return false;
            if (param.HasDefaultConstructorConstraint
                && !tp.HasDefaultConstructorConstraint
                && !tp.HasValueTypeConstraint)
                return false;
            foreach (var b in param.DirectBaseTypes)
            {
                if (b.IsKnownType(KnownTypeCode.Object)) continue;
                var closedBound = SubstituteTypeParameter(b, param, candidate);
                if (!tp.GetAllBaseTypes().Any(bt => bt.Equals(closedBound)
                    || bt.GetDefinition()?.Equals(closedBound.GetDefinition()) == true
                        && TypeArgumentsEqual(bt, closedBound)
                    || bt.FullName == closedBound.FullName && bt.TypeArguments.Count == 0))
                    return false;
            }
            return true;
        }
        // An uninstantiated generic definition cannot be spelled as a type argument.
        if (candidate is ITypeDefinition candDef && candDef.TypeParameters.Count > 0)
            return false;
        if (param.HasReferenceTypeConstraint && candidate.IsReferenceType != true) return false;
        if (param.HasValueTypeConstraint && candidate.IsReferenceType != false) return false;
        if (param.HasDefaultConstructorConstraint)
        {
            var def = candidate.GetDefinition();
            if (def is null || def.IsAbstract || candidate.Kind == TypeKind.Interface) return false;
            if (!candidate.GetConstructors().Any(c => !c.IsStatic && c.Parameters.Count == 0 && c.Accessibility == Accessibility.Public))
                return false;
        }
        foreach (var b in param.DirectBaseTypes)
        {
            if (b.IsKnownType(KnownTypeCode.Object)) continue;
            if (candidate.Equals(b)) continue;
            var closedBound = SubstituteTypeParameter(b, param, candidate);
            if (!candidate.GetAllBaseTypes().Any(bt => bt.Equals(closedBound)
                || bt.GetDefinition()?.Equals(closedBound.GetDefinition()) == true
                    && TypeArgumentsEqual(bt, closedBound)
                || bt.FullName == closedBound.FullName && bt.TypeArguments.Count == 0))
                return false;
        }
        return true;
    }

    private static bool TypeArgumentsEqual(IType a, IType b)
    {
        if (a.TypeArguments.Count != b.TypeArguments.Count) return false;
        for (var i = 0; i < a.TypeArguments.Count; i++)
            if (!a.TypeArguments[i].Equals(b.TypeArguments[i])
                && a.TypeArguments[i].FullName != b.TypeArguments[i].FullName)
                return false;
        return true;
    }

    private static IType SubstituteTypeParameter(IType type, ITypeParameter param, IType replacement)
    {
        if (type is ITypeParameter tp && tp.Index == param.Index
            && (tp.Owner?.Equals(param.Owner) == true || tp.Name == param.Name))
            return replacement;
        switch (type)
        {
            case ParameterizedType p when p.GetDefinition() is { } pdef:
                var args = p.TypeArguments.Select(a => SubstituteTypeParameter(a, param, replacement)).ToList();
                return args.SequenceEqual(p.TypeArguments) ? p : new ParameterizedType(pdef, args);
            case ByReferenceType br:
                var brElem = SubstituteTypeParameter(br.ElementType, param, replacement);
                return brElem.Equals(br.ElementType) ? br : new ByReferenceType(brElem);
            case PointerType ptr:
                var ptrElem = SubstituteTypeParameter(ptr.ElementType, param, replacement);
                return ptrElem.Equals(ptr.ElementType) ? ptr : new PointerType(ptrElem);
            default:
                return type;
        }
    }

    /// <summary>Replaces every erased <c>object</c> argument with its type parameter's constraint, when it has one.</summary>
    private static void Recover(AstNodeCollection<AstType> args, IReadOnlyList<ITypeParameter> typeParameters, ref TypeSystemAstBuilder? builder)
    {
        for (var i = 0; i < args.Count; i++)
        {
            // An argument an earlier recovery already filled is no longer erased.
            if (!IsObject(args.ElementAt(i))) continue;
            var constraint = typeParameters[i].DirectBaseTypes
                .FirstOrDefault(b => !b.IsKnownType(KnownTypeCode.Object) && !ContainsTypeParameter(b));
            if (constraint is null) continue;
            builder ??= new TypeSystemAstBuilder();
            args.ElementAt(i).ReplaceWith(builder.ConvertType(constraint));
        }
    }

    private static bool ContainsTypeParameter(IType type)
    {
        if (type.Kind is TypeKind.TypeParameter or TypeKind.Unknown) return true;
        foreach (var arg in type.TypeArguments)
            if (ContainsTypeParameter(arg)) return true;
        return type switch
        {
            ArrayType at => ContainsTypeParameter(at.ElementType),
            PointerType pt => ContainsTypeParameter(pt.ElementType),
            ByReferenceType br => ContainsTypeParameter(br.ElementType),
            _ => false,
        };
    }

    private static void VisitType(TypeDeclaration td,
        Dictionary<string, List<AstType>>? parentScope = null,
        Dictionary<string, List<AstType>>? parentConstrainedScope = null)
    {
        var (scope, constrainedScope) = BuildScope(td);
        if (parentScope is not null)
        {
            var merged = new Dictionary<string, List<AstType>>(parentScope, StringComparer.Ordinal);
            if (scope is not null)
                foreach (var kv in scope) merged[kv.Key] = kv.Value;
            scope = merged;
        }
        if (parentConstrainedScope is not null)
        {
            var merged = new Dictionary<string, List<AstType>>(parentConstrainedScope, StringComparer.Ordinal);
            if (constrainedScope is not null)
                foreach (var kv in constrainedScope) merged[kv.Key] = kv.Value;
            constrainedScope = merged;
        }
        foreach (var child in td.Children)
        {
            if (child is TypeDeclaration nested)
            {
                VisitType(nested, scope, constrainedScope);
                continue;
            }
            Walk(child, scope, constrainedScope);
        }
    }

    /// <summary>Generic definition name → the enclosing declaration's (or base type's) type arguments.</summary>
    private static (Dictionary<string, List<AstType>>? Scope, Dictionary<string, List<AstType>>? ConstrainedScope) BuildScope(TypeDeclaration td)
    {
        List<AstType>? own = null;
        if (td.TypeParameters.Count > 0)
        {
            own = new List<AstType>(td.TypeParameters.Count);
            foreach (var tp in td.TypeParameters) own.Add(new SimpleType(tp.Name));
        }

        Dictionary<string, List<AstType>>? scope = null;
        Dictionary<string, List<AstType>>? constrainedScope = null;
        foreach (var bt in td.BaseTypes)
        {
            if (bt is MemberType { TypeArguments.Count: > 0 } mt)
            {
                if (IsAllObject(mt.TypeArguments) && own is null) continue;   // shared base: nothing to recover from
                scope ??= new Dictionary<string, List<AstType>>(StringComparer.Ordinal);
                scope[mt.MemberName] = new List<AstType>(mt.TypeArguments);
            }
            else if (bt is SimpleType { TypeArguments.Count: > 0 } st)
            {
                if (IsAllObject(st.TypeArguments) && own is null) continue;
                constrainedScope ??= new Dictionary<string, List<AstType>>(StringComparer.Ordinal);
                constrainedScope[st.Identifier] = new List<AstType>(st.TypeArguments);
            }
        }
        // Walk the base-class chain for transitive generic bases (e.g. multi-level CRTP hierarchies
        // `Derived : Mid<Derived>` where `Mid<T> : Base<T>`). Class bases only and only applied to
        // constrained generic definitions so unconstrained `<object>` calls keep their erased arguments.
        if (td.GetSymbol() is ITypeDefinition tdDef)
        {
            TypeSystemAstBuilder? builder = null;
            var inScopeParams = tdDef.TypeParameters.Select(p => p.Name).ToHashSet(StringComparer.Ordinal);
            var visited = new HashSet<IType>();
            for (var cur = tdDef.DirectBaseTypes.FirstOrDefault(b => b.Kind == TypeKind.Class);
                 cur is not null && visited.Add(cur);
                 cur = cur.DirectBaseTypes.FirstOrDefault(b => b.Kind == TypeKind.Class))
            {
                if (cur is not ParameterizedType { TypeArguments.Count: > 0 } pt) continue;
                if (scope is not null && scope.ContainsKey(pt.Name)) continue;
                if (constrainedScope is not null && constrainedScope.ContainsKey(pt.Name)) continue;
                if (pt.TypeArguments.All(a => a.IsKnownType(KnownTypeCode.Object)) && own is null) continue;
                if (pt.TypeArguments.Any(a => HasOutOfScopeTypeParameter(a, inScopeParams))) continue;
                builder ??= new TypeSystemAstBuilder();
                constrainedScope ??= new Dictionary<string, List<AstType>>(StringComparer.Ordinal);
                constrainedScope[pt.Name] = pt.TypeArguments.Select(builder.ConvertType).ToList();
            }
        }
        if (own is not null)
        {
            scope ??= new Dictionary<string, List<AstType>>(StringComparer.Ordinal);
            scope[td.Name] = own;
        }
        return (scope, constrainedScope);
    }

    private static bool HasOutOfScopeTypeParameter(IType type, HashSet<string> inScopeParams)
    {
        if (type.Kind == TypeKind.Unknown) return true;
        if (type is ITypeParameter tp) return !inScopeParams.Contains(tp.Name);
        foreach (var arg in type.TypeArguments)
            if (HasOutOfScopeTypeParameter(arg, inScopeParams)) return true;
        return type switch
        {
            ArrayType at => HasOutOfScopeTypeParameter(at.ElementType, inScopeParams),
            PointerType pt => HasOutOfScopeTypeParameter(pt.ElementType, inScopeParams),
            ByReferenceType br => HasOutOfScopeTypeParameter(br.ElementType, inScopeParams),
            _ => false,
        };
    }

    private static bool HasAnyTypeConstraint(AstType type) =>
        type.Annotation<TypeResolveResult>()?.Type.GetDefinition() is { } def
        && def.TypeParameters.Any(tp => tp.HasDefaultConstructorConstraint
            || tp.HasReferenceTypeConstraint
            || tp.HasValueTypeConstraint
            || tp.DirectBaseTypes.Any(b => !b.IsKnownType(KnownTypeCode.Object)));

    private static void Walk(AstNode node, Dictionary<string, List<AstType>>? scope, Dictionary<string, List<AstType>>? constrainedScope)
    {
        // A generic instantiation is a SimpleType when unqualified (nested CompilerGenerated names print unqualified
        // inside their owner) and a MemberType when qualified; both carry the type arguments a shared body lost.
        if ((scope is not null || constrainedScope is not null) && node is AstType type
            && type is MemberType { TypeArguments.Count: > 0 } or SimpleType { TypeArguments.Count: > 0 })
        {
            var (name, typeArgs) = type is MemberType mt
                ? (mt.MemberName, mt.TypeArguments)
                : (((SimpleType)type).Identifier, ((SimpleType)type).TypeArguments);
            if (IsAllObject(typeArgs))
            {
                List<AstType>? args = null;
                if (scope is not null && scope.TryGetValue(name, out var directArgs) && directArgs.Count == typeArgs.Count)
                    args = directArgs;
                else if (constrainedScope is not null && constrainedScope.TryGetValue(name, out var cArgs)
                    && cArgs.Count == typeArgs.Count && HasAnyTypeConstraint(type))
                    args = cArgs;
                if (args is not null)
                {
                    for (var i = 0; i < args.Count; i++)
                        typeArgs.ElementAt(i).ReplaceWith(args[i].Clone());
                }
            }
        }

        foreach (var child in node.Children)
            Walk(child, scope, constrainedScope);
    }

    private static bool IsAllObject(AstNodeCollection<AstType> args)
    {
        if (args.Count == 0) return false;
        foreach (var a in args)
            if (!IsObject(a)) return false;
        return true;
    }

    // The AstBuilder writes System.Object as PrimitiveType("object") and names recovered from metadata as SimpleType.
    internal static bool IsObject(AstType t) => t switch
    {
        PrimitiveType { Keyword: "object" } => true,
        SimpleType { TypeArguments.Count: 0 } st => st.Identifier is "object" or "Object" or "__Canon",
        MemberType { TypeArguments.Count: 0 } mt => mt.MemberName is "Object" or "__Canon"
            && mt.Target.ToString() is "System" or "global::System",
        _ => false,
    };

    /// <summary>
    /// <c>PacketBase.Import&lt;object&gt;(out Unsafe.As&lt;List&lt;A&gt;, List&lt;object&gt;&gt;(ref x), …)</c> is a shared-body
    /// artifact: the real call is <c>Import&lt;A&gt;(out x, …)</c>. The reinterpretation's first type argument still carries
    /// the concrete instantiation, so it supplies the type argument and the value can be passed directly.
    /// </summary>
    private static void RewriteSharedCallSites(SyntaxTree tree)
    {
        var calls = new List<InvocationExpression>();
        AstWalk.ForEachNode(tree, n =>
        {
            if (n is InvocationExpression inv) calls.Add(inv);
        });

        foreach (var inv in calls)
        {
            if (inv.Target is not MemberReferenceExpression mr || mr.TypeArguments.Count == 0) continue;
            if (!HasObjectArgument(mr) || inv.Parent is null) continue;

            var recovered = new List<AstType>();
            foreach (var arg in inv.Arguments)
            {
                if (FindReinterpretation(arg) is not { } site) continue;
                foreach (var t in RecoverFromReinterpretation(site, mr.TypeArguments.Count))
                    if (!recovered.Contains(t)) recovered.Add(t);
            }
            if (recovered.Count == 0) continue;

            if (inv.Annotation<InvocationResolveResult>()?.Member is IMethod method
                && DropInferableTypeArguments(inv, mr, method))
            {
                // dropped the guess; the call site's arguments now carry the instantiation
            }
            else
            {
                for (var i = 0; i < mr.TypeArguments.Count; i++)
                {
                    if (!IsObject(mr.TypeArguments.ElementAt(i))) continue;
                    mr.TypeArguments.ElementAt(i).ReplaceWith((recovered.Count == mr.TypeArguments.Count ? recovered[i] : recovered[0]).Clone());
                }
            }

            foreach (var arg in inv.Arguments)
            {
                if (arg is not DirectionExpression dir || FindReinterpretation(dir) is not { } site) continue;
                dir.Expression.ReplaceWith(site.Value.Detach());
            }
        }
    }

    private static bool HasObjectArgument(MemberReferenceExpression mr)
    {
        foreach (var t in mr.TypeArguments)
            if (IsObject(t)) return true;
        return false;
    }

    /// <summary>
    /// The second type argument of a receiver <c>Unsafe.As&lt;Real, Shared&gt;(...)</c> names the shared native
    /// instantiation whose generic arguments were erased to placeholders; the concrete first half carries the
    /// real arguments. Align the shared generic arguments (up to the shorter arity) when the result is used as
    /// a member receiver. Non-receiver reinterpretations are left untouched.
    /// </summary>
    internal static AstType? AlignUnsafeAsTypeArguments(InvocationExpression inv, ICompilation? compilation = null, string enclosingNs = "")
    {
        if (inv.Target is not MemberReferenceExpression { MemberName: "As", TypeArguments.Count: 2 } target) return null;
        if (!CompileFixups.IsUnsafeTarget(target.Target)
            && target.GetSymbol() is not IMethod { DeclaringType: { Name: "Unsafe", Namespace: "System.Runtime.CompilerServices" } })
            return null;
        // B12: TFrom := type of the ref argument, when the argument expression resolves
        // to a concrete type and the printed half is erased object. Independent of the
        // receiver use below — a non-receiver As still needs a well-typed first half.
        if (inv.Arguments.Count == 1
            && inv.Arguments[0] is DirectionExpression { Expression: var refArg }
            && IsObject(target.TypeArguments.ElementAt(0)))
        {
            // First concrete (non-object, non-type-parameter) witness wins; an
            // erased object or open type-parameter annotation on one source must
            // not short-circuit the others. For Reinterpret<Carrier<...>>(...).Member,
            // resolve the actual member's return type on the carrier (substituting
            // the matching type parameter index when open) instead of blindly
            // picking the carrier's first type argument.
            IType? argType = null;
            static IType? Concrete(IType? cand)
            {
                if (cand is null) return null;
                var core = cand is ByReferenceType br ? br.ElementType : cand;
                if (core.IsKnownType(KnownTypeCode.Object)) return null;
                if (core.Kind is TypeKind.TypeParameter or TypeKind.Unknown) return null;
                return core;
            }
            argType = Concrete(refArg.Annotation<ResolveResult>()?.Type)
                ?? Concrete(refArg.Annotation<LocalResolveResult>()?.Type);
            if (argType is null && refArg is MemberReferenceExpression mrte)
            {
                if (mrte.Target is InvocationExpression { Target: MemberReferenceExpression { MemberName: "Reinterpret", TypeArguments.Count: 1 } reTarget })
                {
                    argType = Concrete(ResolveReinterpretMemberType(mrte, reTarget, compilation, enclosingNs));
                }
                else
                {
                    argType = Concrete(mrte.GetSymbol() switch
                    {
                        IField f => f.ReturnType,
                        IProperty p => p.ReturnType,
                        _ => null,
                    });
                }
            }
            if (argType is not null)
            {
                target.TypeArguments.ElementAt(0).ReplaceWith(new TypeSystemAstBuilder { AlwaysUseGlobal = true }.ConvertType(argType));
                inv.RemoveAnnotations<ResolveResult>();
                inv.RemoveAnnotations<InvocationResolveResult>();
            }
        }

        static IType? ResolveReinterpretMemberType(MemberReferenceExpression mrte, MemberReferenceExpression reTarget, ICompilation? compilation, string enclosingNs)
        {
            var carrierAst = reTarget.TypeArguments.Single();
            var annotatedCarrier = carrierAst.Annotation<TypeResolveResult>()?.Type;
            var printedCarrier = CompileFixups.TypeFromPrinted(carrierAst, compilation, enclosingNs);
            var textCarrier = CompileFixups.TypeFromPrintedText(carrierAst.ToString(), compilation, enclosingNs);
            IType? carrierType = null;
            foreach (var cand in new[] { annotatedCarrier, printedCarrier, textCarrier })
            {
                if (cand is ParameterizedType pt && pt.TypeArguments.All(a => !a.IsKnownType(KnownTypeCode.Object) && a.Kind is not (TypeKind.TypeParameter or TypeKind.Unknown)))
                {
                    carrierType = pt;
                    break;
                }
            }
            carrierType ??= new[] { annotatedCarrier, printedCarrier, textCarrier }.FirstOrDefault(c => c is ParameterizedType)
                ?? new[] { annotatedCarrier, printedCarrier, textCarrier }.FirstOrDefault(c => c is not null && c.Kind != TypeKind.Unknown);

            var carrierMember = carrierType is not null ? FindCarrierMember(carrierType, mrte.MemberName) : null;
            var rawMember = mrte.GetSymbol() switch
            {
                IField f => (IMember)f,
                IProperty p => p,
                _ => null,
            };
            var defMember = carrierType?.GetDefinition() is { } def ? FindCarrierMember(def, mrte.MemberName) : null;
            var resolvedMember = carrierMember ?? rawMember ?? defMember;

            if (resolvedMember is not null)
            {
                var ret = resolvedMember.ReturnType is ByReferenceType br ? br.ElementType : resolvedMember.ReturnType;
                if (!ret.IsKnownType(KnownTypeCode.Object) && ret.Kind is not (TypeKind.TypeParameter or TypeKind.Unknown))
                    return ret;

                var openRet = ret is ITypeParameter
                    ? ret
                    : (defMember?.ReturnType is ByReferenceType defBr ? defBr.ElementType : defMember?.ReturnType);
                if (openRet is ITypeParameter { OwnerType: SymbolKind.TypeDefinition } tp)
                {
                    if (carrierType is ParameterizedType cPt && tp.Index < cPt.TypeArguments.Count)
                    {
                        var arg = cPt.TypeArguments[tp.Index];
                        if (!arg.IsKnownType(KnownTypeCode.Object) && arg.Kind is not (TypeKind.TypeParameter or TypeKind.Unknown))
                            return arg;
                    }
                    var printedArgs = GenericTypeArguments(carrierAst);
                    if (printedArgs is not null && tp.Index < printedArgs.Count && compilation is not null)
                    {
                        var printedArg = printedArgs.ElementAt(tp.Index);
                        var resolvedArg = CompileFixups.TypeFromPrinted(printedArg, compilation, enclosingNs)
                            ?? CompileFixups.TypeFromPrintedText(printedArg.ToString(), compilation, enclosingNs);
                        if (resolvedArg is not null && !resolvedArg.IsKnownType(KnownTypeCode.Object) && resolvedArg.Kind is not (TypeKind.TypeParameter or TypeKind.Unknown))
                            return resolvedArg;
                    }
                }
                return null;
            }

            // Last resort when the member cannot be resolved on the carrier at all:
            // preserve first-type-argument fallback for synthetic/stubbed carriers.
            return (carrierType as ParameterizedType)?.TypeArguments.FirstOrDefault()
                ?? PrintedCarrierTypeArgument(reTarget, compilation, enclosingNs);
        }

        static IMember? FindCarrierMember(IType type, string memberName)
        {
            static IMember? PickSingle(IEnumerable<IMember> members)
            {
                IMember? found = null;
                foreach (var m in members)
                {
                    if (m is not (IField or IProperty)) continue;
                    if (found is not null) return null;
                    found = m;
                }
                return found;
            }
            return PickSingle(type.GetMembers(m => m.Name == memberName, GetMemberOptions.IgnoreInheritedMembers))
                ?? PickSingle(type.GetMembers(m => m.Name == memberName));
        }

        static IType? PrintedCarrierTypeArgument(MemberReferenceExpression reTarget, ICompilation? compilation, string enclosingNs)
        {
            if (compilation is null) return null;
            var carrierAst = reTarget.TypeArguments.Single();
            // The member symbol is the open generic definition's property; its
            // declaring type's first type parameter corresponds to the carrier's
            // first printed type argument. Read the printed argument name and
            // resolve it against the compilation.
            var firstArg = carrierAst switch
            {
                SimpleType { TypeArguments.Count: > 0 } st => st.TypeArguments.First(),
                MemberType { TypeArguments.Count: > 0 } mt => mt.TypeArguments.First(),
                _ => null,
            };
            if (firstArg is null) return null;
            var resolved = CompileFixups.TypeFromPrinted(firstArg, compilation, enclosingNs);
            if (resolved is not null && resolved.Kind != TypeKind.TypeParameter && resolved.Kind != TypeKind.Unknown) return resolved;
            // Fall back to the printed text of the argument node.
            var text = firstArg.ToString();
            return CompileFixups.TypeFromPrintedText(text, compilation, enclosingNs);
        }

        if (inv.Parent is not MemberReferenceExpression receiver || !ReferenceEquals(receiver.Target, inv)) return null;
        var real = target.TypeArguments.ElementAt(0);
        var shared = target.TypeArguments.ElementAt(1);
        var realArgs = GenericTypeArguments(real);
        var sharedArgs = GenericTypeArguments(shared);
        if (realArgs is null || sharedArgs is null) return shared;
        var count = Math.Min(realArgs.Count, sharedArgs.Count);
        if (count == 0) return shared;
        var changed = false;
        for (var i = 0; i < count; i++)
        {
            var realArg = realArgs.ElementAt(i);
            var sharedArg = sharedArgs.ElementAt(i);
            if (IsObject(realArg) || realArg.ToString() == sharedArg.ToString()) continue;
            sharedArg.ReplaceWith(realArg.Clone());
            changed = true;
        }
        if (!changed) return shared;
        shared.RemoveAnnotations<TypeResolveResult>();
        foreach (var arg in sharedArgs) arg.RemoveAnnotations<TypeResolveResult>();
        inv.RemoveAnnotations<ResolveResult>();
        inv.RemoveAnnotations<InvocationResolveResult>();
        receiver.RemoveAnnotations<ResolveResult>();
        receiver.RemoveAnnotations<MemberResolveResult>();
        return shared;
    }

    private static AstNodeCollection<AstType>? GenericTypeArguments(AstType type) => type switch
    {
        SimpleType { TypeArguments.Count: > 0 } st => st.TypeArguments,
        MemberType { TypeArguments.Count: > 0 } mt => mt.TypeArguments,
        _ => null,
    };

    /// <summary>Matches <c>Unsafe.As&lt;Real, Shared&gt;(ref value)</c> and returns its halves.</summary>
    private static (AstType Real, AstType Shared, Expression Value)? FindReinterpretation(AstNode arg)
    {
        var invocation = arg switch
        {
            DirectionExpression dir => dir.Expression,
            _ => arg,
        };
        if (invocation is not InvocationExpression { Target: MemberReferenceExpression { MemberName: "As", TypeArguments.Count: 2 } method, Arguments.Count: 1 } inv) return null;
        if (inv.Arguments.Single() is not DirectionExpression { Expression: var value }) return null;
        return (method.TypeArguments.ElementAt(0), method.TypeArguments.ElementAt(1), value);
    }

    /// <summary>Concrete type arguments carried by the reinterpretation's real half.</summary>
    private static List<AstType> RecoverFromReinterpretation((AstType Real, AstType Shared, Expression Value) site, int arity)
    {
        var real = site.Real;
        if (real is MemberType { TypeArguments.Count: > 0 } mt)
        {
            var args = new List<AstType>();
            foreach (var t in mt.TypeArguments)
                if (!IsObject(t)) args.Add(t);
            if (args.Count > 0) return args;
            return arity == 1 ? [mt] : [];
        }
        if (IsObject(real)) return [];
        return [real];
    }
}
