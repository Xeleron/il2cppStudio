using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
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
    // Resolution fallbacks can return the generic method definition. Its parameter
    // types cannot be spelled in a different caller until they are instantiated.
    private static bool HasForeignTypeParameter(IType type, AstNode context) => type switch
    {
        ITypeParameter p => p.Owner is null || !context.Ancestors.OfType<EntityDeclaration>()
            .Any(d => Equals(d.GetSymbol(), p.Owner)),
        ArrayType a => HasForeignTypeParameter(a.ElementType, context),
        PointerType p => HasForeignTypeParameter(p.ElementType, context),
        ByReferenceType b => HasForeignTypeParameter(b.ElementType, context),
        ParameterizedType p => p.TypeArguments.Any(t => HasForeignTypeParameter(t, context)),
        _ => false,
    };

    // A type parameter without an owner is a decompiler placeholder (`!0`, `!!0`), and an
    // unbound generic definition has no printable type arguments; neither can be used as an
    // inferred type or passed through the AST type printer.
    internal static bool IsUnusableTypeCandidate(IType type) => type switch
    {
        ITypeParameter p => p.Owner is null,
        ArrayType a => IsUnusableTypeCandidate(a.ElementType),
        PointerType p => IsUnusableTypeCandidate(p.ElementType),
        ByReferenceType b => IsUnusableTypeCandidate(b.ElementType),
        ParameterizedType p => p.TypeArguments.Any(IsUnusableTypeCandidate),
        _ => type.IsUnbound() || type.Kind is TypeKind.UnboundTypeArgument or TypeKind.Unknown or TypeKind.Null,
    };

    // Receiver-typed fallback: every overload of the invoked name on the receiver's type,
    // with the receiver's own type arguments substituted into the signatures.
    private static List<IMethod> ReceiverTypeCandidates(InvocationExpression inv, ICompilation? compilation = null,
        string enclosingNs = "", IReadOnlyList<UsingDeclaration>? usings = null)
    {
        string? memberName;
        switch (inv.Target)
        {
            case IdentifierExpression idExpr:
                var enclosing = inv.GetParent<TypeDeclaration>()?.GetSymbol() as ITypeDefinition;
                return enclosing?.GetMembers(m => m.Name == idExpr.Identifier).OfType<IMethod>().ToList() ?? [];
            case MemberReferenceExpression mrt:
                memberName = mrt.MemberName;
                break;
            case PointerReferenceExpression prt:
                memberName = prt.MemberName;
                break;
            default:
                return [];
        }
        var recvType = ReceiverTypeOf(inv, compilation, enclosingNs, usings);
        if (recvType is null) return [];
        recvType = StripPointerAndRef(recvType);
        return recvType.GetMembers(m => m.Name == memberName).OfType<IMethod>().ToList();
    }

    private static IType? ReceiverTypeOf(InvocationExpression inv, ICompilation? compilation, string enclosingNs,
        IReadOnlyList<UsingDeclaration>? usings)
    {
        var target = inv.Target;
        if (target is MemberReferenceExpression { Target: TypeReferenceExpression staticTre })
            return TypeFromPrinted(staticTre.Type, compilation, enclosingNs);
        if (target is MemberReferenceExpression { Target: IdentifierExpression staticId }
            && InScopeLocals(staticId).All(l => l.Name != staticId.Identifier))
        {
            var printedStatic = TypeFromPrinted(new SimpleType(staticId.Identifier), compilation, enclosingNs);
            if (printedStatic is { Kind: not TypeKind.Unknown }) return printedStatic;
        }
        Expression? recvExpr = target switch
        {
            MemberReferenceExpression mrt => UnwrapParens(mrt.Target),
            PointerReferenceExpression prt => UnwrapParens(prt.Target),
            _ => null,
        };
        if (recvExpr is null) return null;
        return ReceiverExprType(recvExpr, inv, compilation, enclosingNs, usings);
    }

    private static IType? ReceiverExprType(Expression recvExpr, AstNode context, ICompilation? compilation,
        string enclosingNs, IReadOnlyList<UsingDeclaration>? usings)
    {
        var annotated = recvExpr.Annotation<ResolveResult>()?.Type
            ?? recvExpr.Annotation<LocalResolveResult>()?.Type
            ?? recvExpr.Annotation<TypeResolveResult>()?.Type;
        if (recvExpr is IdentifierExpression annotatedId
            && annotated is not null && ContainsLeakedTypeParameter(annotated))
        {
            var localDecl = InScopeLocals(annotatedId).FirstOrDefault(l => l.Name == annotatedId.Identifier);
            if (localDecl.Type is not null)
            {
                var declaredConcrete = localDecl.Type.Annotation<TypeResolveResult>()?.Type
                    ?? TypeFromPrinted(localDecl.Type, compilation, enclosingNs);
                if (declaredConcrete is { Kind: not (TypeKind.Unknown or TypeKind.TypeParameter) }
                    && !ContainsLeakedTypeParameter(declaredConcrete)) return declaredConcrete;
            }
        }
        if (recvExpr is MemberReferenceExpression annotatedMr)
        {
            var memberBaseType = ReceiverExprType(UnwrapParens(annotatedMr.Target), context, compilation, enclosingNs, usings);
            if (memberBaseType is not null)
            {
                var lookupType = StripPointerAndRef(memberBaseType);
                var member = lookupType.GetMembers(m => m.Name == annotatedMr.MemberName)
                    .FirstOrDefault(m => m is IField or IProperty);
                if (member is IField field)
                    return SubstituteDeclaringTypeArguments(field.ReturnType, memberBaseType);
                if (member is IProperty property)
                    return SubstituteDeclaringTypeArguments(property.ReturnType, memberBaseType);
                if (annotated is { Kind: not TypeKind.Unknown })
                {
                    var substituted = SubstituteDeclaringTypeArguments(annotated, memberBaseType);
                    if (!ReferenceEquals(substituted, annotated)) return substituted;
                }
            }
        }
        if (annotated is { Kind: not TypeKind.Unknown }) return annotated;
        switch (recvExpr)
        {
            case TypeReferenceExpression tre:
                if (TypeFromPrinted(tre.Type, compilation, enclosingNs) is { Kind: not TypeKind.Unknown } printedType)
                    return printedType;
                break;
            case InvocationExpression { Target: MemberReferenceExpression { MemberName: "Reinterpret", TypeArguments.Count: 1 } reMrt }:
                // Reinterpret receiver type is its printed type argument.
                var reAst = reMrt.TypeArguments.First();
                if (reAst.Annotation<TypeResolveResult>()?.Type is { Kind: not TypeKind.Unknown } reAnn) return reAnn;
                if (TypeFromPrinted(reAst, compilation, enclosingNs) is { Kind: not TypeKind.Unknown } rePrinted) return rePrinted;
                return StaticTypeOfExpr(recvExpr);
            case InvocationExpression { Target: MemberReferenceExpression { MemberName: "As", TypeArguments.Count: 2 } asTarget } asInv:
                var aligned = SharedGenericRecovery.AlignUnsafeAsTypeArguments(asInv, compilation, enclosingNs) ?? asTarget.TypeArguments.ElementAt(1);
                if (aligned.Annotation<TypeResolveResult>()?.Type is { Kind: not TypeKind.Unknown } asAnn) return asAnn;
                if (TypeFromPrinted(aligned, compilation, enclosingNs) is { Kind: not TypeKind.Unknown } asPrinted) return asPrinted;
                return StaticTypeOfExpr(recvExpr);
            case CastExpression cast:
                var castCore = (cast.Type as ComposedType)?.BaseType ?? cast.Type;
                if (castCore.Annotation<TypeResolveResult>()?.Type is { Kind: not TypeKind.Unknown } castAnn) return castAnn;
                if (TypeFromPrinted(castCore, compilation, enclosingNs) is { Kind: not TypeKind.Unknown } castPrinted) return castPrinted;
                return StaticTypeOfExpr(recvExpr);
            case IdentifierExpression id:
                var decl = InScopeLocals(id).FirstOrDefault(l => l.Name == id.Identifier);
                if (decl.Type is not null)
                {
                    if (decl.Type.Annotation<TypeResolveResult>()?.Type is { Kind: not (TypeKind.Unknown or TypeKind.TypeParameter) } localAnn)
                        return localAnn;
                    if (TypeFromPrinted(decl.Type, compilation, enclosingNs)
                        is { Kind: not (TypeKind.Unknown or TypeKind.TypeParameter) } localPrinted)
                        return localPrinted;
                }
                if (TypeFromPrinted(new SimpleType(id.Identifier), compilation, enclosingNs)
                    is { Kind: not (TypeKind.Unknown or TypeKind.TypeParameter) } staticPrinted)
                    return staticPrinted;
                break;
            case MemberReferenceExpression mr:
                var baseType = ReceiverExprType(UnwrapParens(mr.Target), context, compilation, enclosingNs, usings);
                if (baseType is not null)
                {
                    var lookupType = StripPointerAndRef(baseType);
                    var member = lookupType.GetMembers(m => m.Name == mr.MemberName)
                        .FirstOrDefault(m => m is IField or IProperty);
                    if (member is IField field) return SubstituteDeclaringTypeArguments(field.ReturnType, baseType);
                    if (member is IProperty property) return SubstituteDeclaringTypeArguments(property.ReturnType, baseType);
                    if (mr.GetSymbol() is IField symbolField)
                        return SubstituteDeclaringTypeArguments(symbolField.ReturnType, baseType);
                    if (mr.GetSymbol() is IProperty symbolProperty)
                        return SubstituteDeclaringTypeArguments(symbolProperty.ReturnType, baseType);
                }
                break;
        }
        var staticType = StaticTypeOfExpr(recvExpr);
        if (staticType is { Kind: not TypeKind.Unknown }) return staticType;
        if (recvExpr is MemberReferenceExpression mrFallback && mrFallback.GetSymbol() is IField fallbackField)
            return fallbackField.ReturnType;
        return null;
    }

    private static bool IsLeakedTypeName(string name) =>
        name.Length >= 2 && (name[0] == '!' || name[0] == '_')
        && name.Skip(1).All(char.IsAsciiDigit);

    private static bool ContainsLeakedTypeParameter(IType type)
    {
        if (type is ITypeParameter tp)
            return IsLeakedTypeName(tp.Name);
        foreach (var arg in type.TypeArguments)
            if (ContainsLeakedTypeParameter(arg)) return true;
        switch (type)
        {
            case ByReferenceType br: return ContainsLeakedTypeParameter(br.ElementType);
            case PointerType ptr: return ContainsLeakedTypeParameter(ptr.ElementType);
            case ArrayType at: return ContainsLeakedTypeParameter(at.ElementType);
            default: return false;
        }
    }

    private static IType SubstituteDeclaringTypeArguments(IType type, IType receiverType)
    {
        receiverType = StripPointerAndRef(receiverType);
        if (receiverType is not ParameterizedType pt || pt.GetDefinition() is not { } receiverDef)
            return type;
        switch (type)
        {
            case ITypeParameter tp when tp.Owner is not IMethod && tp.Index < pt.TypeArguments.Count
                && (tp.Owner is not ITypeDefinition owner
                    || owner.Equals(receiverDef) || owner.FullName == receiverDef.FullName):
                return pt.TypeArguments[tp.Index];
            case ParameterizedType p when p.GetDefinition() is { } pdef:
                var args = p.TypeArguments.Select(a => SubstituteDeclaringTypeArguments(a, receiverType)).ToList();
                return args.SequenceEqual(p.TypeArguments) ? p : new ParameterizedType(pdef, args);
            case ByReferenceType br:
                var brElem = SubstituteDeclaringTypeArguments(br.ElementType, receiverType);
                return brElem.Equals(br.ElementType) ? br : new ByReferenceType(brElem);
            case PointerType ptr:
                var ptrElem = SubstituteDeclaringTypeArguments(ptr.ElementType, receiverType);
                return ptrElem.Equals(ptr.ElementType) ? ptr : new PointerType(ptrElem);
            default:
                return type;
        }
    }

    private static IType StripPointerAndRef(IType type)
    {
        while (true)
        {
            if (type is PointerType pointer) type = pointer.ElementType;
            else if (type is ByReferenceType byRef) type = byRef.ElementType;
            else return type;
        }
    }

    private static IType? StaticTypeOfExpr(Expression e)
    {
        if (e.Annotation<ResolveResult>()?.Type is { } t) return t;
        if (e.Annotation<LocalResolveResult>()?.Type is { } lt) return lt;
        return UnwrapParens(e) switch
        {
            MemberReferenceExpression mr => (mr.GetSymbol() as IField)?.ReturnType
                ?? (mr.GetSymbol() as IProperty)?.ReturnType,
            InvocationExpression iv => (iv.Target.GetSymbol() as IMethod)?.ReturnType
                ?? (iv.Annotation<InvocationResolveResult>()?.Member as IMethod)?.ReturnType,
            CastExpression ce => ce.Annotation<ConversionResolveResult>()?.Type
                ?? ce.Type.Annotation<TypeResolveResult>()?.Type
                ?? StaticTypeOfExpr(ce.Expression),
            _ => null,
        };
    }

    private static bool ConstraintsViolated(IMethod method, InvocationExpression inv)
    {
        for (var gi = 0; gi < method.TypeParameters.Count; gi++)
        {
            var gp = method.TypeParameters[gi];
            // Constructed method: TypeArguments are the substituted arguments. Open definition (fallback
            // resolution): infer the argument from the actual argument types at the call site.
            var ta = gi < method.TypeArguments.Count && method.TypeArguments[gi] is { } substituted
                && substituted.Kind != TypeKind.TypeParameter
                ? substituted
                : InferGenericArgument(method, gi, inv);
            if (ta is null) continue;
            if (gp.HasValueTypeConstraint && ta.IsReferenceType == true) return true;
            if (gp.HasReferenceTypeConstraint && ta.IsReferenceType == false && ta.Kind != TypeKind.TypeParameter) return true;
        }
        return false;
    }

    private static IType? InferGenericArgument(IMethod method, int genericIndex, InvocationExpression inv)
    {
        for (var pi = 0; pi < method.Parameters.Count && pi < inv.Arguments.Count; pi++)
        {
            var expr = inv.Arguments.ElementAt(pi);
            if (expr is DirectionExpression d) expr = d.Expression;
            var argType = expr.Annotation<ResolveResult>()?.Type ?? expr.Annotation<LocalResolveResult>()?.Type;
            if (argType is null) continue;
            if (InferFromType(method.Parameters[pi].Type, argType, genericIndex) is { } found) return found;
        }
        return null;
    }

    private static IType? InferFromType(IType paramType, IType argType, int genericIndex)
    {
        switch (paramType)
        {
            case ByReferenceType br:
                return InferFromType(br.ElementType, argType, genericIndex);
            case ITypeParameter tp when tp.Index == genericIndex && tp.Owner is IMethod:
                return argType;
            case ParameterizedType pt when argType is ParameterizedType at:
                for (var i = 0; i < pt.TypeArguments.Count && i < at.TypeArguments.Count; i++)
                    if (InferFromType(pt.TypeArguments[i], at.TypeArguments[i], genericIndex) is { } found)
                        return found;
                return null;
            default:
                return null;
        }
    }

    private static IMethod? ResolveMethodFallback(InvocationExpression inv, ICompilation? compilation, string enclosingNs,
        IReadOnlyList<UsingDeclaration> usings)
    {
        if (compilation is null || inv.Target is not MemberReferenceExpression mrt) return null;
        string? typeName;
        var arity = 0;
        switch (mrt.Target)
        {
            case TypeReferenceExpression tre:
                typeName = DottedName(tre.Type);
                arity = tre.Type switch
                {
                    SimpleType st => st.TypeArguments.Count,
                    MemberType mt => mt.TypeArguments.Count,
                    _ => 0,
                };
                break;
            case IdentifierExpression id when id.Annotation<TypeResolveResult>() is not null
                || InScopeLocals(id).All(l => l.Name != id.Identifier):
                typeName = id.Identifier;
                arity = id.TypeArguments.Count;
                break;
            default:
                return null;
        }
        if (string.IsNullOrEmpty(typeName)) return null;
        IType? FindType(string ns, string name)
        {
            if (arity > 0)
            {
                var generic = compilation.FindType(new TopLevelTypeName(ns, name, arity));
                if (generic.Kind != TypeKind.Unknown) return generic;
            }
            return compilation.FindType(new TopLevelTypeName(ns, name));
        }
        var segments = typeName.Split('.');
        ITypeDefinition? def = null;
        for (var split = segments.Length - 1; split >= 1 && def is null; split--)
        {
            var ns = string.Join(".", segments.Take(split));
            var name = segments[^1];
            def = FindType(ns, name)?.GetDefinition();
        }
        if (def is null && segments.Length == 1)
        {
            def = FindType(enclosingNs, typeName)?.GetDefinition()
                ?? FindType("", typeName)?.GetDefinition();
            if (def is null)
            {
                // An unqualified static type usually arrives through a using directive.
                foreach (var u in usings)
                {
                    if (u.Namespace is { Length: > 0 } uns
                        && FindType(uns, typeName)?.GetDefinition() is { } found)
                    { def = found; break; }
                }
                for (var ns = enclosingNs; def is null && ns.Length > 0;)
                {
                    var cut = ns.LastIndexOf('.');
                    ns = cut < 0 ? "" : ns[..cut];
                    if (ns.Length > 0)
                        def = FindType(ns, typeName)?.GetDefinition();
                }
            }
        }
        if (def is null) return null;
        int ParamIndex(IMethod candidate, int argIndex, Expression raw)
        {
            if (raw is NamedArgumentExpression named && !string.IsNullOrEmpty(named.Name))
            {
                for (var p = 0; p < candidate.Parameters.Count; p++)
                    if (candidate.Parameters[p].Name == named.Name) return p;
                return -1;
            }
            return argIndex;
        }
        Expression ArgInner(Expression raw) => raw is NamedArgumentExpression named
            ? named.Expression : raw;
        var candidates = def.Methods.Where(m => m.Name == mrt.MemberName && m.Parameters.Count == inv.Arguments.Count).ToList();
        if (candidates.Count == 0) return null;
        // Prefer the overload whose by-ref-ness matches the printed direction arguments, if any.
        // Only a unique match may be returned: the first of several same-arity
        // overloads (Math.Min/Max) would steer repairs to the wrong parameter types.
        // Among by-ref matches, annotated argument types disambiguate further:
        // a candidate whose parameter types cannot accept the annotated types is out.
        var matching = candidates.Where(cand =>
            Enumerable.Range(0, inv.Arguments.Count).All(i =>
            {
                var raw = inv.Arguments.ElementAt(i);
                var pi = ParamIndex(cand, i, raw);
                if (pi < 0) return false;
                var inner = ArgInner(raw);
                return (inner is DirectionExpression)
                    == (cand.Parameters[pi].Type.Kind == TypeKind.ByReference);
            })).ToList();
        if (matching.Count == 1) return matching[0];
        var compatible = matching.Where(cand =>
            Enumerable.Range(0, inv.Arguments.Count).All(i =>
            {
                var raw = inv.Arguments.ElementAt(i);
                var pi = ParamIndex(cand, i, raw);
                if (pi < 0) return false;
                var arg = ArgInner(raw);
                if (arg is DirectionExpression d) arg = d.Expression;
                var argType = arg.Annotation<ResolveResult>()?.Type ?? arg.Annotation<LocalResolveResult>()?.Type;
                if (argType is null) return true;
                var paramType = cand.Parameters[pi].Type;
                var elem = paramType is ByReferenceType br ? br.ElementType : paramType;
                if (elem.Kind == TypeKind.TypeParameter) return true;
                if (argType.IsKnownType(KnownTypeCode.Object)) return true;
                return elem.FullName == argType.FullName;
            })).ToList();
        return compatible.Count == 1 ? compatible[0] : null;
    }

    private static string? DottedName(AstType? type) => type switch
    {
        SimpleType s => s.Identifier,
        MemberType m => DottedName(m.Target) is { } head ? head + "." + m.MemberName : null,
        _ => null,
    };

    private static void AlignErasedDelegateReceiverCasts(SyntaxTree tree)
    {
        foreach (var inv in AstWalk.Collect<InvocationExpression>(tree))
        {
            if (inv.Parent is null || inv.Arguments.Count != 1) continue;
            if (inv.Target is not MemberReferenceExpression { MemberName: "AddListener" or "RemoveListener", TypeArguments.Count: 0 } mre) continue;
            if (UnwrapParens(mre.Target) is not CastExpression cast) continue;
            AstNodeCollection<AstType>? recvTypeArgs = cast.Type switch
            {
                SimpleType { Identifier: var rn, TypeArguments.Count: 1 } st when rn.EndsWith("UnityEvent", StringComparison.Ordinal) => st.TypeArguments,
                MemberType { MemberName: var rn, TypeArguments.Count: 1 } mt when rn.EndsWith("UnityEvent", StringComparison.Ordinal) => mt.TypeArguments,
                _ => null,
            };
            if (recvTypeArgs is null) continue;
            var singleRecvArg = recvTypeArgs.Single();
            if (singleRecvArg is not PrimitiveType { Keyword: "object" }
                && DottedName(singleRecvArg) is not ("System.Object" or "Object" or "global::System.Object"))
                continue;

            var arg = UnwrapParens(inv.Arguments.Single());
            if (arg is NamedArgumentExpression na) arg = UnwrapParens(na.Expression);
            var delAstType = FindDelegateAstType(arg, inv);
            var delArgs = delAstType switch
            {
                SimpleType { TypeArguments.Count: >= 1 and <= 4 } dst => dst.TypeArguments.ToList(),
                MemberType { TypeArguments.Count: >= 1 and <= 4 } dmt => dmt.TypeArguments.ToList(),
                _ => null,
            };
            if (delArgs is null) continue;
            recvTypeArgs.Clear();
            foreach (var da in delArgs) recvTypeArgs.Add(da.Clone());
        }

        static AstType? FindDelegateAstType(Expression arg, InvocationExpression inv)
        {
            switch (arg)
            {
                case CastExpression ce:
                    return ce.Type;
                case ObjectCreateExpression oce:
                    return oce.Type;
                case InvocationExpression { Target: MemberReferenceExpression { MemberName: "Reinterpret", TypeArguments.Count: 1 } ri }:
                    return ri.TypeArguments.First();
                case IdentifierExpression id:
                    var method = inv.GetParent<MethodDeclaration>();
                    if (method is not null)
                    {
                        foreach (var vds in method.Descendants.OfType<VariableDeclarationStatement>())
                        {
                            if (vds.Variables.Any(v => v.Name == id.Identifier))
                                return vds.Type;
                        }
                        foreach (var pd in method.Parameters)
                        {
                            if (pd.Name == id.Identifier) return pd.Type;
                        }
                    }
                    break;
            }
            var t = arg.Annotation<ResolveResult>()?.Type ?? arg.Annotation<LocalResolveResult>()?.Type;
            return t is ParameterizedType { Kind: TypeKind.Delegate, TypeArguments.Count: >= 1 and <= 4 }
                ? new TypeSystemAstBuilder().ConvertType(t)
                : null;
        }
    }

}
