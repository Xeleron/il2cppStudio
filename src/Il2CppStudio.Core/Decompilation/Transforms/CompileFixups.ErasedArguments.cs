using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Decompilation.Transforms.Casts;
using Il2CppStudio.Core.Decompilation.Transforms.ErasedArguments;
using Il2CppStudio.Core.Decompilation.Transforms.ExplicitInterfaces;
using Il2CppStudio.Core.Decompilation.Transforms.Iterators;
using Il2CppStudio.Core.Decompilation.Transforms.Reinterprets;
using Il2CppStudio.Core.Config;
using Il2CppStudio.Core.Workspace;
using CallInstruction = ICSharpCode.Decompiler.IL.CallInstruction;
using static Il2CppStudio.Core.Decompilation.Transforms.ErasedArguments.ErasedArgumentWitnesses;

namespace Il2CppStudio.Core.Decompilation.Transforms;

public static partial class CompileFixups
{
    internal static void RepairErasedArguments(SyntaxTree tree, ICompilation? compilation = null, Il2CppStudio.Core.Metadata.MetadataModel? model = null)
    {
        var enclosingNs = "";
        var nsSeen = false;
        var usings = new List<UsingDeclaration>();
        var invocations = new List<InvocationExpression>();
        AstWalk.ForEachNode(tree, n =>
        {
            if (!nsSeen && n is NamespaceDeclaration ns)
            {
                nsSeen = true;
                enclosingNs = ns.Name ?? "";
            }
            else if (compilation is not null && n is UsingDeclaration u) usings.Add(u);
            else if (n is InvocationExpression inv) invocations.Add(inv);
        });
        foreach (var inv in invocations)
        {
            // Lookup repairs have their own receiver and slot proof. Never
            // redirect the receiver or infer an out slot from a fallback overload.
            if (inv.Target is MemberReferenceExpression { MemberName: "FindEntry" or "TryGetValue" }) continue;
            if (inv.Target is MemberReferenceExpression { MemberName: "As", TypeArguments.Count: 2 })
                SharedGenericRecovery.AlignUnsafeAsTypeArguments(inv, compilation, enclosingNs);
            else if (inv.Target is MemberReferenceExpression { Target: var rawReceiver }
                && UnwrapParens(rawReceiver) is InvocationExpression asInv)
                SharedGenericRecovery.AlignUnsafeAsTypeArguments(asInv, compilation, enclosingNs);
            var method = (inv.Target.Annotation<MemberResolveResult>()?.Member ?? inv.Target.GetSymbol()) as IMethod
                ?? ResolveMethodFallback(inv, compilation, enclosingNs, usings);
            var candidates = method is null
                ? ReceiverTypeCandidates(inv, compilation, enclosingNs, usings).Where(c => c.Parameters.Count >= inv.Arguments.Count
                    && c.Parameters.Skip(inv.Arguments.Count).All(p => p.IsOptional)).ToList()
                : [];
            if (method is null && candidates.Count == 1) method = candidates[0];
            if (method is not null && inv.Arguments.Count > method.Parameters.Count) continue;
            if (method is not null && method.Parameters.Skip(inv.Arguments.Count).Any(p => !p.IsOptional)) continue;
            // Cross-argument recovery: a generic call whose inference the erased
            // shared body breaks — M<T>(Holder<T>, T) printed as
            // M((Holder<Map<object,object>>)Map<object,object>.pool_, (object)value).
            // An (object)/Reinterpret<object> wrapper at a T position still carries
            // the concrete inner type; that fixes T for the whole call, and the
            // other arguments' erased generic spellings are rewritten to match.
            var defMethod = method?.MemberDefinition as IMethod ?? method;

            if (defMethod is not null && defMethod.TypeParameters.Count > 0)
            {
                var subs = new Dictionary<int, IType>();
                var consistent = true;
                var conflictIndex = -1;
                var shapeCandidates = new Dictionary<int, List<IType>>();
                var strongCandidates = new Dictionary<int, List<IType>>();
                Dictionary<AstType, ReinterpretWitness>? repairedWrappers = null;
                var erasedSubs = new Dictionary<int, IType>();
                var erasedConflict = false;
                var erasedConflictIndex = -1;
                for (var i = 0; i < inv.Arguments.Count; i++)
                {
                    var rawArgNode = inv.Arguments.ElementAt(i);
                    var namedArgNode = rawArgNode as NamedArgumentExpression;
                    var paramIndex = i;
                    if (namedArgNode is not null && !string.IsNullOrEmpty(namedArgNode.Name))
                    {
                        var byName = defMethod.Parameters.Select((p, idx) => (p, idx))
                            .FirstOrDefault(x => x.p.Name == namedArgNode.Name);
                        if (byName.p is null) continue;
                        paramIndex = byName.idx;
                    }
                    if (paramIndex >= defMethod.Parameters.Count) continue;
                    var paramTypeNode = defMethod.Parameters[paramIndex].Type;
                    var paramElem = paramTypeNode is ByReferenceType paramByRef ? paramByRef.ElementType : paramTypeNode;
                    var rawArg = namedArgNode?.Expression ?? rawArgNode;
                    if (rawArg is DirectionExpression dirArg) rawArg = dirArg.Expression;
                    var unwrappedShape = UnwrapErasedWrapper(rawArg);
                    ErasedArgumentWitnesses.Collect(rawArg, unwrappedShape, defMethod, paramElem, e => ExpressionType(inv, e, compilation, enclosingNs, usings),
                        compilation, enclosingNs, shapeCandidates, strongCandidates, ref repairedWrappers);
                    if (paramElem is not ITypeParameter tp || tp.Owner is not IMethod) continue;
                    // Erasure signal: an (object)/Reinterpret<object> wrapper at this
                    // position, or an explicit <object> type argument on the target.
                    var unwrapped = unwrappedShape;
                    var printedErased = unwrapped is not null
                        || (inv.Target is MemberReferenceExpression { TypeArguments.Count: > 0 } pt4
                            && tp.Index < pt4.TypeArguments.Count
                            && IsPrintedObjectType(pt4.TypeArguments.ElementAt(tp.Index)));
                    if (!printedErased) continue;
                    var t = ExpressionType(inv, unwrapped ?? UnwrapParens(rawArg), compilation, enclosingNs, usings);
                    if (t is null || t.Kind is TypeKind.TypeParameter or TypeKind.Unknown || t.IsKnownType(KnownTypeCode.Object)) continue;
                    if (UnwrapParens(unwrapped ?? rawArg) is NullReferenceExpression) continue;
                    if (!CandidateFits(t, tp)) continue;
                    // A printed explicit argument already decides this parameter;
                    // a wrapper's inner register type must agree with it.
                    if (inv.Target is MemberReferenceExpression { TypeArguments.Count: > 0 } pt5
                        && tp.Index < pt5.TypeArguments.Count
                        && pt5.TypeArguments.ElementAt(tp.Index) is PrimitiveType { Keyword: var kw } && kw != "object"
                        && !CandidateMatchesKeyword(t, kw)) continue;
                    if (erasedSubs.TryGetValue(tp.Index, out var existing) && !existing.Equals(t)) { erasedConflict = true; erasedConflictIndex = tp.Index; }
                    else erasedSubs[tp.Index] = t;
                }
                // A strong concrete shape (typed container, not a wrapper's raw inner
                // value) is a real inference source and wins over weak erased values.
                foreach (var (j, cands) in strongCandidates)
                {
                    var distinct = cands.Where(c => CandidateFits(c, defMethod.TypeParameters[j])).ToList();
                    if (distinct.Count == 1) subs[j] = distinct[0];
                    else if (distinct.Count > 1) { consistent = false; conflictIndex = j; break; }
                }
                if (consistent)
                {
                    var hadStrong = strongCandidates.Count > 0;
                    foreach (var (j, t) in erasedSubs)
                    {
                        if (subs.ContainsKey(j) || !CandidateFits(t, defMethod.TypeParameters[j])) continue;
                        if (hadStrong)
                        {
                            subs[j] = t;
                            continue;
                        }
                        if (erasedConflict && erasedConflictIndex == j) continue;
                        if (subs.TryGetValue(j, out var existingWeak) && !existingWeak.Equals(t)) { consistent = false; conflictIndex = j; break; }
                        subs[j] = t;
                    }
                    if (consistent && erasedConflict && !subs.ContainsKey(erasedConflictIndex))
                    { consistent = false; conflictIndex = erasedConflictIndex; }
                }
                var conflictResolved = false;
                if (!consistent || subs.Count == 0)
                {
                    // Conflicting candidates (a canonical-spec argument against the
                    // enclosing type's own parameter) cannot infer: the enclosing
                    // parameter is the definition body's real shape, so it wins and
                    // the conflicting argument is cast through object to match.
                    var enclosingDef = inv.GetParent<TypeDeclaration>()?.GetSymbol() as ITypeDefinition;
                    var toResolve = consistent ? shapeCandidates.Where(kv => kv.Value.Count > 1).Select(kv => kv.Key).ToList() : [conflictIndex];
                    foreach (var j in toResolve)
                    {
                        if (!shapeCandidates.TryGetValue(j, out var cands)) continue;
                        var preferred = cands.Where(c => IsEnclosingTypeParameterCandidate(c, enclosingDef)).ToList();
                        if (preferred.Count != 1) continue;
                        subs = new Dictionary<int, IType> { [j] = preferred[0] };
                        consistent = true;
                        conflictResolved = true;
                    }
                }
                // One shape candidate from a cast argument, with another argument
                // erased to object: inference cannot cross a duplicate-copy identity
                // gap between the cast type and the parameter type, so make the
                // candidate explicit and cast the erased argument to it.
                var explicitSingle = false;
                MemberReferenceExpression? singleMr = null;
                IdentifierExpression? singleId = null;
                AstType? printedSingleArg = inv.Target switch
                {
                    MemberReferenceExpression { TypeArguments.Count: <= 1 } smr => smr.TypeArguments.FirstOrDefault(),
                    IdentifierExpression { TypeArguments.Count: <= 1 } sid => sid.TypeArguments.FirstOrDefault(),
                    _ => null,
                };
                if (consistent && subs.Count == 0 && defMethod.TypeParameters.Count == 1
                    && (inv.Target is MemberReferenceExpression { TypeArguments.Count: <= 1 } || inv.Target is IdentifierExpression { TypeArguments.Count: <= 1 })
                    && (printedSingleArg is null || IsPrintedObjectType(printedSingleArg))
                    && shapeCandidates.TryGetValue(0, out var singleCands) && singleCands.Count == 1
                    && CandidateFits(singleCands[0], defMethod.TypeParameters[0])
                    && (printedSingleArg is not null || inv.Arguments.Any(a => UnwrapParens(a) is CastExpression)
                        && inv.Arguments.Any(a => a is not DirectionExpression
                            && StaticTypeOfExpr(UnwrapParens(a)) is { } ot && ot.IsKnownType(KnownTypeCode.Object))))
                {
                    subs[0] = singleCands[0];
                    explicitSingle = true;
                    singleMr = inv.Target as MemberReferenceExpression;
                    singleId = inv.Target as IdentifierExpression;
                }
                if (consistent && subs.Count == 0)
                    UnwrapPrintedByRefArguments(inv, defMethod, compilation, enclosingNs);
                if (consistent && subs.Count > 0)
                {
                    var hasErasedPrintedTypeArg = inv.Target is MemberReferenceExpression { TypeArguments.Count: > 1 } explicitTarget
                        && explicitTarget.TypeArguments.Any(t => t is PrimitiveType { Keyword: "object" } || t.ToString() is "object" or "System.Object");
                    for (var i = 0; i < inv.Arguments.Count; i++)
                    {
                        var rawArgNode = inv.Arguments.ElementAt(i);
                        var namedArgNode = rawArgNode as NamedArgumentExpression;
                        var argI = namedArgNode?.Expression ?? rawArgNode;
                        var paramIndex = i;
                        if (namedArgNode is not null && !string.IsNullOrEmpty(namedArgNode.Name))
                        {
                            var byName = defMethod.Parameters.Select((p, idx) => (p, idx))
                                .FirstOrDefault(x => x.p.Name == namedArgNode.Name);
                            if (byName.p is null) continue;
                            paramIndex = byName.idx;
                        }
                        if (paramIndex >= defMethod.Parameters.Count) continue;
                        var originalParam = defMethod.Parameters[paramIndex].Type;
                        var substituted = SubstituteTypeParams(originalParam, subs);
                        if (substituted is ByReferenceType byRefSubst)
                        {
                            // `in T`/`ref T` parameter: an erased (object) wrapper around a
                            // value of the element type does not bind (CS1503); the identity
                            // substitution above would otherwise skip the argument entirely.
                            if (argI is not DirectionExpression
                                && UnwrapErasedWrapper(argI) is { } byRefUnwrapped
                                && StaticTypeOfExpr(byRefUnwrapped) is { } byRefExprType
                                && byRefExprType.Equals(byRefSubst.ElementType))
                            {
                                if (namedArgNode is not null) namedArgNode.Expression = byRefUnwrapped.Detach();
                                else argI.ReplaceWith(byRefUnwrapped.Detach());
                            }
                            continue;
                        }
                        if (substituted.Equals(originalParam)) continue;
                        // Partial substitution would spell the callee's remaining
                        // parameters at this call site (unbound names); only a
                        // fully concrete substituted type may rewrite the argument.
                        if (HasForeignTypeParameter(substituted, inv)) continue;
                        if (argI is DirectionExpression) continue;
                        if (ErasedArgumentWitnesses.RetargetErasedReinterpret(argI, originalParam, substituted, repairedWrappers)) continue;
                        var unwrapped = UnwrapErasedWrapper(argI);
                        if (unwrapped is not null && ExpressionType(inv, unwrapped, compilation, enclosingNs, usings) is { } exprType && exprType.Equals(substituted))
                        {
                            if (namedArgNode is not null) namedArgNode.Expression = unwrapped.Detach();
                            else argI.ReplaceWith(unwrapped.Detach());
                            continue;
                        }
                        if (conflictResolved && unwrapped is null && argI is not CastExpression
                            && ExpressionType(inv, UnwrapParens(argI), compilation, enclosingNs, usings) is { } conflictType && !conflictType.Equals(substituted))
                        {
                            var wrapped = new CastExpression(new TypeSystemAstBuilder().ConvertType(substituted),
                                new CastExpression(new PrimitiveType("object"), argI.Clone()));
                            if (namedArgNode is not null) namedArgNode.Expression = wrapped;
                            else argI.ReplaceWith(wrapped);
                            continue;
                        }
                        if (argI is CastExpression castI
                            && (conflictResolved || explicitSingle || !hasErasedPrintedTypeArg)
                            && !(ExpressionType(inv, castI.Expression, compilation, enclosingNs, usings) is { } castOperandType && castOperandType.Equals(substituted)
                                && (castI.Type is SimpleType castSimple && castSimple.TypeArguments.Any(IsPrintedObjectType)
                                    || castI.Type is MemberType castMember && castMember.TypeArguments.Any(IsPrintedObjectType))))
                        {
                            var substitutedIsReference = substituted.IsReferenceType == true
                                || substituted.Kind is TypeKind.Interface or TypeKind.Class or TypeKind.Delegate;
                            if (IsPrintedObjectType(castI.Type) && substitutedIsReference
                                && (IsIntegral(ExpressionType(inv, castI.Expression, compilation, enclosingNs, usings) ?? StaticTypeOfExpr(castI.Expression) ?? substituted)
                                    || IsOpaqueNativeSource(castI.Expression))
                                && !(ExpressionType(inv, castI.Expression, compilation, enclosingNs, usings) is { } erasedOperandType
                                    && (erasedOperandType.Equals(substituted) || erasedOperandType.Kind is TypeKind.Class or TypeKind.Interface or TypeKind.Delegate)))
                            {
                                var reinterpreted = NativeIntrinsicsAst.Reinterpret(
                                    new TypeSystemAstBuilder().ConvertType(substituted), castI.Expression.Detach());
                                if (namedArgNode is not null) namedArgNode.Expression = reinterpreted;
                                else argI.ReplaceWith(reinterpreted);
                                continue;
                            }
                            if (!(IsIntegral(substituted) && !OperandCastableToIntegral(inv, castI.Expression, compilation, enclosingNs)))
                                castI.Type.ReplaceWith(new TypeSystemAstBuilder().ConvertType(substituted));
                            if (substituted is ParameterizedType { TypeArguments.Count: 1 } singleArg
                                && singleArg.TypeArguments[0] is ParameterizedType innerConcrete
                                && innerConcrete.GetDefinition() is { } innerDef)
                            {
                                foreach (var tre in castI.Expression.Descendants.OfType<TypeReferenceExpression>().ToList())
                                {
                                    if (tre.Parent is MemberReferenceExpression { } ownerMr
                                        && (ownerMr.Annotation<MemberResolveResult>()?.Member ?? ownerMr.GetSymbol()) is IMember ownerMember
                                        && ownerMember.DeclaringType?.GetDefinition()?.Equals(innerDef) == true
                                        && tre.Type.Descendants.Any(t => t is PrimitiveType { Keyword: "object" }))
                                        tre.Type.ReplaceWith(new TypeSystemAstBuilder().ConvertType(innerConcrete));
                                }
                            }
                        }
                    }
                    var printedTargetArgs = inv.Target switch
                    {
                        MemberReferenceExpression mrt => mrt.TypeArguments,
                        IdentifierExpression idt => idt.TypeArguments,
                        _ => null,
                    };
                    if (printedTargetArgs is not null
                        && printedTargetArgs.Count == defMethod.TypeParameters.Count && !explicitSingle)
                    {
                        for (var j = 0; j < printedTargetArgs.Count; j++)
                        {
                            if (!IsPrintedObjectType(printedTargetArgs.ElementAt(j))) continue;
                            if (!subs.TryGetValue(j, out var subType) || !CandidateFits(subType, defMethod.TypeParameters[j])) continue;
                            printedTargetArgs.ElementAt(j).ReplaceWith(new TypeSystemAstBuilder().ConvertType(subType));
                        }
                    }
                    if (explicitSingle && singleMr is not null)
                    {
                        var explicitAst = new TypeSystemAstBuilder().ConvertType(subs[0]);
                        if (singleMr.TypeArguments.Count == 0) singleMr.TypeArguments.Add(explicitAst);
                        else singleMr.TypeArguments.First().ReplaceWith(explicitAst);
                    }
                    if (explicitSingle && singleId is not null)
                    {
                        var explicitAst = new TypeSystemAstBuilder().ConvertType(subs[0]);
                        if (singleId.TypeArguments.Count == 0) singleId.TypeArguments.Add(explicitAst);
                        else singleId.TypeArguments.First().ReplaceWith(explicitAst);
                    }
                }
            }
            for (var i = 0; i < inv.Arguments.Count; i++)
            {
                var arg = inv.Arguments.ElementAt(i);
                var named = arg as NamedArgumentExpression;
                var dir = (named?.Expression ?? arg) as DirectionExpression;
                if (dir is not null && dir.FieldDirection is FieldDirection.Ref or FieldDirection.Out)
                {
                    if (dir.FieldDirection == FieldDirection.Out && method is not null
                        && dir.Expression is IdentifierExpression outId)
                        TryRetargetOutLocal(inv, method, named, outId, i, compilation, enclosingNs, usings);
                    else if (dir.FieldDirection == FieldDirection.Out && method is not null
                        && dir.Expression is OutVarDeclarationExpression outVar)
                        TryRetargetOutVar(inv, method, named, outVar, i, compilation, enclosingNs, usings);
                    continue;
                }
                var inner = dir?.Expression ?? named?.Expression ?? arg;
                var argType = inner.Annotation<ResolveResult>()?.Type ?? inner.Annotation<LocalResolveResult>()?.Type;
                // A Reinterpret<T> wrapper's annotations resolve against the generic
                // definition (its own type parameter), but the printed type argument
                // is the erased instantiation the call was lifted with.
                if ((argType is null || argType.Kind == TypeKind.TypeParameter)
                    && inner is InvocationExpression { Target: MemberReferenceExpression { MemberName: "Reinterpret", TypeArguments.Count: 1 } rw }
                    && rw.TypeArguments.First().Annotation<TypeResolveResult>()?.Type is { } wrappedType)
                    argType = wrappedType;
                if (argType is null && inner is InvocationExpression innerInv)
                {
                    argType = (innerInv.Target.GetSymbol() as IMethod)?.ReturnType
                        ?? (innerInv.Annotation<InvocationResolveResult>()?.Member as IMethod)?.ReturnType;
                    if (argType is null)
                    {
                        var innerCands = ReceiverTypeCandidates(innerInv, compilation, enclosingNs, usings);
                        if (innerCands.Count == 1) argType = innerCands[0].ReturnType;
                    }
                }
                if (argType is null && UnwrapParens(inner) is MemberReferenceExpression innerMr)
                    argType = (innerMr.GetSymbol() as IField)?.ReturnType
                        ?? (innerMr.GetSymbol() as IProperty)?.ReturnType;
                if ((argType is null || argType.Kind == TypeKind.TypeParameter) && inner is IdentifierExpression idExpr)
                {
                    // Erased shared code leaves the annotation as a dummy type parameter; the
                    // declared local type is the proof of the argument's static type.
                    var decl = inv.GetParent<MethodDeclaration>()?.Descendants.OfType<VariableDeclarationStatement>()
                        .FirstOrDefault(v => v.Variables.Any(x => x.Name == idExpr.Identifier));
                    if (decl?.Type.Annotation<TypeResolveResult>()?.Type is { Kind: not TypeKind.TypeParameter } declared)
                        argType = declared;
                    else if (decl is not null && TypeFromPrinted(decl.Type, compilation, enclosingNs)
                        is { Kind: not (TypeKind.TypeParameter or TypeKind.Unknown) } printedDecl)
                        argType = printedDecl;
                }
                if (IsErasedDefault(inner)
                    && ReceiverElementAst(inv, compilation, enclosingNs, usings) is { } dvElemAst && dvElemAst.ToString() != "object")
                {
                    Expression dvReplacement = new DefaultValueExpression(dvElemAst);
                    if (named is not null) named.Expression = dvReplacement;
                    else if (dir is not null) dir.ReplaceWith(dvReplacement);
                    else arg.ReplaceWith(dvReplacement);
                    continue;
                }
                var paramIndex = i;
                if (method is not null && named is not null && !string.IsNullOrEmpty(named.Name))
                {
                    var byName = method.Parameters.Select((p, idx) => (p, idx)).FirstOrDefault(x => x.p.Name == named.Name);
                    if (byName.p is null) continue;
                    paramIndex = byName.idx;
                }
                IType elementType;
                if (method is not null)
                {
                    if (paramIndex >= method.Parameters.Count) continue;
                    var paramType = method.Parameters[paramIndex].Type;
                    elementType = paramType is ByReferenceType br ? br.ElementType : paramType;
                }
                else elementType = argType!;
                // An integral literal in a proven bool slot is the erased
                // 0/1 spelling; the bool literal is the same value.
                if (elementType is not null && elementType.IsKnownType(KnownTypeCode.Boolean)
                    && !EnvSwitches.IsOn(EnvSwitches.NoBoolArgumentRespell)
                    && dir is null && method is not null
                    && BoolSlotUnambiguous(method, paramIndex, inv.Arguments.Count)
                    && inner is PrimitiveExpression { Value: int boolLiteral and (0 or 1) })
                {
                    var boolReplacement = new PrimitiveExpression(boolLiteral != 0);
                    if (named is not null) named.Expression = boolReplacement;
                    else arg.ReplaceWith(boolReplacement);
                    Diagnostics.ShapeCounters.Hit("bool-argument:literal-respell");
                    continue;
                }
                if (elementType is not null && elementType.Kind == TypeKind.TypeParameter)
                {
                    // Fallback resolution returns the generic definition; the printed
                    // explicit type argument at this call site is its substitution.
                    if (method is not null && inv.Target is MemberReferenceExpression { TypeArguments.Count: > 0 } printedTarget
                        && elementType is ITypeParameter tp && tp.Owner is IMethod
                        && tp.Index < printedTarget.TypeArguments.Count
                        && tp.Index < method.TypeParameters.Count
                        && Equals(tp.Owner, method.MemberDefinition))
                    {
                        var printedAst = printedTarget.TypeArguments.ElementAt(tp.Index);
                        var printedArg = printedAst.Annotation<TypeResolveResult>()?.Type
                            ?? TypeFromPrinted(printedAst, compilation, enclosingNs);
                        if (printedArg is { Kind: not (TypeKind.TypeParameter or TypeKind.Unknown) })
                            elementType = printedArg;
                    }
                }
                if (method is not null)
                {
                    // Fallback resolution can return the generic definition. Substitute the
                    // receiver's instantiation into the parameter type before any cast is built.
                    var methodReceiverType = ReceiverTypeOf(inv, compilation, enclosingNs, usings);
                    if (methodReceiverType is not null && elementType is not null)
                        elementType = SubstituteDeclaringTypeArguments(elementType, methodReceiverType);
                }
                if (elementType is not null && elementType.Kind == TypeKind.TypeParameter)
                {
                    // The receiver's spelled generic argument carries the concrete element type.
                    var recvAst = inv.Target switch
                    {
                        MemberReferenceExpression mrt when UnwrapParens(mrt.Target) is InvocationExpression { Target: MemberReferenceExpression { MemberName: "Reinterpret" } reMrt }
                            => reMrt.TypeArguments.FirstOrDefault(),
                        MemberReferenceExpression mrtAs when UnwrapParens(mrtAs.Target) is InvocationExpression asInvRecv
                            && asInvRecv.Target is MemberReferenceExpression { MemberName: "As", TypeArguments.Count: 2 } asMrt
                            => asMrt.TypeArguments.ElementAt(1),
                        MemberReferenceExpression mrtType when UnwrapParens(mrtType.Target) is TypeReferenceExpression tre
                            => tre.Type,
                        PointerReferenceExpression prt when UnwrapParens(prt.Target) is CastExpression cast => cast.Type,
                        _ => null,
                    };
                    var recvTypeCandidate = recvAst is null ? null
                        : recvAst.Annotation<TypeResolveResult>()?.Type
                            ?? TypeFromPrinted(recvAst, compilation, enclosingNs);
                    if (recvTypeCandidate is ParameterizedType recvPt && recvPt.TypeArguments.Count > 0)
                    {
                        var recvIndex = elementType is ITypeParameter recvTp ? recvTp.Index : 0;
                        if (recvIndex < recvPt.TypeArguments.Count)
                            elementType = recvPt.TypeArguments[recvIndex];
                        else
                            elementType = recvPt.TypeArguments[0];
                    }
                }
                // Printed primitive type arguments carry no annotations (and the
                // early-stage tree spells parameters as `!0`), but the printed text
                // at this call site is still evidence: a Reinterpret<object> wrapper
                // is erased by construction, and a primitive explicit argument on
                // the target names the element type directly.
                var printedErasedWrapper = inner is InvocationExpression { Target: MemberReferenceExpression { MemberName: "Reinterpret", TypeArguments.Count: 1 } rw3 }
                    && (IsPrintedObjectType(rw3.TypeArguments.First()) || IsLeakedPlaceholderType(rw3.TypeArguments.First()));
                // An `(object)expr` cast argument is erased by construction too: the
                // shared body boxed the value, and the cast target is the proof.
                var objectCastWrapper = inner is CastExpression objectCastNode && IsPrintedObjectType(objectCastNode.Type);
                var erasedDefault = IsErasedDefault(inner);
                AstType? printedElemAst = null;
                if (elementType is ITypeParameter tp3 && tp3.Owner is IMethod
                    && inv.Target is MemberReferenceExpression { TypeArguments.Count: > 0 } pt3
                    && tp3.Index < pt3.TypeArguments.Count
                    && pt3.TypeArguments.ElementAt(tp3.Index) is PrimitiveType { Keyword: not "object" } printedPrim)
                    printedElemAst = printedPrim.Clone();
                if (elementType is ITypeParameter && printedElemAst is null
                    && ReceiverElementAst(inv, compilation, enclosingNs, usings) is { } recvPrintedElem && recvPrintedElem.ToString() != "object")
                {
                    // A pointer receiver's cast type carries the concrete generic argument
                    // (`(UnsafeList<int>*)…`), while the resolved definition still names `T`.
                    printedElemAst = recvPrintedElem;
                    if (TypeFromPrinted(recvPrintedElem, compilation, enclosingNs) is { } recvPrintedType
                        && recvPrintedType.Kind is not (TypeKind.TypeParameter or TypeKind.Unknown))
                        elementType = recvPrintedType;
                }
                if ((argType is null || argType.Equals(elementType)) && !printedErasedWrapper && !objectCastWrapper)
                {
                    // Annotation-free fallback: an erased `object` local bound (as `in`) to a
                    // concretely-spelled generic receiver needs the element cast the annotations
                    // cannot prove (they resolve to dummy type parameters on both sides).
                    if (dir is not null && dir.FieldDirection == FieldDirection.In
                        && inner is IdentifierExpression idExpr2
                        && DeclaredTypeText(inv, idExpr2.Identifier) == "object"
                        && ReceiverElementAst(inv, compilation, enclosingNs, usings) is { } elemAst && elemAst.ToString() != "object")
                    {
                        var cast = new CastExpression(elemAst, inner.Clone());
                        if (named is not null) named.Expression = cast;
                        else dir.ReplaceWith(cast);
                    }
                    continue;
                }
                if (method is null && (objectCastWrapper || printedErasedWrapper)
                    && ReceiverElementAst(inv, compilation, enclosingNs, usings) is { } recvElemAst && recvElemAst.ToString() != "object")
                {
                    // The method did not resolve (Reinterpret/pointer receiver), but the
                    // receiver's concrete element type names the parameter type directly.
                    var recvOperand = inner is CastExpression ocRecv ? ocRecv.Expression
                        : printedErasedWrapper && inner is InvocationExpression { Arguments.Count: 1 } erasedInv
                            && erasedInv.Target is MemberReferenceExpression { MemberName: "Reinterpret" }
                            ? erasedInv.Arguments.Single()
                            : inner;
                    var recvElemType = recvElemAst.Annotation<TypeResolveResult>()?.Type;
                    var recvIntegral = recvElemType is not null ? IsIntegral(recvElemType)
                        : recvElemAst is PrimitiveType { Keyword: var recvKw }
                            && recvKw is "sbyte" or "byte" or "short" or "ushort" or "int" or "uint" or "long" or "ulong";
                    if (recvIntegral && !OperandCastableToIntegral(inv, recvOperand, compilation, enclosingNs)) continue;
                    var recvCast = CastToElementType(inv, recvElemAst, recvElemType, recvOperand.Clone(), recvOperand, compilation, enclosingNs);
                    if (named is not null) named.Expression = recvCast;
                    else if (dir is not null && dir.FieldDirection is FieldDirection.Ref or FieldDirection.Out)
                        dir.Expression = recvCast;
                    else if (dir is not null) dir.ReplaceWith(recvCast);
                    else arg.ReplaceWith(recvCast);
                    continue;
                }
                if (elementType is ITypeParameter elemTp && method?.DeclaringType?.GetDefinition() is { } methodDeclDef)
                {
                    // Definition-body parameter (`!0`, ownerless dummy in erased shared
                    // code): the receiver's instantiated type carries the concrete
                    // argument this call site binds.
                    var receiverExpr = inv.Target switch
                    {
                        MemberReferenceExpression mrt2 => UnwrapParens(mrt2.Target),
                        PointerReferenceExpression prt2 => UnwrapParens(prt2.Target),
                        _ => null,
                    };
                    IType? recvType0 = ReceiverTypeOf(inv, compilation, enclosingNs, usings);
                    if (recvType0 is null && receiverExpr is not null)
                        recvType0 = StaticTypeOfExpr(receiverExpr);
                    if (recvType0 is not null)
                    {
                        var recvCore = recvType0 is PointerType ptrType ? ptrType.ElementType : recvType0;
                        if (recvCore is ByReferenceType refType) recvCore = refType.ElementType;
                        if (recvCore is ParameterizedType pt && pt.GetDefinition() is { } ptDef && ptDef.Equals(methodDeclDef)
                            && elemTp.Index < pt.TypeArguments.Count)
                            elementType = pt.TypeArguments[elemTp.Index];
                    }
                    if (elementType is ITypeParameter && receiverExpr is InvocationExpression recvInv)
                    {
                        // Receiver resolved only to the open definition: the printed
                        // Reinterpret<T>/Unsafe.As<Real, Shared> type argument still names
                        // the concrete element type.
                        var recvArgAst = recvInv.Target switch
                        {
                            MemberReferenceExpression { MemberName: "Reinterpret", TypeArguments.Count: 1 } reMrt3
                                => reMrt3.TypeArguments.First(),
                            MemberReferenceExpression { MemberName: "As", TypeArguments.Count: 2 } asMrt3
                                => SharedGenericRecovery.AlignUnsafeAsTypeArguments(recvInv, compilation, enclosingNs) ?? asMrt3.TypeArguments.ElementAt(1),
                            _ => null,
                        };
                        var recvArgAsts = recvArgAst switch
                        {
                            SimpleType st => st.TypeArguments.ToList(),
                            MemberType mt => mt.TypeArguments.ToList(),
                            _ => null,
                        };
                        if (recvArgAsts is not null && elemTp.Index < recvArgAsts.Count)
                        {
                            printedElemAst ??= recvArgAsts[elemTp.Index].Clone();
                            if (TypeFromPrinted(recvArgAsts[elemTp.Index], compilation, enclosingNs)
                                is { Kind: not (TypeKind.TypeParameter or TypeKind.Unknown) } printedRecvElem)
                                elementType = printedRecvElem;
                        }
                    }
                }
                if (method is null || method.Parameters[paramIndex].IsParams) continue;
                if (elementType is null || elementType.Kind == TypeKind.Array || (printedElemAst is null && HasForeignTypeParameter(elementType, inv))) continue;
                if (inner is PrimitiveExpression) continue;
                if (inner is MemberReferenceExpression cmr && cmr.Annotation<MemberResolveResult>()?.Member is IField { IsConst: true }) continue;
                var erased = printedErasedWrapper || objectCastWrapper || erasedDefault || argType?.IsKnownType(KnownTypeCode.Object) == true;
                var floatToIntegral = argType is not null
                    && (argType.IsKnownType(KnownTypeCode.Single) || argType.IsKnownType(KnownTypeCode.Double))
                    && IsIntegral(elementType);
                var layoutCast = argType is not null && !erased && !floatToIntegral && !(IsIntegral(argType) && IsIntegral(elementType))
                    && SameLayout(elementType, argType, model)
                    && !method.DeclaringType.GetMethods(m => m.Name == method.Name && m.IsStatic == method.IsStatic
                        && m.Parameters.Count >= inv.Arguments.Count
                        && m.Parameters.Skip(inv.Arguments.Count).All(p => p.IsOptional))
                        .Any(m => !Equals(m.MemberDefinition, method.MemberDefinition));
                var boolFromIntegral = elementType.IsKnownType(KnownTypeCode.Boolean)
                    && !EnvSwitches.IsOn(EnvSwitches.NoBoolArgumentRespell)
                    && dir is null && IsIntegral(argType)
                    && BoolSlotUnambiguous(method, paramIndex, inv.Arguments.Count)
                    && !OperandBoolShaped(inner)
                    && !IdentifierDeclaredBool(inv, inner);
                if (!erased && !floatToIntegral && !boolFromIntegral && !(IsIntegral(argType) && IsIntegral(elementType)) && !layoutCast) continue;
                var elementAst = printedElemAst ?? new TypeSystemAstBuilder().ConvertType(elementType);
                // Drop the erased (object) layer itself: a later pass strips outer casts
                // around (object) operands back to the erased form.
                var replacementOperand = objectCastWrapper && inner is CastExpression ocCast
                    ? ocCast.Expression
                    : printedErasedWrapper && inner is InvocationExpression { Arguments.Count: 1 } erasedInv2
                        && erasedInv2.Target is MemberReferenceExpression { MemberName: "Reinterpret" }
                        ? erasedInv2.Arguments.Single()
                        : inner;
                // A struct boxed through (object) into a primitive's generic slot
                // (`Convert<int>((object)holder.Value)`) carries its leading
                // field in the low native bytes. Extract that leading field instead of
                // casting the wrapper struct itself.
                if ((objectCastWrapper || printedErasedWrapper)
                    && (IsIntegral(elementType) || elementAst is PrimitiveType { Keyword: var boxedKw }
                        && boxedKw is "sbyte" or "byte" or "short" or "ushort" or "int" or "uint" or "long" or "ulong" or "char"))
                {
                    var boxedExprType = ExpressionType(inv, replacementOperand, compilation, enclosingNs, usings);
                    if (boxedExprType is not null && boxedExprType.Kind == TypeKind.Struct
                        && boxedExprType.GetDefinition() is { } boxedDef
                        && boxedDef.KnownTypeCode == KnownTypeCode.None)
                    {
                        var instanceFields = boxedDef.Fields.Where(f => !f.IsStatic && !f.IsConst).ToList();
                        if (instanceFields.Count > 0)
                        {
                            bool FieldMatches(IField field) => IsIntegral(elementType)
                                ? field.ReturnType.Equals(elementType)
                                : elementAst is PrimitiveType { Keyword: var wantKw }
                                    && CandidateMatchesKeyword(field.ReturnType, wantKw);
                            if (FieldMatches(instanceFields[0]))
                            {
                                Expression fieldAccess = new MemberReferenceExpression(replacementOperand.Clone(), instanceFields[0].Name);
                                if (named is not null) named.Expression = fieldAccess;
                                else if (dir is not null && dir.FieldDirection is FieldDirection.Ref or FieldDirection.Out)
                                    dir.Expression = fieldAccess;
                                else if (dir is not null) dir.ReplaceWith(fieldAccess);
                                else arg.ReplaceWith(fieldAccess);
                                continue;
                            }
                        }
                    }
                }
                var elemIsIntegralPrinted = elementAst is PrimitiveType { Keyword: var ekw }
                    && ekw is "sbyte" or "byte" or "short" or "ushort" or "int" or "uint" or "long" or "ulong" or "char";
                if (!layoutCast && (IsIntegral(elementType) || elemIsIntegralPrinted)
                    && !OperandCastableToIntegral(inv, replacementOperand, compilation, enclosingNs)) continue;
                Expression replacement = layoutCast
                    ? NativeIntrinsicsAst.Reinterpret(elementAst, inner.Clone())
                    : (inner is DefaultValueExpression || IsNullLiteralCast(inner)) && erased
                        ? new DefaultValueExpression(elementAst)
                        : CastToElementType(inv, elementAst, elementType, replacementOperand.Clone(), replacementOperand, compilation, enclosingNs);
                if (named is not null) named.Expression = replacement;
                else if (dir is not null && dir.FieldDirection is FieldDirection.Ref or FieldDirection.Out)
                    dir.Expression = replacement;
                else if (dir is not null) dir.ReplaceWith(replacement);
                else arg.ReplaceWith(replacement);
            }
        }

        ErasedCollectionRepairs.RepairErasedGenericInference(invocations);

    }
    // A bool respell is only safe when no sibling overload could take
    // the integral spelling at this position: fallback resolution can
    // name the bool overload while the printed call binds an integral
    // one, and respelling then breaks a call that bound.
    private static bool BoolSlotUnambiguous(IMethod method, int paramIndex, int argumentCount)
    {
        if (method.DeclaringType is null) return false;
        foreach (var sibling in method.DeclaringType.GetMethods(m => m.Name == method.Name
                     && m.IsStatic == method.IsStatic
                     && m.Parameters.Count >= argumentCount
                     && m.Parameters.Skip(argumentCount).All(p => p.IsOptional)))
        {
            if (Equals(sibling.MemberDefinition, method.MemberDefinition)) continue;
            if (paramIndex >= sibling.Parameters.Count) return false;
            var siblingType = sibling.Parameters[paramIndex].Type;
            if (siblingType is ByReferenceType byRef) siblingType = byRef.ElementType;
            if (!siblingType.IsKnownType(KnownTypeCode.Boolean)) return false;
        }
        return true;
    }

    // The annotation can carry the erased integral spelling while the
    // local itself is declared bool; respelling then spells bool != 0.
    private static bool IdentifierDeclaredBool(InvocationExpression inv, Expression inner)
    {
        if (UnwrapParens(inner) is not IdentifierExpression id) return false;
        // Same-named locals in sibling scopes can disagree; any bool
        // declaration of the name makes the respell unsafe.
        return inv.GetParent<MethodDeclaration>()?.Descendants
            .OfType<VariableDeclarationStatement>()
            .Where(v => v.Variables.Any(x => x.Name == id.Identifier))
            .Any(v => v.Type is PrimitiveType { Keyword: "bool" }
                || v.Type.Annotation<TypeResolveResult>()?.Type
                    .IsKnownType(KnownTypeCode.Boolean) == true) == true;
    }

    private static bool OperandBoolShaped(Expression inner) => UnwrapParens(inner) switch
    {
        PrimitiveExpression { Value: bool } => true,
        BinaryOperatorExpression { Operator: BinaryOperatorType.Equality or BinaryOperatorType.InEquality
            or BinaryOperatorType.LessThan or BinaryOperatorType.LessThanOrEqual
            or BinaryOperatorType.GreaterThan or BinaryOperatorType.GreaterThanOrEqual
            or BinaryOperatorType.ConditionalAnd or BinaryOperatorType.ConditionalOr } => true,
        UnaryOperatorExpression { Operator: UnaryOperatorType.Not } => true,
        CastExpression { Type: PrimitiveType { Keyword: "bool" } } => true,
        _ => false,
    };

}
