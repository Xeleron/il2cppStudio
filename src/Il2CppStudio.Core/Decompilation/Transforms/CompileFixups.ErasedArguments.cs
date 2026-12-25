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
            IType? OperandStaticType(Expression operand)
            {
                var t = StaticTypeOfExpr(UnwrapParens(operand));
                if (t is not null && t.Kind is not (TypeKind.TypeParameter or TypeKind.Unknown)
                    && !t.IsKnownType(KnownTypeCode.Object)) return t;
                if (UnwrapParens(operand) is IdentifierExpression oid)
                {
                    // Erased shared code annotates the local with a dummy type
                    // parameter; its declaration in this method carries the type.
                    var decl = inv.GetParent<MethodDeclaration>()?.Descendants.OfType<VariableDeclarationStatement>()
                        .FirstOrDefault(v => v.Variables.Any(x => x.Name == oid.Identifier));
                    var dt = decl?.Type.Annotation<TypeResolveResult>()?.Type;
                    if (dt is not null && dt.Kind is not (TypeKind.TypeParameter or TypeKind.Unknown)) return dt;
                    dt = decl is not null ? TypeFromPrinted(decl.Type, compilation, enclosingNs) : null;
                    if (dt is not null && dt.Kind is not (TypeKind.TypeParameter or TypeKind.Unknown)) return dt;
                }
                return t;
            }

            bool OperandIsIntegral(Expression operand)
            {
                if (UnwrapParens(operand) is PrimitiveExpression lit
                    && lit.Value is sbyte or byte or short or ushort or int or uint or long or ulong or char) return true;
                var t = OperandStaticType(operand);
                return t is not null && IsIntegral(t);
            }

            // Only a numeric (or enum) operand converts to an integral element
            // type: a whole struct boxed through object has no such conversion,
            // and casting it spells CS0030 where the erased form was CS1503.
            bool OperandCastableToIntegral(Expression operand)
            {
                if (OperandIsIntegral(operand)) return true;
                var t = OperandStaticType(operand);
                if (t is null || t.Kind is TypeKind.TypeParameter or TypeKind.Unknown) return true;
                if (t.IsKnownType(KnownTypeCode.Object)) return true;
                if (t.Kind == TypeKind.Enum) return true;
                return t.IsKnownType(KnownTypeCode.Single) || t.IsKnownType(KnownTypeCode.Double)
                    || t.IsKnownType(KnownTypeCode.Decimal);
            }

            Expression CastToElementType(AstType elemAst, IType? elemType, Expression operandClone, Expression operandSource)
            {
                // An integral operand has no explicit conversion to bool (`(bool)1`
                // is CS0030); its boolean spelling is the `!= 0` test.
                if ((elemType?.IsKnownType(KnownTypeCode.Boolean) == true
                        || elemAst is PrimitiveType { Keyword: "bool" })
                    && OperandIsIntegral(operandSource))
                    return new BinaryOperatorExpression(operandClone, BinaryOperatorType.InEquality, new PrimitiveExpression(0));
                return new CastExpression(elemAst, operandClone);
            }

            void TryRetargetOutLocal(InvocationExpression callInv, IMethod resolvedMethod, NamedArgumentExpression? namedArg,
                IdentifierExpression outId, int argIndex, ICompilation? comp, string ns, IReadOnlyList<UsingDeclaration> callUsings)
            {
                var paramIndex = argIndex;
                if (namedArg is not null && !string.IsNullOrEmpty(namedArg.Name))
                {
                    var byName = resolvedMethod.Parameters.Select((p, idx) => (p, idx))
                        .FirstOrDefault(x => x.p.Name == namedArg.Name);
                    if (byName.p is null) return;
                    paramIndex = byName.idx;
                }
                if (paramIndex >= resolvedMethod.Parameters.Count) return;
                var paramType = resolvedMethod.Parameters[paramIndex].Type;
                var elemType = paramType is ByReferenceType byRef ? byRef.ElementType : paramType;
                if (elemType is ITypeParameter tp && resolvedMethod.DeclaringType?.GetDefinition() is { } declaringDef)
                {
                    var receiverType = ReceiverTypeOf(callInv, comp, ns, callUsings);
                    if (receiverType is ParameterizedType pt && pt.GetDefinition() is { } ptDef
                        && ptDef.Equals(declaringDef) && tp.Index < pt.TypeArguments.Count)
                        elemType = pt.TypeArguments[tp.Index];
                }
                if (elemType.Kind is TypeKind.TypeParameter or TypeKind.Unknown) return;
                var methodDecl = callInv.GetParent<MethodDeclaration>();
                if (methodDecl is null || methodDecl.Body is null) return;
                var declarations = methodDecl.Body.Descendants.OfType<VariableDeclarationStatement>()
                    .Where(v => v.Variables.Count == 1 && v.Variables.Single().Name == outId.Identifier).ToList();
                if (declarations.Count != 1) return;
                var declaration = declarations[0];
                var variable = declaration.Variables.Single();
                if (!IsNullOrDefaultObject(variable.Initializer)) return;
                var declaredType = TypeFromPrinted(declaration.Type, comp, ns);
                if (!(declaration.Type is PrimitiveType { Keyword: "object" }
                    || declaration.Type.ToString() is "object" or "System.Object"
                    || declaredType?.IsKnownType(KnownTypeCode.Object) == true))
                    return;
                var dirUses = methodDecl.Body.Descendants.OfType<DirectionExpression>()
                    .Count(d => d.Expression is IdentifierExpression id && id.Identifier == outId.Identifier);
                if (dirUses != 1) return;
                if (methodDecl.Body.Descendants.OfType<AssignmentExpression>()
                    .Any(a => a.Left is IdentifierExpression id && id.Identifier == outId.Identifier)) return;
                var newTypeAst = new TypeSystemAstBuilder { AlwaysUseGlobal = true }.ConvertType(elemType);
                declaration.Type = newTypeAst;
                variable.Initializer = new DefaultValueExpression(newTypeAst.Clone());
            }

            IType? FieldTypeInContainingType(string fieldName)
            {
                var enclosingType = inv.GetParent<TypeDeclaration>();
                if (enclosingType is null) return null;
                foreach (var fieldDecl in enclosingType.Members.OfType<FieldDeclaration>())
                {
                    foreach (var variable in fieldDecl.Variables)
                    {
                        if (variable.Name != fieldName) continue;
                        var resolved = fieldDecl.ReturnType.Annotation<TypeResolveResult>()?.Type
                            ?? TypeFromPrinted(fieldDecl.ReturnType, compilation, enclosingNs);
                        if (resolved is { Kind: not (TypeKind.Unknown or TypeKind.TypeParameter) }) return resolved;
                    }
                }
                return null;
            }

            IType? ExpressionType(Expression expression)
            {
                var direct = StaticTypeOfExpr(expression);
                if (direct is not null) return direct;
                switch (UnwrapParens(expression))
                {
                    case CastExpression cast:
                        var castCore = (cast.Type as ComposedType)?.BaseType ?? cast.Type;
                        var castType = castCore.Annotation<TypeResolveResult>()?.Type
                            ?? TypeFromPrinted(castCore, compilation, enclosingNs);
                        if (castType is { Kind: not (TypeKind.Unknown or TypeKind.TypeParameter) }) return castType;
                        return ExpressionType(cast.Expression);
                    case IdentifierExpression id:
                        var local = InScopeLocals(id).FirstOrDefault(l => l.Name == id.Identifier);
                        if (local.Type is not null)
                        {
                            var localType = local.Type.Annotation<TypeResolveResult>()?.Type
                                ?? TypeFromPrinted(local.Type, compilation, enclosingNs);
                            if (localType is { Kind: not (TypeKind.Unknown or TypeKind.TypeParameter) }) return localType;
                        }
                        return FieldTypeInContainingType(id.Identifier);
                    case MemberReferenceExpression mr:
                        IType? baseType = ReceiverExprType(UnwrapParens(mr.Target), mr, compilation, enclosingNs, usings);
                        if (baseType is null && mr.Target is IdentifierExpression targetId)
                        {
                            baseType = FieldTypeInContainingType(targetId.Identifier)
                                ?? TypeFromPrinted(new SimpleType(targetId.Identifier), compilation, enclosingNs);
                        }
                        if (baseType is not null)
                        {
                            var lookupType = StripPointerAndRef(baseType);
                            var member = lookupType.GetMembers(m => m.Name == mr.MemberName)
                                .FirstOrDefault(m => m is IField or IProperty);
                            if (member is IField field) return SubstituteDeclaringTypeArguments(field.ReturnType, baseType);
                            if (member is IProperty property) return SubstituteDeclaringTypeArguments(property.ReturnType, baseType);
                        }
                        return null;
                    case InvocationExpression iv:
                        var candidates = ReceiverTypeCandidates(iv, compilation, enclosingNs, usings);
                        if (candidates.Count == 1) return candidates[0].ReturnType;
                        var symbol = (iv.Target.GetSymbol() as IMethod)
                            ?? (iv.Annotation<InvocationResolveResult>()?.Member as IMethod);
                        return symbol?.ReturnType;
                }
                return null;
            }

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
                    ErasedArgumentWitnesses.Collect(rawArg, unwrappedShape, defMethod, paramElem, ExpressionType,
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
                    var t = ExpressionType(unwrapped ?? UnwrapParens(rawArg));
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
                if (consistent && subs.Count == 0
                    && inv.Target is MemberReferenceExpression { TypeArguments.Count: > 0 } printedMr)
                {
                    // A by-ref (`in T`) parameter instantiated with the caller's own type
                    // parameter: subs inference skips type-parameter candidates, but the
                    // printed explicit argument already pins the shape. An erased (object)
                    // wrapper around a value of exactly that printed type is unwrapped
                    // (CS1503 against `in T` otherwise).
                    for (var i = 0; i < inv.Arguments.Count; i++)
                    {
                        if (defMethod.Parameters[i].Type is not ByReferenceType byRefParam
                            || byRefParam.ElementType is not ITypeParameter elemParam
                            || elemParam.Index >= printedMr.TypeArguments.Count) continue;
                        var printedAst = printedMr.TypeArguments.ElementAt(elemParam.Index);
                        var printedArgType = printedAst.Annotation<TypeResolveResult>()?.Type
                            ?? TypeFromPrinted(printedAst, compilation, enclosingNs);
                        var rawArg = inv.Arguments.ElementAt(i);
                        var inner = rawArg is DirectionExpression dir ? dir.Expression : rawArg;
                        if (UnwrapErasedWrapper(inner) is { } unwrappedInner
                            && StaticTypeOfExpr(unwrappedInner) is { } innerType
                            && (innerType.Equals(printedArgType)
                                || (innerType is ITypeParameter innerParam && innerParam.Name == elemParam.Name
                                    && printedAst is SimpleType { Identifier: var printedId } && printedId == elemParam.Name)))
                        {
                            if (rawArg is DirectionExpression dir2) dir2.Expression.ReplaceWith(unwrappedInner.Detach());
                            else rawArg.ReplaceWith(unwrappedInner.Detach());
                        }
                    }
                }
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
                        if (unwrapped is not null && ExpressionType(unwrapped) is { } exprType && exprType.Equals(substituted))
                        {
                            if (namedArgNode is not null) namedArgNode.Expression = unwrapped.Detach();
                            else argI.ReplaceWith(unwrapped.Detach());
                            continue;
                        }
                        if (conflictResolved && unwrapped is null && argI is not CastExpression
                            && ExpressionType(UnwrapParens(argI)) is { } conflictType && !conflictType.Equals(substituted))
                        {
                            var wrapped = new CastExpression(new TypeSystemAstBuilder().ConvertType(substituted),
                                new CastExpression(new PrimitiveType("object"), argI.Clone()));
                            if (namedArgNode is not null) namedArgNode.Expression = wrapped;
                            else argI.ReplaceWith(wrapped);
                            continue;
                        }
                        if (argI is CastExpression castI
                            && (conflictResolved || explicitSingle || !hasErasedPrintedTypeArg)
                            && !(ExpressionType(castI.Expression) is { } castOperandType && castOperandType.Equals(substituted)
                                && (castI.Type is SimpleType castSimple && castSimple.TypeArguments.Any(IsPrintedObjectType)
                                    || castI.Type is MemberType castMember && castMember.TypeArguments.Any(IsPrintedObjectType))))
                        {
                            var substitutedIsReference = substituted.IsReferenceType == true
                                || substituted.Kind is TypeKind.Interface or TypeKind.Class or TypeKind.Delegate;
                            if (IsPrintedObjectType(castI.Type) && substitutedIsReference
                                && (IsIntegral(ExpressionType(castI.Expression) ?? StaticTypeOfExpr(castI.Expression) ?? substituted)
                                    || IsOpaqueNativeSource(castI.Expression))
                                && !(ExpressionType(castI.Expression) is { } erasedOperandType
                                    && (erasedOperandType.Equals(substituted) || erasedOperandType.Kind is TypeKind.Class or TypeKind.Interface or TypeKind.Delegate)))
                            {
                                var reinterpreted = NativeIntrinsicsAst.Reinterpret(
                                    new TypeSystemAstBuilder().ConvertType(substituted), castI.Expression.Detach());
                                if (namedArgNode is not null) namedArgNode.Expression = reinterpreted;
                                else argI.ReplaceWith(reinterpreted);
                                continue;
                            }
                            if (!(IsIntegral(substituted) && !OperandCastableToIntegral(castI.Expression)))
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
                    && ReceiverElementAst(inv) is { } dvElemAst && dvElemAst.ToString() != "object")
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
                    && ReceiverElementAst(inv) is { } recvPrintedElem && recvPrintedElem.ToString() != "object")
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
                        && ReceiverElementAst(inv) is { } elemAst && elemAst.ToString() != "object")
                    {
                        var cast = new CastExpression(elemAst, inner.Clone());
                        if (named is not null) named.Expression = cast;
                        else dir.ReplaceWith(cast);
                    }
                    continue;
                }
                if (method is null && (objectCastWrapper || printedErasedWrapper)
                    && ReceiverElementAst(inv) is { } recvElemAst && recvElemAst.ToString() != "object")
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
                    if (recvIntegral && !OperandCastableToIntegral(recvOperand)) continue;
                    var recvCast = CastToElementType(recvElemAst, recvElemType, recvOperand.Clone(), recvOperand);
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
                    && SameLayout(elementType, argType)
                    && !method.DeclaringType.GetMethods(m => m.Name == method.Name && m.IsStatic == method.IsStatic
                        && m.Parameters.Count >= inv.Arguments.Count
                        && m.Parameters.Skip(inv.Arguments.Count).All(p => p.IsOptional))
                        .Any(m => !Equals(m.MemberDefinition, method.MemberDefinition));
                if (!erased && !floatToIntegral && !(IsIntegral(argType) && IsIntegral(elementType)) && !layoutCast) continue;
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
                    var boxedExprType = ExpressionType(replacementOperand);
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
                    && !OperandCastableToIntegral(replacementOperand)) continue;
                Expression replacement = layoutCast
                    ? NativeIntrinsicsAst.Reinterpret(elementAst, inner.Clone())
                    : (inner is DefaultValueExpression || IsNullLiteralCast(inner)) && erased
                        ? new DefaultValueExpression(elementAst)
                        : CastToElementType(elementAst, elementType, replacementOperand.Clone(), replacementOperand);
                if (named is not null) named.Expression = replacement;
                else if (dir is not null && dir.FieldDirection is FieldDirection.Ref or FieldDirection.Out)
                    dir.Expression = replacement;
                else if (dir is not null) dir.ReplaceWith(replacement);
                else arg.ReplaceWith(replacement);
            }
        }

        ErasedCollectionRepairs.RepairErasedGenericInference(invocations);

        static bool IsPrintedObjectType(AstType? t) =>
            t is PrimitiveType { Keyword: "object" }
            || t?.ToString() is "object" or "System.Object";

        static bool IsLeakedPlaceholderType(AstType? t) =>
            t is not null and not ComposedType && IsLeakedTypeName(t.ToString());

        static bool CandidateMatchesKeyword(IType candidate, string keyword) => keyword switch
        {
            "int" => candidate.IsKnownType(KnownTypeCode.Int32),
            "long" => candidate.IsKnownType(KnownTypeCode.Int64),
            "uint" => candidate.IsKnownType(KnownTypeCode.UInt32),
            "ulong" => candidate.IsKnownType(KnownTypeCode.UInt64),
            "short" => candidate.IsKnownType(KnownTypeCode.Int16),
            "ushort" => candidate.IsKnownType(KnownTypeCode.UInt16),
            "byte" => candidate.IsKnownType(KnownTypeCode.Byte),
            "sbyte" => candidate.IsKnownType(KnownTypeCode.SByte),
            "bool" => candidate.IsKnownType(KnownTypeCode.Boolean),
            "char" => candidate.IsKnownType(KnownTypeCode.Char),
            "float" => candidate.IsKnownType(KnownTypeCode.Single),
            "double" => candidate.IsKnownType(KnownTypeCode.Double),
            "string" => candidate.IsKnownType(KnownTypeCode.String),
            "decimal" => candidate.IsKnownType(KnownTypeCode.Decimal),
            _ => true,
        };

        static bool IsNullLiteralCast(Expression e) => UnwrapParens(e) switch
        {
            NullReferenceExpression => true,
            DefaultValueExpression => true,
            CastExpression cast => IsNullLiteralCast(cast.Expression),
            _ => false,
        };

        static bool IsNullOrDefaultObject(Expression e)
        {
            if (e is null) return true;
            return UnwrapParens(e) switch
            {
                NullReferenceExpression => true,
                DefaultValueExpression dv => IsPrintedObjectType(dv.Type)
                    || dv.Type?.Annotation<TypeResolveResult>()?.Type?.IsKnownType(KnownTypeCode.Object) == true,
                CastExpression cast when IsPrintedObjectType(cast.Type) =>
                    UnwrapParens(cast.Expression) is NullReferenceExpression or DefaultValueExpression,
                _ => false,
            };
        }

        static bool IsOpaqueNativeSource(Expression e) => UnwrapParens(e) switch
        {
            InvocationExpression { Target: MemberReferenceExpression { MemberName: "Asm" or "CallNative" } } => true,
            InvocationExpression { Target: MemberReferenceExpression { MemberName: "Reinterpret" } } => true,
            CastExpression cast => IsOpaqueNativeSource(cast.Expression),
            _ => false,
        };

        static Expression? UnwrapErasedWrapper(Expression e)
        {
            var u = UnwrapParens(e);
            if (u is CastExpression oc && IsPrintedObjectType(oc.Type))
                return UnwrapParens(oc.Expression);
            if (u is InvocationExpression { Target: MemberReferenceExpression { MemberName: "Reinterpret", TypeArguments.Count: 1 } rw, Arguments.Count: 1 } ri
                && IsPrintedObjectType(rw.TypeArguments.First()))
                return UnwrapParens(ri.Arguments.Single());
            return null;
        }

        static bool IsEnclosingTypeParameterCandidate(IType candidate, ITypeDefinition? enclosingDef)
        {
            if (enclosingDef is null) return false;
            if (candidate is ITypeParameter tp && tp.Owner is ITypeDefinition od && od.FullName == enclosingDef.FullName)
                return true;
            return candidate.TypeArguments.Any(a => IsEnclosingTypeParameterCandidate(a, enclosingDef));
        }

        static IType SubstituteTypeParams(IType t, Dictionary<int, IType> subs)
        {
            switch (t)
            {
                case ITypeParameter tp2 when tp2.Owner is IMethod && subs.TryGetValue(tp2.Index, out var sub):
                    return sub;
                case ParameterizedType pt when pt.GetDefinition() is { } def:
                    var newArgs = pt.TypeArguments.Select(a => SubstituteTypeParams(a, subs)).ToList();
                    return newArgs.SequenceEqual(pt.TypeArguments) ? t : new ParameterizedType(def, newArgs);
                default:
                    return t;
            }
        }

        static bool IsErasedDefault(Expression e) =>
            e is DefaultValueExpression dv && IsPrintedObjectType(dv.Type)
            || e is CastExpression { Expression: var castNull } cast && IsPrintedObjectType(cast.Type)
                && UnwrapParens(castNull) is NullReferenceExpression or DefaultValueExpression
            || e is InvocationExpression rie
                && rie.Target is MemberReferenceExpression { MemberName: "Reinterpret", TypeArguments.Count: 1 } rmt
                && IsPrintedObjectType(rmt.TypeArguments.First())
                && rie.Arguments.Count == 1
                && UnwrapParens(rie.Arguments.Single()) is NullReferenceExpression or DefaultValueExpression;

        static string? DeclaredTypeText(InvocationExpression inv, string name) =>
            inv.GetParent<MethodDeclaration>()?.Descendants.OfType<VariableDeclarationStatement>()
                .FirstOrDefault(v => v.Variables.Any(x => x.Name == name))?.Type.ToString();

        AstType? ReceiverElementAst(InvocationExpression inv)
        {
            var printed = inv.Target switch
            {
                MemberReferenceExpression mrt when UnwrapParens(mrt.Target) is InvocationExpression { Target: MemberReferenceExpression { MemberName: "Reinterpret" } reMrt }
                    => GenericArgumentAst(reMrt.TypeArguments.FirstOrDefault()),
                MemberReferenceExpression mrtAs when UnwrapParens(mrtAs.Target) is InvocationExpression asInv
                    && asInv.Target is MemberReferenceExpression { MemberName: "As", TypeArguments.Count: 2 } asMrt
                    => GenericArgumentAst(SharedGenericRecovery.AlignUnsafeAsTypeArguments(asInv, compilation, enclosingNs) ?? asMrt.TypeArguments.ElementAt(1)),
                PointerReferenceExpression prt when UnwrapParens(prt.Target) is CastExpression cast
                    => GenericArgumentAst((cast.Type as ComposedType)?.BaseType ?? cast.Type),
                _ => null,
            };
            if (printed is not null) return printed;
            var recvType = ReceiverTypeOf(inv, compilation, enclosingNs, usings);
            if (recvType is null) return null;
            recvType = StripPointerAndRef(recvType);
            if (recvType is ParameterizedType pt && pt.TypeArguments.Count > 0
                && pt.TypeArguments.All(a => a.Equals(pt.TypeArguments[0])))
                return new TypeSystemAstBuilder { AlwaysUseGlobal = true }.ConvertType(pt.TypeArguments[0]);
            return null;
        }

        static AstType? GenericArgumentAst(AstType? t) => t switch
        {
            SimpleType { TypeArguments.Count: > 0 } st => st.TypeArguments.FirstOrDefault()?.Clone(),
            MemberType { TypeArguments.Count: > 0 } mt => mt.TypeArguments.FirstOrDefault()?.Clone(),
            _ => null,
        };

        bool SameLayout(IType a, IType b)
        {
            if (a.Kind != TypeKind.Struct || b.Kind != TypeKind.Struct
                || a.TypeArguments.Count != 0 || b.TypeArguments.Count != 0) return false;
            if (a.GetDefinition() is { } da && b.GetDefinition() is { } db)
            {
                if (da.KnownTypeCode != KnownTypeCode.None || db.KnownTypeCode != KnownTypeCode.None) return false;
                var fa = da.Fields.Where(f => !f.IsStatic).ToList();
                var fb = db.Fields.Where(f => !f.IsStatic).ToList();
                if (fa.Count > 0 && fb.Count > 0)
                {
                    // Byte-layout prefix: the destination's primitive leaves must match the
                    // source's first leaves (field names are irrelevant to a bit copy).
                    var la = LeafTypes(da);
                    var lb = LeafTypes(db);
                    return la.Count > 0 && la.Count <= lb.Count && la.SequenceEqual(lb.Take(la.Count));
                }
            }
            if (model is null) return false;
            var ta = model.Types.FirstOrDefault(t => t.FullName == a.FullName);
            var tb = model.Types.FirstOrDefault(t => t.FullName == b.FullName);
            if (ta is null || tb is null || ta.Fields.Count == 0 || ta.Fields.Count > tb.Fields.Count) return false;
            return ta.Fields.Zip(tb.Fields).All(p =>
                p.First.Name == p.Second.Name
                && ModelTypeName(model, p.First.TypeIndex) == ModelTypeName(model, p.Second.TypeIndex));

            static string? ModelTypeName(Il2CppStudio.Core.Metadata.MetadataModel m, int idx) =>
                (uint)idx < (uint)m.Types.Count ? m.Types[idx].FullName : null;
        }

        static bool IsIntegral(IType? t) => t is not null && (t.IsKnownType(KnownTypeCode.SByte) || t.IsKnownType(KnownTypeCode.Byte)
            || t.IsKnownType(KnownTypeCode.Int16) || t.IsKnownType(KnownTypeCode.UInt16)
            || t.IsKnownType(KnownTypeCode.Int32) || t.IsKnownType(KnownTypeCode.UInt32)
            || t.IsKnownType(KnownTypeCode.Int64) || t.IsKnownType(KnownTypeCode.UInt64)
            || t.IsKnownType(KnownTypeCode.Char));
    }

}
