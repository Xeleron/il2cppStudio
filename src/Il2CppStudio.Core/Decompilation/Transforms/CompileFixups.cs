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

/// <summary>
/// Expression-level rewrites that turn lifted-but-unidiomatic constructs into compilable C#:
/// property/indexer sugar, implicit base ctor removal, discard/native escape purging,
/// open generic placeholder cleanup, and delegate fallback annotations.
/// </summary>
public static partial class CompileFixups
{
    public static void Apply(SyntaxTree tree)
    {
        var flags = AstWalk.ScanFlags(tree);
        Apply(tree, in flags, null);
    }

    /// <param name="visibleInReference">
    /// Answers whether the compiled project can call a member directly, judged against the reference copies it
    /// compiles against. Without it, a member that the decompiler sees as private/internal in another assembly is
    /// replaced by a native call even though the publicized reference makes it callable.
    /// </param>
    internal static void Apply(SyntaxTree tree, in TreeFlags flags, Func<IMember, bool>? visibleInReference, ICompilation? compilation = null, Il2CppStudio.Core.Metadata.MetadataModel? model = null)
    {
        // ILSpy bridges an instantiation it could not resolve with (X<object>)(object)expr; that cast exists in no IL.
        BridgeCastRecovery.Apply(tree);
        // Note: the empty-parameter-list spelling fixup for anonymous methods (`delegate { … }` vs
        // `delegate() { … }`) is gone: the current decompiler AST has no such flag and always prints
        // the parameterless form for an empty list, so there is nothing to spell.
        // Late pass: reconstructed inlined calls to an explicit interface implementation print as a bare member name.
        ExplicitCallQualifier.Apply(tree);
        // A state machine's back-pointer is often accessed through the register that still held `this` after a call,
        // so it prints against the call result or an interface-typed local: `SetupEmptyBackGround().__4__this = x`,
        // `routine.__4__this`. The field belongs to the machine, which is `this` here.
        AstWalk.ForEachNode(tree, n =>
        {
            MemberReferenceExpression? backPtr = n switch
            {
                AssignmentExpression { Left: MemberReferenceExpression { MemberName: "<>4__this" or "__4__this" } left } => left,
                MemberReferenceExpression { MemberName: "<>4__this" or "__4__this" } mr
                    when mr.Parent is not AssignmentExpression { Left: var left2 } || left2 != mr => mr,
                _ => null,
            };
            if (backPtr is null) return;
            if (backPtr.Target is ThisReferenceExpression or BaseReferenceExpression) return;
            if (n.GetParent<TypeDeclaration>() is not { } owner) return;
            if (!owner.Members.OfType<FieldDeclaration>()
                .Any(f => f.Variables.Any(v => v.Name == backPtr.MemberName))) return;
            var callResult = backPtr.Target is InvocationExpression or ObjectCreateExpression or IndexerExpression;
            if (!callResult && !IsInterfaceTypedLocal(backPtr.Target, compilation)) return;
            backPtr.Target = new ThisReferenceExpression();
        });
        var mrs = new List<MemberReferenceExpression>();
        var prs = flags.HasPointerSyntax ? new List<PointerReferenceExpression>() : null;
        AstWalk.ForEachNode(tree, n =>
        {
            if (n is MemberReferenceExpression m && m.MemberName is "m_value" or "value__" or "Value" or "Slot")
                mrs.Add(m);
            else if (prs is not null && n is PointerReferenceExpression pr && pr.MemberName is "m_value" or "value__")
                prs.Add(pr);
        });

        foreach (var m in mrs)
        {
            if (m.Parent is null) continue;
            if (m.MemberName == "m_value" && IsPrimitive(m.Target)) { m.ReplaceWith(m.Target.Detach()); continue; }
            if (m.MemberName == "value__")
            {
                if (m.Parent is AssignmentExpression a && a.Left == m) m.ReplaceWith(m.Target.Detach());
                else m.ReplaceWith(new CastExpression(new PrimitiveType("int"), m.Target.Detach()));
                continue;
            }
            if (m.MemberName == "Value" && IsNonNullableValueTarget(m.Target)
                && m.Annotation<MemberResolveResult>()?.Member is not IField
                && m.Target.Annotation<ResolveResult>()?.Type is not TupleType)
            {
                m.ReplaceWith(m.Target.Detach());
                continue;
            }
            if (m.MemberName == "Slot" && UnwrapParens(m.Target) is CastExpression { Type: SimpleType { Identifier: "LocalDataStoreSlot" } } lds)
            {
                var listExpr = lds.Expression is CastExpression { Type: PrimitiveType { Keyword: "object" } } oc ? oc.Expression : lds.Expression;
                m.ReplaceWith(new MemberReferenceExpression(listExpr.Detach(), "Count"));
            }
        }

        if (prs is not null)
        {
            foreach (var pr in prs)
            {
                if (pr.Parent is null) continue;
                if (pr.MemberName == "m_value"
                    && UnwrapParens(pr.Target) is CastExpression { Type: ComposedType { BaseType: PrimitiveType pt, PointerRank: 1 } } pc)
                    pr.ReplaceWith(new CastExpression(pt.Clone(), pc.Expression.Detach()));
                else if (pr.MemberName == "value__")
                {
                    var inner = UnwrapParens(pr.Target) is CastExpression { Type: ComposedType { PointerRank: 1 } } pc2 ? pc2.Expression : pr.Target;
                    if (pr.Parent is AssignmentExpression pa && pa.Left == pr) pr.ReplaceWith(inner.Detach());
                    else pr.ReplaceWith(new CastExpression(new PrimitiveType("int"), inner.Detach()));
                }
            }
        }

        RewriteMemberCalls(tree, compilation, visibleInReference);

        var eulerStmts = new List<ExpressionStatement>();
        var coroutineDecls = new List<VariableDeclarationStatement>();
        AstWalk.ForEachNode(tree, n =>
        {
            switch (n)
            {
                case ExpressionStatement { Expression: InvocationExpression { Target: MemberReferenceExpression { MemberName: "Euler", Target: TypeReferenceExpression or IdentifierExpression { Identifier: "Quaternion" } } } } es:
                    eulerStmts.Add(es);
                    break;
                case VariableDeclarationStatement { Variables.Count: 1 } vds
                    when vds.Variables.FirstOrDefault() is { Initializer: ObjectCreateExpression { Type: MemberType } }:
                    coroutineDecls.Add(vds);
                    break;
            }
        });
        MergeEulerRotationDefault(eulerStmts);
        CollapseCrossTypeCoroutineFactories(coroutineDecls);
        // Discarded position reads are not evidence for an invented distance call or
        // branch; they stay discarded reads for the dead-statement purge to judge.

        NativeEscapeSanitizer.Apply(tree, in flags);
        DropZeroByteCopyBlockUnaligned(tree);
        IteratorFixups.DropUnrecoveredArrayInitializers(tree);
        PurgeDiscardsAndDeadStatements(tree);
        FixLeakedAndConstantPatterns(tree);
        FoldDoubleUnaryMinus(tree);

        var emptyTypeArgs = new List<SimpleType>();
        var boxedCtorCasts = new List<CastExpression>();
        var delegOces = new List<ObjectCreateExpression>();
        var refDirs = new List<DirectionExpression>();
        AstWalk.ForEachNode(tree, n =>
        {
            switch (n)
            {
                case SimpleType st when string.IsNullOrEmpty(st.Identifier) && st.Slot == Slots.TypeArgument:
                    emptyTypeArgs.Add(st);
                    break;
                case CastExpression { Expression: CastExpression { Type: PrimitiveType { Keyword: "object" }, Expression: ObjectCreateExpression } } cast:
                    boxedCtorCasts.Add(cast);
                    break;
                case ObjectCreateExpression { Arguments.Count: 2 } oce:
                    delegOces.Add(oce);
                    break;
                case DirectionExpression dir when dir.Parent is ParenthesizedExpression or CastExpression or BinaryOperatorExpression or UnaryOperatorExpression:
                    refDirs.Add(dir);
                    break;
            }
        });

        foreach (var st in emptyTypeArgs)
            if (st.Parent is not null)
                st.ReplaceWith(ReplacementForTypeArgument(st));

        foreach (var cast in boxedCtorCasts)
            if (cast.Parent is not null && cast.Expression is CastExpression { Type: PrimitiveType { Keyword: "object" }, Expression: ObjectCreateExpression oce }
                && SameGenericDefinition(cast.Type, oce.Type) && oce.Arguments.Count == 1)
                cast.ReplaceWith(new ObjectCreateExpression(cast.Type.Clone(), oce.Arguments.Single().Detach()));

        // new D(target, (IntPtr)0) / new D(target, default(nint)) / new D(target, (nint)Asm("…")): the delegate's
        // target method could not be recovered. Keep it compilable and explicit; an Asm provenance keeps its text.
        RewriteUnresolvedDelegateCreations(delegOces);

        // new D(((T)(object)x).Member): a delegate target lifted through a type-parameter cast
        // cannot name a member the type parameter does not declare. Keep the target visible.
        var invalidDelegateGroups = new List<ObjectCreateExpression>();
        AstWalk.ForEachNode(tree, n =>
        {
            if (n is not ObjectCreateExpression { Arguments.Count: 1 } oce
                || oce.Arguments.Single() is not MemberReferenceExpression mr
                || mr.Target is not CastExpression cast
                || !IsTypeParameterAst(cast.Type, oce)) return;
            if (TypeParameterHasMember(oce, cast.Type, mr.MemberName, compilation)) return;
            invalidDelegateGroups.Add(oce);
        });
        foreach (var oce in invalidDelegateGroups)
        {
            if (oce.Parent is null) continue;
            var targetText = oce.Arguments.Single().ToString();
            oce.ReplaceWith(NativeIntrinsicsAst.Reinterpret(oce.Type.Clone(),
                new InvocationExpression(NativeIntrinsicsAst.Member("Asm"), new PrimitiveExpression(targetText))));
        }

        foreach (var dir in refDirs)
            if (dir.Parent is ParenthesizedExpression or CastExpression or BinaryOperatorExpression or UnaryOperatorExpression)
                dir.ReplaceWith(dir.Expression.Detach());

        CompilePatterns.Apply(tree, in flags, visibleInReference);
        ErasedCollectionRepairs.ApplyEarly(tree);
        CastFixups.StripObjectDelegateCasts(tree);
        CastFixups.StripObjectAssignmentCasts(tree);
        CastFixups.RetargetOpaqueCasts(tree);
        ReinterpretFixups.Apply(tree);
        RetargetValuePointerCasts(tree);
        CastFixups.RetargetInvalidValueCasts(tree, compilation);
        CastFixups.RetargetStructPointerCasts(tree);
        CastFixups.RetargetArrayStoreCasts(tree);
        CastFixups.InsertObjectCastsFromTypeParameters(tree);
        DisambiguateMathRound(tree);
        if (model is null || BclReferenceProvider.IsCoreClrModel(model))
            RewriteRuntimeTypeHandleValueField(tree);
        WrapConstantOverflowInUnchecked(tree);
        DropHiddenStateMachineCalls(tree);
        CastFixups.WrapNullPatternOperands(tree);
        IteratorFixups.UnaddressIteratorAddressOf(tree);
        IteratorFixups.StripThisStoreStatements(tree);
        UnwrapRefArgumentsToValueParameters(tree, compilation);
        DropProvenObjectReinterpretWrappers(tree);
        RepairErasedArguments(tree, compilation, model);
        // Pointer receiver and cast lowering (e.g. RetargetInvalidValueCasts below) can
        // concretize a Reinterpret<T>'s type argument after the first repair; the
        // erased-argument witness then exists in the tree, so repair once more to
        // use it (the pass is idempotent on already-repaired calls).
        CastFixups.RetargetInvalidValueCasts(tree, compilation);
        RepairErasedArguments(tree, compilation, model);
        AlignErasedDelegateReceiverCasts(tree);
        FoldIteratorFactoryStores(tree);
        FoldBaseConstructorStores(tree);
        TrimExcessBaseConstructorArguments(tree);
        DropBaseCastThisReceivers(tree);
        QualifyHiddenMemberReceivers(tree);
        CastFixups.RepairUnboundGenericCasts(tree, compilation);
        CastFixups.RetargetInvalidValueCasts(tree, compilation);
        CastFixups.RepairUnconstrainedTypeParameterNullComparisons(tree);
        RetargetDisjointFieldReceivers(tree);
        RepairDefaultRefValueTargets(tree);
        MaterializeRefArguments(tree, compilation: compilation);
        FixNullCastToStructTypeParameter(tree);
        RestoreNullableFieldReads(tree, model);
        RetargetUnboundParameterCasts(tree, compilation);
        RepairPointerSubtraction(tree);
        RepairErasedAssignments(tree, model);
        CastFixups.RetargetArrayStoreCasts(tree);
        ErasedCollectionRepairs.CastNarrowIntegralAssignments(tree);
        WrapThrowOperands(tree);
        FixNumericReferenceCasts(tree, compilation);
        FixBitwiseNotOnFloatOperands(tree);
        UnwrapReinterpretBool(tree);
        ReinterpretFixups.FoldEnums(tree);
        ReinterpretFixups.FoldZeroes(tree);
        StripRedundantZeroFieldStores(tree);
        HoistRefAssignTargetLocals(tree);
        DeclareUndeclaredAssignedLocals(tree);
        SpellStructNegationAsUnaryMinus(tree);
        RetargetKeyValuePairCasts(tree);
        SpellSwitchLabelsInGoverningType(tree);
        SinkRefAssignTargetLocals(tree);
        StripImmutableKeyValuePairFieldStores(tree);
        FoldReinterpretFloatLocals(tree);
        RepairZeroIndexersAndMembers(tree);
        PromoteMixedVectorBinaryOperands(tree);
        RepairConstrainedGenericObjectArgs(tree, compilation);
        CastFloatLiteralsAssignedToIntegrals(tree);
        RewriteUnresolvedDelegateCreations(AstWalk.Collect<ObjectCreateExpression>(tree, static oce => oce.Arguments.Count == 2));
        FixDoubleToFloatAndThisAddress(tree, in flags);
        // Pointer receiver and cast lowering mints Reinterpret<T> for ref-like receivers after the first repair.
        ReinterpretFixups.FixByRefLikeTypeArguments(tree);
        FixLeakedTypeParameters(tree);
        PurgeDiscardsAndDeadStatements(tree);
        EmptyIfRemover.Apply(tree);
        CompileHygiene.RefreshUnsafe(tree);
    }

}
