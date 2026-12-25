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
public static class CompileFixups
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

    /// <summary>
    /// <c>default(ref T).field</c> is not C#: a default value cannot be a ref-typed receiver and the
    /// resulting member access is neither readable nor an assignable variable. The ref-typed default
    /// is the zero struct value with a reference slot; materialize that struct in a local before the
    /// enclosing statement and take the member on the local, which stays assignable for ref/out uses.
    /// </summary>
    internal static void RepairDefaultRefValueTargets(SyntaxTree tree)
    {
        var defaults = new List<DefaultValueExpression>();
        AstWalk.Collect(tree, static (DefaultValueExpression d) =>
            d.Type is ComposedType { HasRefSpecifier: true, BaseType: not null }
            && d.Parent is MemberReferenceExpression mr && ReferenceEquals(mr.Target, d), defaults);
        if (defaults.Count == 0) return;
        var used = new HashSet<string>(StringComparer.Ordinal);
        AstWalk.ForEachNode(tree, n =>
        {
            if (n is IdentifierExpression id) used.Add(id.Identifier);
            else if (n is VariableInitializer vi) used.Add(vi.Name);
        });
        var seq = 0;
        foreach (var d in defaults)
        {
            if (d.Parent is not MemberReferenceExpression member || d.Type is not ComposedType { BaseType: var baseType })
                continue;
            var statement = FindOwnScopeStatement(d, out _);
            while (statement is not null && statement.Parent is not (BlockStatement or SwitchSection))
                statement = statement.Parent as Statement;
            if (statement is null) continue;
            string name;
            do { name = "__defaultRef" + ++seq; } while (!used.Add(name));
            var decl = new VariableDeclarationStatement(baseType.Clone(), name,
                new DefaultValueExpression(baseType.Clone()));
            if (statement.Parent is BlockStatement block)
                block.Statements.InsertBefore(statement, decl);
            else if (statement.Parent is SwitchSection section)
                section.Statements.InsertBefore(statement, decl);
            else
                continue;
            member.Target = new IdentifierExpression(name);
        }
    }

    /// <summary>A <c>Reinterpret&lt;object&gt;(x)</c> wrapper over a provably typed value is
    /// exactly the box/upcast the original call performed; spelling it as a cast removes
    /// an intrinsic token without changing semantics. Unknown-provenance inners (native
    /// escapes, calls) keep the wrapper — their bits may be a reference, not a box.</summary>
    private static void DropProvenObjectReinterpretWrappers(SyntaxTree tree)
    {
        foreach (var call in AstWalk.Collect<InvocationExpression>(tree))
        {
            if (call.Parent is null) continue;
            if (call.Parent is DirectionExpression { FieldDirection: FieldDirection.Ref or FieldDirection.Out }) continue;
            if (call.Target is not MemberReferenceExpression { MemberName: "Reinterpret", TypeArguments.Count: 1 } mr
                || call.Arguments.Count != 1) continue;
            var typeArg = mr.TypeArguments.First();
            if (typeArg is not PrimitiveType { Keyword: "object" } && typeArg.ToString() != "System.Object") continue;
            var inner = call.Arguments.Single();
            if (UnwrapParens(inner) is not (IdentifierExpression or MemberReferenceExpression or CastExpression or ParenthesizedExpression)) continue;
            var innerType = inner.Annotation<ResolveResult>()?.Type
                ?? inner.Annotation<LocalResolveResult>()?.Type
                ?? (inner.Annotation<MemberResolveResult>()?.Member as IField)?.ReturnType
                ?? (inner.Annotation<MemberResolveResult>()?.Member as IProperty)?.ReturnType
                ?? (UnwrapParens(inner) as MemberReferenceExpression)?.GetSymbol() switch
                {
                    IField f => f.ReturnType,
                    IProperty p => p.ReturnType,
                    _ => null,
                };
            if (innerType is null || innerType.Kind is TypeKind.Pointer or TypeKind.Unknown) continue;
            if (innerType.IsKnownType(KnownTypeCode.Object)) continue;
            if (UnwrapParens(inner) is CastExpression { Type: PrimitiveType { Keyword: "object" } } already)
            {
                call.ReplaceWith(already.Detach());
                continue;
            }
            call.ReplaceWith(new CastExpression(new PrimitiveType("object"), inner.Detach()));
        }
    }

    private static void RewriteMemberCalls(SyntaxTree tree, ICompilation? compilation, Func<IMember, bool>? visibleInReference)
    {
        foreach (var call in AstWalk.Collect<InvocationExpression>(tree))
        {
            if (call.Parent is null) continue;
            var rawMemberName = (call.Target as MemberReferenceExpression)?.MemberName
                ?? (call.Target as PointerReferenceExpression)?.MemberName;
            if (rawMemberName is not null && rawMemberName.Contains("IStructuralEquatable", StringComparison.Ordinal))
            {
                if (call.Parent is ExpressionStatement es) es.Remove();
                else if (rawMemberName.EndsWith("Equals", StringComparison.Ordinal)) call.ReplaceWith(new PrimitiveExpression(false));
                else call.ReplaceWith(new PrimitiveExpression(0));
                continue;
            }
            if (TryRewriteIntrinsicCall(call)) continue;
            if (call.Target is not MemberReferenceExpression target) continue;
            var args = call.Arguments.ToList();
            if (target.MemberName == "get_Item" && args.Count >= 1 && call.Annotation<InvocationResolveResult>()?.Member is IMethod { IsAccessor: true })
            {
                Expression rep = new IndexerExpression(target.Target.Detach(), args.Select(a => a.Detach()));
                if (call.Annotation<ResolveResult>() is { } rr) rep.AddAnnotation(rr);
                call.ReplaceWith(rep);
            }
            else if (target.MemberName == "set_Item" && args.Count >= 2 && call.Annotation<InvocationResolveResult>()?.Member is IMethod { IsAccessor: true })
                call.ReplaceWith(new AssignmentExpression(new IndexerExpression(target.Target.Detach(), args.Take(args.Count - 1).Select(a => a.Detach())), args[^1].Detach()));
            else if (target.MemberName.StartsWith("get_", StringComparison.Ordinal) && args.Count == 0 && IsAccessor(call))
            {
                Expression rep = new MemberReferenceExpression(AccessorTarget(call, target), target.MemberName[4..]);
                if (call.Annotation<ResolveResult>() is { } rr) rep.AddAnnotation(rr);
                call.ReplaceWith(rep);
            }
            else if (target.MemberName.StartsWith("set_", StringComparison.Ordinal) && args.Count == 1 && IsAccessor(call))
                call.ReplaceWith(new AssignmentExpression(new MemberReferenceExpression(AccessorTarget(call, target), target.MemberName[4..]), args[0].Detach()));
            else if (target.MemberName.StartsWith("add_", StringComparison.Ordinal) && args.Count == 1 && IsAccessor(call))
                call.ReplaceWith(new AssignmentExpression(new MemberReferenceExpression(AccessorTarget(call, target), target.MemberName[4..]), AssignmentOperatorType.Add, args[0].Detach()));
            else if (target.MemberName.StartsWith("remove_", StringComparison.Ordinal) && args.Count == 1 && IsAccessor(call))
                call.ReplaceWith(new AssignmentExpression(new MemberReferenceExpression(AccessorTarget(call, target), target.MemberName[7..]), AssignmentOperatorType.Subtract, args[0].Detach()));
            else if (target.MemberName is ".ctor" or "_ctor" && call.Parent is ExpressionStatement s)
                RewriteCtorStatement(call, target, args, s);
            else if (target.MemberName is ".cctor" or "_cctor" && call.Parent is ExpressionStatement sCctor)
                sCctor.Remove();
            else if (target.MemberName == "CreateString")
                call.ReplaceWith(new ObjectCreateExpression(new PrimitiveType("string"), args.Select(a => a.Detach())));
            else if (target.MemberName == "GetTextContainerLocalCorners" && args.Count == 0 && call.Parent is ExpressionStatement)
                target.MemberName = "ForceMeshUpdate";
            // A member named like a string-hash computation is not rewritten to GetHashCode:
            // the algorithms differ and the managed hash is randomized per process, so the
            // original call stays visible unless identity and algorithm are both proven.
            else if (target.MemberName == "AsPointer" && args.Count == 1 && IsUnsafeTarget(target.Target))
                ReinterpretFixups.RewriteUnsafePointerCall(call, target.Target, args[0], compilation, visibleInReference);
            else if (target.MemberName == "As" && target.TypeArguments.Count == 2 && args.Count == 1
                && IsUnsafeTarget(target.Target)
                && args[0] is DirectionExpression { Expression: var asInner }
                && asInner.Annotation<InlinedCallReconstructor.OutlinedReference>() is null
                && UnwrapParens(asInner) is not (IdentifierExpression or MemberReferenceExpression or IndexerExpression or PointerReferenceExpression or UnaryOperatorExpression { Operator: UnaryOperatorType.Dereference }))
            {
                call.ReplaceWith(new InvocationExpression(
                    NativeIntrinsicsAst.ReinterpretReference(target.TypeArguments.Last().Clone()),
                    asInner.Detach()));
            }
            else if (target.MemberName == "Reinterpret" && args.Count == 1 && target.TypeArguments.Count == 1)
            {
                var tArg = target.TypeArguments.First();
                if (tArg is ComposedType { PointerRank: > 0 } ptrT)
                {
                    call.ReplaceWith(new CastExpression(ptrT.Clone(), new InvocationExpression(
                        NativeIntrinsicsAst.ReinterpretReferenceOn(target.Target.Detach(), new SimpleType("nint")),
                        args[0].Detach())));
                }
                else if (IsSingleAstType(tArg) && TryEvalConstInt(args[0], out var floatBits))
                {
                    var f = BitConverter.Int32BitsToSingle(unchecked((int)floatBits));
                    if (!float.IsNaN(f) && !float.IsInfinity(f))
                        call.ReplaceWith(new PrimitiveExpression(f));
                }
                else if (IsDoubleAstType(tArg) && TryEvalConstInt(args[0], out var doubleBits))
                {
                    var d = BitConverter.Int64BitsToDouble(doubleBits);
                    if (!double.IsNaN(d) && !double.IsInfinity(d))
                        call.ReplaceWith(new PrimitiveExpression(d));
                }
            }
            else if (target.MemberName == "Write" && args.Count == 2 && IsUnsafeTarget(target.Target))
            {
                if (args[0] is UnaryOperatorExpression { Operator: UnaryOperatorType.AddressOf, Expression: var lhs })
                {
                    if (args[1] is NullReferenceExpression && call.Parent is ExpressionStatement s0) s0.Remove();
                    else call.ReplaceWith(new AssignmentExpression(lhs.Detach(), args[1].Detach()));
                }
                else if (call.Parent is ExpressionStatement s1)
                {
                    if (args[1] is InvocationExpression or ObjectCreateExpression) s1.Expression = args[1].Detach();
                    else s1.Remove();
                }
                else call.ReplaceWith(args[1].Detach());
            }
            else if (target.MemberName == "CopyBlockUnaligned" && args.Count == 3 && IsUnsafeTarget(target.Target)
                && call.Parent is ExpressionStatement copyEs && IsZeroByteCount(args[2], copyEs))
            {
                copyEs.Remove();
            }
            else if (target.MemberName == "CallNative" && args.Any(a => a is NamedArgumentExpression))
            {
                var ordered = args.Select((a, idx) => (a, key: CallNativeOrder(a, idx))).OrderBy(x => x.key)
                    .Select(x => x.a is NamedArgumentExpression na ? na.Expression.Detach() : x.a.Detach()).ToList();
                call.Arguments.Clear();
                foreach (var a in ordered) call.Arguments.Add(a);
            }
        }
    }

    private static void MergeEulerRotationDefault(List<ExpressionStatement> candidates)
    {
        foreach (var es in candidates)
        {
            if (es.Parent is null || es.Expression is not InvocationExpression { Target: MemberReferenceExpression { MemberName: "Euler", Target: TypeReferenceExpression or IdentifierExpression { Identifier: "Quaternion" } } } euler)
                continue;
            if (es.NextSibling is ExpressionStatement { Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: MemberReferenceExpression { MemberName: "rotation" } rotLhs, Right: DefaultValueExpression } } nextRot)
            {
                nextRot.Expression = new AssignmentExpression(rotLhs.Detach(), euler.Detach());
                es.Remove();
            }
        }
    }

    private static int CallNativeOrder(Expression a, int idx) => a is NamedArgumentExpression na
        ? na.Name switch { "native" => 0, "arg1" => 1, "arg2" => 2, "arg3" => 3, "arg4" => 4, _ => 10 + idx }
        : idx;

    private static bool TryCreateINumberBaseLiteralFromExplicitName(Expression targetExpr, string memberName, bool isOne, out Expression literal)
    {
        literal = null!;
        if (targetExpr is TypeReferenceExpression tre)
        {
            var tAst = tre.Type;
            literal = CreateTypedNumericLiteral(tAst, (tAst as PrimitiveType)?.Keyword ?? DottedName(tAst), isOne);
            return true;
        }
        var lt = memberName.IndexOf('<');
        var gt = lt >= 0 ? memberName.LastIndexOf('>') : -1;
        if (lt >= 0 && gt > lt)
        {
            var inner = memberName[(lt + 1)..gt].Trim();
            literal = CreateTypedNumericLiteral(new SimpleType(inner), inner, isOne);
            return true;
        }
        return false;
    }

    private static bool TryCreateINumberBaseLiteral(AstType castType, bool isOne, out Expression literal)
    {
        literal = null!;
        static bool MatchesINumberBase(string name) =>
            name == "INumberBase"
            || name.EndsWith(".INumberBase", StringComparison.Ordinal)
            || name.EndsWith("::INumberBase", StringComparison.Ordinal);

        if (castType is SimpleType { Identifier: var rawId, TypeArguments.Count: 0 }
            && rawId.Contains("INumberBase<", StringComparison.Ordinal))
        {
            var lt = rawId.IndexOf('<');
            var gt = lt >= 0 ? rawId.LastIndexOf('>') : -1;
            if (lt >= 0 && gt > lt)
            {
                var inner = rawId[(lt + 1)..gt].Trim();
                literal = CreateTypedNumericLiteral(new SimpleType(inner), inner, isOne);
                return true;
            }
        }

        AstType? elem = castType switch
        {
            SimpleType { Identifier: var id, TypeArguments.Count: 1 } st when MatchesINumberBase(id) => st.TypeArguments.First(),
            MemberType { MemberName: var mn, TypeArguments.Count: 1 } mt when MatchesINumberBase(mn) => mt.TypeArguments.First(),
            _ => null,
        };
        if (elem is null) return false;
        var kw = (elem as PrimitiveType)?.Keyword
            ?? (elem as SimpleType)?.Identifier
            ?? (elem as MemberType)?.MemberName;
        literal = CreateTypedNumericLiteral(elem, kw, isOne);
        return true;
    }

    private static Expression CreateTypedNumericLiteral(AstType elem, string? typeName, bool isOne)
    {
        var v = isOne ? 1 : 0;
        var kw = typeName switch
        {
            "long" or "Int64" or "System.Int64" => "long",
            "ulong" or "UInt64" or "System.UInt64" => "ulong",
            "int" or "Int32" or "System.Int32" => "int",
            "uint" or "UInt32" or "System.UInt32" => "uint",
            "float" or "Single" or "System.Single" => "float",
            "double" or "Double" or "System.Double" => "double",
            "decimal" or "Decimal" or "System.Decimal" => "decimal",
            "short" or "Int16" or "System.Int16" => "short",
            "ushort" or "UInt16" or "System.UInt16" => "ushort",
            "byte" or "Byte" or "System.Byte" => "byte",
            "sbyte" or "SByte" or "System.SByte" => "sbyte",
            _ => null,
        };
        return kw switch
        {
            "long" => new PrimitiveExpression((long)v),
            "ulong" => new PrimitiveExpression((ulong)v),
            "int" => new PrimitiveExpression(v),
            "uint" => new PrimitiveExpression((uint)v),
            "float" => new PrimitiveExpression((float)v),
            "double" => new PrimitiveExpression((double)v),
            "decimal" => new PrimitiveExpression((decimal)v),
            "short" or "ushort" or "byte" or "sbyte" => new CastExpression(elem.Clone(), new PrimitiveExpression(v)),
            _ => isOne ? new CastExpression(elem.Clone(), new PrimitiveExpression(1)) : new DefaultValueExpression(elem.Clone()),
        };
    }

    internal static void ApplyLateCleanups(SyntaxTree tree, ICompilation? compilation = null)
    {
        RewriteLateIntrinsics(tree);
        DropZeroByteCopyBlockUnaligned(tree);
        SanitizeInaccessiblePointerAndByRefNodes(tree);
        StripRedundantZeroFieldStores(tree);
        CastFixups.RepairUnboundGenericCasts(tree, compilation);
        CastFixups.RetargetInvalidValueCasts(tree, compilation);
        CastFixups.RepairUnconstrainedTypeParameterNullComparisons(tree);
        CastFixups.RetargetArrayStoreCasts(tree);
        DeclareUndeclaredAssignedLocals(tree);
        LocalTypeNarrowing.RetargetStateMachineInterfaceLocals(tree, compilation);
        LocalTypeNarrowing.RewriteStateMachineBackPointerReads(tree, compilation);
        SpellStructNegationAsUnaryMinus(tree);
        RetargetKeyValuePairCasts(tree);
        SpellSwitchLabelsInGoverningType(tree);
        CastFixups.RetargetDelegateCastLambdaParameters(tree);
        BindingRepair.Apply(tree, compilation);
    }

    private static void SanitizeInaccessiblePointerAndByRefNodes(SyntaxTree tree)
    {
        foreach (var ct in AstWalk.Collect<ComposedType>(tree))
        {
            if (ct.Parent is null || ct.PointerRank == 0) continue;
            var baseStr = ct.BaseType.ToString();
            if (baseStr.StartsWith("global::Interop.", StringComparison.Ordinal)
                || baseStr.StartsWith("Interop.", StringComparison.Ordinal))
            {
                if (ct.Parent is CastExpression ce && ce.Parent is AssignmentExpression)
                    ce.ReplaceWith(new NullReferenceExpression());
                else
                    ct.BaseType = new PrimitiveType("void");
            }
        }
        foreach (var call in AstWalk.Collect<InvocationExpression>(tree))
        {
            if (call.Parent is null || call.Arguments.Count != 1) continue;
            if (call.Target is not MemberReferenceExpression { MemberName: "Reinterpret", TypeArguments.Count: 1 } mr) continue;
            var arg = UnwrapParens(call.Arguments.Single());
            if (arg is CastExpression { Type: PrimitiveType { Keyword: "object" } } objCast)
                arg = UnwrapParens(objCast.Expression);
            var t = arg.Annotation<ResolveResult>()?.Type ?? arg.Annotation<LocalResolveResult>()?.Type;
            var isByRefLike = t?.FullName == "System.ByReference" || t?.Name == "ByReference" || t?.Name == "ByReference`1";
            if (!isByRefLike && arg is MemberReferenceExpression argMr)
            {
                var ft = (argMr.GetSymbol() as IField)?.ReturnType ?? (argMr.GetSymbol() as IProperty)?.ReturnType;
                isByRefLike = ft?.Name is "ByReference" or "ByReference`1";
            }
            // Never fabricate `default(T)` for an assignment-position carrier update the
            // decomposition in ReinterpretFixups declined (unknown layout / non-numeric value):
            // an honest visible reinterpret compiles as residue; a fabricated zero silently
            // destroys the pointer advance. Everywhere else the value is unrecoverable and
            // `default(T)` is the established honest placeholder.
            var inCarrierAssignment = call.Parent is AssignmentExpression { Operator: AssignmentOperatorType.Assign } a
                && a.Right == call
                && (a.Left is IdentifierExpression or MemberReferenceExpression);
            if (isByRefLike && !inCarrierAssignment)
                call.ReplaceWith(new DefaultValueExpression(mr.TypeArguments.First().Clone()));
        }
    }

    private static bool TryRewriteIntrinsicCall(InvocationExpression call)
    {
        if (call.Target is IdentifierExpression { Identifier: "ILSpyHelper_AsRefReadOnly" } && call.Arguments.Count == 1)
        {
            call.ReplaceWith(call.Arguments.Single().Detach());
            return true;
        }
        if (call.Arguments.Count != 0 || call.Target is not MemberReferenceExpression target) return false;
        var name = target.MemberName;
        var isOne = name.EndsWith("One", StringComparison.Ordinal);
        if (name is "get_Zero" or "get_One" or "Zero" or "One"
            && UnwrapParens(target.Target) is CastExpression cast
            && TryCreateINumberBaseLiteral(cast.Type, isOne, out var literal))
        {
            call.ReplaceWith(literal);
            return true;
        }
        if (!name.Contains("INumberBase<", StringComparison.Ordinal)
            || !(name.EndsWith(".get_Zero", StringComparison.Ordinal) || name.EndsWith(".get_One", StringComparison.Ordinal)
                || name.EndsWith(".Zero", StringComparison.Ordinal) || name.EndsWith(".One", StringComparison.Ordinal))
            || !TryCreateINumberBaseLiteralFromExplicitName(target.Target, name, isOne, out var explicitLiteral)) return false;
        call.ReplaceWith(explicitLiteral);
        return true;
    }

    private static void RewriteLateIntrinsics(SyntaxTree tree)
    {
        var invocations = new List<InvocationExpression>();
        var members = new List<MemberReferenceExpression>();
        AstWalk.ForEachNode(tree, node =>
        {
            if (node is InvocationExpression { Arguments.Count: 0 }
                or InvocationExpression { Arguments.Count: 1, Target: IdentifierExpression { Identifier: "ILSpyHelper_AsRefReadOnly" } })
                invocations.Add((InvocationExpression)node);
            else if (node is MemberReferenceExpression { MemberName: "Zero" or "One" } member)
                members.Add(member);
        });
        foreach (var call in invocations)
            if (call.Parent is not null) TryRewriteIntrinsicCall(call);
        foreach (var mr in members)
        {
            if (mr.Parent is null or InvocationExpression) continue;
            if (UnwrapParens(mr.Target) is CastExpression { Type: var numInterfaceType }
                && TryCreateINumberBaseLiteral(numInterfaceType, mr.MemberName == "One", out var numLiteral))
            {
                mr.ReplaceWith(numLiteral);
            }
        }
        FixCanonMemberTypes(tree);
    }

    private static void FixCanonMemberTypes(SyntaxTree tree)
    {
        var memberTypes = new List<MemberType>();
        var simpleTypes = new List<SimpleType>();
        AstWalk.ForEachNode(tree, n =>
        {
            if (n is MemberType mt) memberTypes.Add(mt);
            else if (n is SimpleType st) simpleTypes.Add(st);
        });
        foreach (var mt in memberTypes)
        {
            if (mt.Parent is null || mt.MemberName != "__Canon") continue;
            mt.ReplaceWith(new PrimitiveType("object"));
        }
        foreach (var st in simpleTypes)
        {
            if (st.Parent is null || st.Identifier != "__Canon") continue;
            st.ReplaceWith(st.Slot == Slots.TypeArgument ? ReplacementForTypeArgument(st) : new PrimitiveType("object"));
        }
    }

    private static void DropZeroByteCopyBlockUnaligned(SyntaxTree tree)
    {
        foreach (var call in AstWalk.Collect<InvocationExpression>(tree))
        {
            if (call.Parent is not ExpressionStatement copyEs) continue;
            if (call.Target is not MemberReferenceExpression { MemberName: "CopyBlockUnaligned" } target) continue;
            if (call.Arguments.Count != 3 || !IsUnsafeTarget(target.Target)) continue;
            if (IsZeroByteCount(call.Arguments.ElementAt(2), copyEs))
                copyEs.Remove();
        }
    }

    private static bool IsZeroByteCount(Expression sizeArg, Statement atStmt)
    {
        static Expression UnwrapCasts(Expression e)
        {
            while (true)
            {
                e = UnwrapParens(e);
                if (e is CastExpression ce) { e = ce.Expression; continue; }
                return e;
            }
        }
        static bool IsZeroExpr(Expression e)
        {
            e = UnwrapCasts(e);
            return e switch
            {
                PrimitiveExpression { Value: 0 or 0u or 0L or 0UL or (byte)0 or (sbyte)0 or (short)0 or (ushort)0 } => true,
                BinaryOperatorExpression { Operator: BinaryOperatorType.Multiply } m => IsZeroExpr(m.Left) || IsZeroExpr(m.Right),
                _ => false,
            };
        }
        var unwrapped = UnwrapCasts(sizeArg);
        if (IsZeroExpr(unwrapped)) return true;
        if (unwrapped is not IdentifierExpression id) return false;
        for (var prev = atStmt.PrevSibling; prev is not null; prev = prev.PrevSibling)
        {
            if (prev is VariableDeclarationStatement vds)
            {
                foreach (var v in vds.Variables)
                {
                    if (v.Name == id.Identifier)
                        return v.Initializer is not null && IsZeroExpr(v.Initializer);
                }
            }
            else if (prev is ExpressionStatement { Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: IdentifierExpression lhs } assign }
                && lhs.Identifier == id.Identifier)
            {
                return IsZeroExpr(assign.Right);
            }
        }
        return false;
    }

    private static void CollapseCrossTypeCoroutineFactories(List<VariableDeclarationStatement> candidates)
    {
        foreach (var decl in candidates)
        {
            if (decl.Parent is not BlockStatement block) continue;
            var v = decl.Variables.Single();
            if (v.Initializer is not ObjectCreateExpression { Type: MemberType mt } || ParseStateMachineFactory(mt.MemberName) is not { } factoryName) continue;
            var stmts = block.Statements.ToList();
            var idx = stmts.IndexOf(decl) + 1;
            var setup = new List<Statement>();
            Expression? receiver = null;
            var bad = false;
            while (idx < stmts.Count && stmts[idx] is ExpressionStatement { Expression: AssignmentExpression { Left: MemberReferenceExpression { Target: IdentifierExpression id } m } a }
                && id.Identifier == v.Name)
            {
                if (m.MemberName is "<>1__state" or "__1__state") { }
                else if (m.MemberName is "<>4__this" or "__4__this") receiver = a.Right;
                else { bad = true; break; }
                setup.Add(stmts[idx++]);
            }
            if (bad || receiver is null) continue;
            var uses = new List<IdentifierExpression>();
            AstWalk.Collect<IdentifierExpression>(block, i =>
            {
                if (i.Identifier != v.Name) return false;
                for (AstNode? a = i.Parent; a is not null && a != block; a = a.Parent)
                    if (a == decl || setup.Contains(a)) return false;
                return true;
            }, uses);
            if (uses.Count != 1) continue;
            uses[0].ReplaceWith(new InvocationExpression(new MemberReferenceExpression(receiver.Clone(), factoryName)));
            foreach (var s in setup) s.Remove();
            decl.Remove();
        }
    }

    private static string? ParseStateMachineFactory(string memberName)
    {
        if (memberName.StartsWith('<') && memberName.IndexOf(">d__", StringComparison.Ordinal) is > 1 and var idx1)
            return memberName[1..idx1];
        if (memberName.StartsWith('_') && memberName.IndexOf("_d__", StringComparison.Ordinal) is > 1 and var idx2)
            return memberName[1..idx2];
        return null;
    }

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
                var v = decl.Variables.Single();
                if (v.Name != id.Identifier) continue;
                return v.Initializer is ThisReferenceExpression or BaseReferenceExpression;
            }
        }
        return false;
    }

    private static void RewriteCtorStatement(InvocationExpression call, MemberReferenceExpression target, List<Expression> args, ExpressionStatement s)
    {
        // Keep explicit base calls until native housekeeping and dead locals
        // have been removed from the prefix of the constructor body.
        if (s.Parent is BlockStatement { Parent: ConstructorDeclaration { Initializer: null } }
            && IsBaseReceiver(target.Target, s) && args.Count > 0) return;
        if (s.GetParent<ConstructorDeclaration>() is not null && args.Count == 0 && (Unwrap(target.Target) is BaseReferenceExpression or ThisReferenceExpression || IsBaseReceiver(target.Target, s)))
        { s.Remove(); return; }
        if (target.Target is IdentifierExpression local && s.PrevSibling is VariableDeclarationStatement { Variables.Count: 1 } d
            && d.Variables.Single().Name == local.Identifier && d.Variables.Single().Initializer is ObjectCreateExpression { Arguments.Count: 0 } oce0)
        {
            if (call.Annotation<InvocationResolveResult>()?.Member is IMethod ctorM
                && oce0.Annotation<ResolveResult>()?.Type.GetDefinition() is { } createdTd
                && ctorM.DeclaringTypeDefinition is { } ctorTd
                && !Equals(ctorTd, createdTd))
            {
                s.Remove();
                return;
            }
            foreach (var a in args) oce0.Arguments.Add(a.Detach());
            s.Remove();
            return;
        }
        if (target.Target is InvocationExpression { Target: MemberReferenceExpression { MemberName: "Reinterpret" } reinterp } outer
            && reinterp.TypeArguments.Count == 1
            && outer.Arguments.FirstOrDefault() is IdentifierExpression or MemberReferenceExpression)
        {
            var ctorType = reinterp.TypeArguments.First();
            var loc = outer.Arguments.First();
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
                            && mr.TypeArguments.FirstOrDefault() is PrimitiveType { Keyword: "object" })
                        {
                            recv = mr.Parent is InvocationExpression inv ? inv.Arguments.First() : recv;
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
        s.Remove();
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

    private static bool IsNativeHousekeepingCall(InvocationExpression inv) => inv.Target switch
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
                    { Target: MemberReferenceExpression { MemberName: ".ctor" or "_ctor" } member } call }
                    && IsBaseReceiver(member.Target, stmt))
                {
                    if (ctor.Initializer is null && safePrefix && call.Arguments.All(a => IsInitializerArgument(a, ctor)))
                    {
                        var initializer = new ConstructorInitializer { ConstructorInitializerType = ConstructorInitializerType.Base };
                        foreach (var argument in call.Arguments.ToArray()) initializer.Arguments.Add(argument.Detach());
                        ctor.Initializer = initializer;
                    }
                    stmt.Remove();
                    break;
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

        static bool IsInitializerArgument(Expression argument, ConstructorDeclaration ctor) => argument switch
        {
            NamedArgumentExpression named => IsInitializerArgument(named.Expression, ctor),
            DirectionExpression direction => IsInitializerArgument(direction.Expression, ctor),
            NullReferenceExpression or PrimitiveExpression => true,
            IdentifierExpression identifier => ctor.Parameters.Any(p => p.Name == identifier.Identifier),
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
            if (s.Parent is null) continue;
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

    private static bool HasRvalueRoot(Expression e)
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

    private static void FixLeakedTypeParameters(SyntaxTree tree)
    {
        var leaked = new List<SimpleType>();
        AstWalk.Collect<SimpleType>(tree, static st =>
            !string.IsNullOrEmpty(st.Identifier) && !(st.Slot == Slots.TypeArgument && string.IsNullOrEmpty(st.Identifier))
            && (st.Identifier[0] == '!' || st.Identifier is "_0" or "_1" or "_2" or "_3" or "__0" or "__1" or "__2" or "__3" or "TKey" or "TValue" or "T" or "__Canon"),
            leaked);
        FixLeakedTypeParametersCore(leaked);
    }

    private static void FixLeakedTypeParametersCore(List<SimpleType> leaked)
    {
        foreach (var st in leaked)
        {
            if (st.Parent is null) continue;
            var rt = st.Annotation<TypeResolveResult>()?.Type;
            if (st.Identifier != "__Canon" && rt is not null && rt.Kind is not (TypeKind.Unknown or TypeKind.TypeParameter)) continue;
            var isDeclared = false;
            for (AstNode? a = st.Parent; a is not null && !isDeclared; a = a.Parent)
            {
                switch (a)
                {
                    case TypeDeclaration td:
                        foreach (var tp in td.TypeParameters) if (tp.Name == st.Identifier) { isDeclared = true; break; }
                        break;
                    case MethodDeclaration md:
                        foreach (var tp in md.TypeParameters) if (tp.Name == st.Identifier) { isDeclared = true; break; }
                        break;
                    case DelegateDeclaration dd:
                        foreach (var tp in dd.TypeParameters) if (tp.Name == st.Identifier) { isDeclared = true; break; }
                        break;
                }
            }
            if (!isDeclared)
                st.ReplaceWith(st.Slot == Slots.TypeArgument ? ReplacementForTypeArgument(st) : new PrimitiveType("object"));
        }
    }

    private static void FixLeakedAndConstantPatterns(SyntaxTree tree)
    {
        var leaked = new List<SimpleType>();
        var arrays = new List<ArrayCreateExpression>();
        var casts = new List<CastExpression>();
        var bins = new List<BinaryOperatorExpression>();
        AstWalk.ForEachNode(tree, n =>
        {
            switch (n)
            {
                case SimpleType st when st.Parent is not null && !string.IsNullOrEmpty(st.Identifier)
                    && (st.Identifier[0] == '!' || st.Identifier is "_0" or "_1" or "_2" or "_3" or "__0" or "__1" or "__2" or "__3" or "TKey" or "TValue" or "T" or "__Canon"):
                    leaked.Add(st);
                    break;
                case ArrayCreateExpression ace when ace.Arguments.Count > 0:
                    arrays.Add(ace);
                    break;
                case CastExpression c when c.Type is PrimitiveType { Keyword: "uint" or "ulong" or "byte" or "ushort" or "int" or "sbyte" or "short" }:
                    casts.Add(c);
                    break;
                case BinaryOperatorExpression b when b.Parent is not (BinaryOperatorExpression or ParenthesizedExpression or CastExpression or UncheckedExpression):
                    bins.Add(b);
                    break;
            }
        });

        FixLeakedTypeParametersCore(leaked);

        foreach (var ace in arrays)
        {
            foreach (var arg in ace.Arguments.ToList())
            {
                if (!HasIdentMemberOrCall(arg) && TryEvalConstInt(arg, out var len) && len < 0)
                    arg.ReplaceWith(new PrimitiveExpression(0));
            }
        }

        for (var i = casts.Count - 1; i >= 0; i--)
        {
            var cast = casts[i];
            if (cast.Parent is null or UncheckedExpression || HasUncheckedAncestor(cast)) continue;
            if (HasIdentMemberOrCall(cast.Expression)) continue;
            var kw = ((PrimitiveType)cast.Type).Keyword;
            if (!AstWalk.HasAny<DefaultValueExpression>(cast.Expression))
            {
                if (TryEvalConstInt(cast.Expression, out var intVal))
                {
                    if (IsIntInTargetRange(kw, intVal)) continue;
                }
                else if (TryEvalConstFloat(cast.Expression, out var dblVal)
                    && double.IsFinite(dblVal)
                    && TryConvertFloatInRange(kw, dblVal, out var folded))
                {
                    if (Unwrap(cast.Expression) is BinaryOperatorExpression or UnaryOperatorExpression)
                        cast.ReplaceWith(new PrimitiveExpression(folded));
                    continue;
                }
            }
            if (HasPrimOrDefault(cast.Expression))
                cast.ReplaceWith(new UncheckedExpression(cast.Clone()));
        }

        for (var i = bins.Count - 1; i >= 0; i--)
        {
            var bin = bins[i];
            if (bin.Parent is null or BinaryOperatorExpression or ParenthesizedExpression or CastExpression or UncheckedExpression) continue;
            if (!HasIdentMemberOrCall(bin) && TryEvalDefaultComparison(bin, out var constBool))
            {
                bin.ReplaceWith(new PrimitiveExpression(constBool));
                continue;
            }
            if (HasUncheckedAncestor(bin)) continue;
            if (!AstWalk.HasAny<DefaultValueExpression>(bin)) continue;
            if (HasIdentMemberOrCall(bin)) continue;
            bin.ReplaceWith(new UncheckedExpression(bin.Clone()));
        }

        foreach (var ifs in AstWalk.Collect<IfElseStatement>(tree, static s => s.Condition is PrimitiveExpression { Value: bool } && s.Parent is BlockStatement))
        {
            if (ifs.Parent is not BlockStatement block || ifs.Condition is not PrimitiveExpression { Value: bool condVal }) continue;
            if (!condVal)
            {
                if (ifs.FalseStatement is null)
                    ifs.Remove();
                else if (ifs.FalseStatement is BlockStatement fb && !fb.Statements.OfType<VariableDeclarationStatement>().Any())
                {
                    foreach (var st in fb.Statements.ToList())
                        block.Statements.InsertBefore(ifs, st.Detach());
                    ifs.Remove();
                }
                else
                {
                    var rep = ifs.FalseStatement.Detach();
                    if (rep is BlockStatement || !rep.Descendants.OfType<VariableDeclarationStatement>().Any())
                        ifs.ReplaceWith(rep);
                }
            }
            else if (ifs.TrueStatement is BlockStatement tb && !tb.Statements.OfType<VariableDeclarationStatement>().Any())
            {
                foreach (var st in tb.Statements.ToList())
                    block.Statements.InsertBefore(ifs, st.Detach());
                ifs.Remove();
            }
        }

        static bool TryEvalDefaultComparison(BinaryOperatorExpression b, out bool result)
        {
            result = false;
            if (b.Operator is not (BinaryOperatorType.Equality or BinaryOperatorType.InEquality
                or BinaryOperatorType.LessThan or BinaryOperatorType.LessThanOrEqual
                or BinaryOperatorType.GreaterThan or BinaryOperatorType.GreaterThanOrEqual))
                return false;
            if (!TryZeroConst(b.Left, out var lIsDef, out var lv) || !TryZeroConst(b.Right, out var rIsDef, out var rv))
                return false;
            if (!lIsDef && !rIsDef) return false;
            result = b.Operator switch
            {
                BinaryOperatorType.Equality => lv == rv,
                BinaryOperatorType.InEquality => lv != rv,
                BinaryOperatorType.LessThan => lv < rv,
                BinaryOperatorType.LessThanOrEqual => lv <= rv,
                BinaryOperatorType.GreaterThan => lv > rv,
                BinaryOperatorType.GreaterThanOrEqual => lv >= rv,
                _ => false,
            };
            return true;
        }

        static bool TryZeroConst(Expression e, out bool isDefault, out long val)
        {
            e = UnwrapParens(e);
            if (e is DefaultValueExpression dve && dve.Type is PrimitiveType
                {
                    Keyword: "int" or "uint" or "long" or "ulong" or "byte" or "sbyte" or "short" or "ushort" or "bool" or "char"
                })
            {
                isDefault = true;
                val = 0;
                return true;
            }
            isDefault = false;
            return TryEvalConstInt(e, out val);
        }

        static bool HasUncheckedAncestor(AstNode n)
        {
            for (AstNode? a = n.Parent; a is not null; a = a.Parent)
                if (a is UncheckedExpression) return true;
            return false;
        }
        static bool HasIdentMemberOrCall(AstNode n) =>
            n is IdentifierExpression or MemberReferenceExpression or InvocationExpression
            || AstWalk.HasAny(n, static x => x is IdentifierExpression or MemberReferenceExpression or InvocationExpression);
        static bool HasPrimOrDefault(AstNode n) =>
            n is PrimitiveExpression or DefaultValueExpression
            || AstWalk.HasAny(n, static x => x is PrimitiveExpression or DefaultValueExpression);
    }

    private static bool IsStrictDerivedType(IType derived, IType baseType) =>
        !derived.Equals(baseType) && derived.GetAllBaseTypes().Any(b => b.Equals(baseType));

    private static bool IsNonNullableValueTarget(Expression target)
    {
        var vt = target.Annotation<ResolveResult>()?.Type;
        if (vt is not null && vt.Kind is not (TypeKind.Unknown or TypeKind.TypeParameter))
            return vt.FullName != "System.Nullable" && !TypeSystemCache.TypeHasMember(vt, "Value");
        if (target is DefaultValueExpression dve && dve.Type is not ComposedType { HasNullableSpecifier: true }
            && dve.Type is not SimpleType { Identifier: "Nullable" } && dve.Type is not MemberType { MemberName: "Nullable" })
        {
            var dt = dve.Type?.Annotation<TypeResolveResult>()?.Type;
            return dt is not null && dt.Kind is not (TypeKind.Unknown or TypeKind.TypeParameter)
                && dt.FullName != "System.Nullable" && !TypeSystemCache.TypeHasMember(dt, "Value");
        }
        return false;
    }

    internal static PrimitiveType ReplacementForTypeArgument(SimpleType st)
    {
        ITypeDefinition? def = null;
        int argIndex = -1;
        if (st.Parent is SimpleType pst)
        {
            argIndex = pst.TypeArguments.TakeWhile(a => a != st).Count();
            def = pst.Annotation<TypeResolveResult>()?.Type.GetDefinition()
                ?? (pst.Parent as TypeReferenceExpression)?.Annotation<ResolveResult>()?.Type.GetDefinition()
                ?? (pst.Parent as ObjectCreateExpression)?.Annotation<ResolveResult>()?.Type.GetDefinition();
        }
        else if (st.Parent is MemberType pmt)
        {
            argIndex = pmt.TypeArguments.TakeWhile(a => a != st).Count();
            def = pmt.Annotation<TypeResolveResult>()?.Type.GetDefinition()
                ?? (pmt.Parent as TypeReferenceExpression)?.Annotation<ResolveResult>()?.Type.GetDefinition()
                ?? (pmt.Parent as ObjectCreateExpression)?.Annotation<ResolveResult>()?.Type.GetDefinition();
        }
        else if (st.Parent is MemberReferenceExpression pmr)
        {
            argIndex = pmr.TypeArguments.TakeWhile(a => a != st).Count();
            if ((pmr.Parent as InvocationExpression)?.Annotation<InvocationResolveResult>()?.Member is IMethod pm
                && argIndex >= 0 && argIndex < pm.TypeParameters.Count && pm.TypeParameters[argIndex].HasValueTypeConstraint)
                return new PrimitiveType("int");
        }
        if (def is not null && argIndex >= 0 && argIndex < def.TypeParameters.Count && def.TypeParameters[argIndex].HasValueTypeConstraint)
            return new PrimitiveType("int");
        return new PrimitiveType("object");
    }

    private static bool IsDelegateCreation(Expression e) => e is ObjectCreateExpression oce && (
        oce.Annotation<ResolveResult>()?.Type.Kind == TypeKind.Delegate
        || oce.Type.Annotation<TypeResolveResult>()?.Type.Kind == TypeKind.Delegate
        || (oce.Arguments.Count == 1 && (oce.Arguments.Single() is AnonymousMethodExpression or LambdaExpression
            || oce.Arguments.Single().Annotation<ResolveResult>()?.GetType().Name == "MethodGroupResolveResult")));

    private static bool IsAbstractTypeInTree(SyntaxTree tree, AstType type)
    {
        var name = type switch { SimpleType s => s.Identifier, MemberType m => m.MemberName, _ => "" };
        if (string.IsNullOrEmpty(name)) return false;
        var found = false;
        AstWalk.Visit<TypeDeclaration>(tree, td =>
        {
            if (!found && td.Modifiers.HasFlag(Modifiers.Abstract) && td.Name == name) found = true;
        });
        return found;
    }

    private static bool IsTypeNameInSet(HashSet<string> names, AstType type)
    {
        if (names.Count == 0) return false;
        var name = type switch { SimpleType s => s.Identifier, MemberType m => m.MemberName, _ => "" };
        return !string.IsNullOrEmpty(name) && names.Contains(name);
    }

    private static bool TryEvalConstInt(Expression expr, out long value)
    {
        value = 0;
        switch (expr)
        {
            case ParenthesizedExpression p:
                return TryEvalConstInt(p.Expression, out value);
            case DefaultValueExpression:
                return true;
            case PrimitiveExpression { Value: byte or sbyte or short or ushort or int or uint or long } pe:
                value = Convert.ToInt64(pe.Value);
                return true;
            case UnaryOperatorExpression u when TryEvalConstInt(u.Expression, out var uv):
                if (u.Operator == UnaryOperatorType.Plus) { value = uv; return true; }
                if (u.Operator == UnaryOperatorType.Minus) { value = unchecked(-uv); return true; }
                if (u.Operator == UnaryOperatorType.BitNot) { value = ~uv; return true; }
                return false;
            case CastExpression c when TryEvalConstInt(c.Expression, out var cv) && c.Type is PrimitiveType pt:
                switch (pt.Keyword)
                {
                    case "int": value = unchecked((int)cv); return true;
                    case "uint": value = unchecked((uint)cv); return true;
                    case "long": value = cv; return true;
                    case "short": value = unchecked((short)cv); return true;
                    case "ushort": value = unchecked((ushort)cv); return true;
                    case "sbyte": value = unchecked((sbyte)cv); return true;
                    case "byte": value = unchecked((byte)cv); return true;
                }
                return false;
            case BinaryOperatorExpression b when TryEvalConstInt(b.Left, out var lv) && TryEvalConstInt(b.Right, out var rv):
                switch (b.Operator)
                {
                    case BinaryOperatorType.Add: value = unchecked(lv + rv); return true;
                    case BinaryOperatorType.Subtract: value = unchecked(lv - rv); return true;
                    case BinaryOperatorType.Multiply: value = unchecked(lv * rv); return true;
                    case BinaryOperatorType.ShiftLeft: value = unchecked(lv << (int)(rv & 0x3F)); return true;
                    case BinaryOperatorType.ShiftRight: value = unchecked(lv >> (int)(rv & 0x3F)); return true;
                    case BinaryOperatorType.UnsignedShiftRight: value = unchecked((long)((ulong)lv >>> (int)(rv & 0x3F))); return true;
                    case BinaryOperatorType.BitwiseAnd: value = lv & rv; return true;
                    case BinaryOperatorType.BitwiseOr: value = lv | rv; return true;
                    case BinaryOperatorType.ExclusiveOr: value = lv ^ rv; return true;
                    case BinaryOperatorType.Divide when rv != 0: value = unchecked(lv / rv); return true;
                    case BinaryOperatorType.Modulus when rv != 0: value = unchecked(lv % rv); return true;
                }
                return false;
            default:
                return false;
        }
    }

    private static bool IsIntInTargetRange(string keyword, long value) => keyword switch
    {
        "sbyte" => value is >= sbyte.MinValue and <= sbyte.MaxValue,
        "byte" => value is >= byte.MinValue and <= byte.MaxValue,
        "short" => value is >= short.MinValue and <= short.MaxValue,
        "ushort" => value is >= ushort.MinValue and <= ushort.MaxValue,
        "int" => value is >= int.MinValue and <= int.MaxValue,
        "uint" => value is >= uint.MinValue and <= uint.MaxValue,
        "long" => true,
        "ulong" => value >= 0,
        _ => false,
    };

    private static bool TryConvertFloatInRange(string keyword, double value, out object converted)
    {
        converted = 0;
        var t = Math.Truncate(value);
        switch (keyword)
        {
            case "sbyte" when t is >= sbyte.MinValue and <= sbyte.MaxValue: converted = (sbyte)t; return true;
            case "byte" when t is >= byte.MinValue and <= byte.MaxValue: converted = (byte)t; return true;
            case "short" when t is >= short.MinValue and <= short.MaxValue: converted = (short)t; return true;
            case "ushort" when t is >= ushort.MinValue and <= ushort.MaxValue: converted = (ushort)t; return true;
            case "int" when t is >= int.MinValue and <= int.MaxValue: converted = (int)t; return true;
            case "uint" when t is >= uint.MinValue and <= uint.MaxValue: converted = (uint)t; return true;
            case "ulong" when t is >= 0.0 and < 18446744073709551616.0: converted = (ulong)t; return true;
            default: return false;
        }
    }

    private static bool TryEvalConstFloat(Expression expr, out double value)
    {
        value = 0;
        switch (expr)
        {
            case ParenthesizedExpression p:
                return TryEvalConstFloat(p.Expression, out value);
            case PrimitiveExpression { Value: float or double or byte or sbyte or short or ushort or int or uint or long or ulong } pe:
                value = Convert.ToDouble(pe.Value);
                return true;
            case UnaryOperatorExpression u when TryEvalConstFloat(u.Expression, out var uv):
                if (u.Operator == UnaryOperatorType.Plus) { value = uv; return true; }
                if (u.Operator == UnaryOperatorType.Minus) { value = -uv; return true; }
                return false;
            case CastExpression c when c.Type is PrimitiveType pt && TryEvalConstFloat(c.Expression, out var cv):
                switch (pt.Keyword)
                {
                    case "float": value = (float)cv; return true;
                    case "double": value = cv; return true;
                    case "int" when double.IsFinite(cv) && Math.Truncate(cv) is >= int.MinValue and <= int.MaxValue:
                        value = (int)cv; return true;
                    case "uint" when double.IsFinite(cv) && Math.Truncate(cv) is >= uint.MinValue and <= uint.MaxValue:
                        value = (uint)cv; return true;
                    case "long" when double.IsFinite(cv) && Math.Truncate(cv) is >= -9223372036854775808.0 and < 9223372036854775808.0:
                        value = (long)cv; return true;
                }
                return false;
            case BinaryOperatorExpression b when TryEvalConstFloat(b.Left, out var lv) && TryEvalConstFloat(b.Right, out var rv):
                switch (b.Operator)
                {
                    case BinaryOperatorType.Add: value = lv + rv; return true;
                    case BinaryOperatorType.Subtract: value = lv - rv; return true;
                    case BinaryOperatorType.Multiply: value = lv * rv; return true;
                    case BinaryOperatorType.Divide when rv != 0: value = lv / rv; return true;
                }
                return false;
            default:
                return false;
        }
    }

    private static Expression UnwrapLdftn(Expression e) => e switch
    {
        InvocationExpression { Target: IdentifierExpression { Identifier: "__ldftn" }, Arguments.Count: 1 } i => i.Arguments.Single(),
        CastExpression c => UnwrapLdftn(c.Expression),
        ParenthesizedExpression p => UnwrapLdftn(p.Expression),
        _ => e,
    };

    private static Expression Unwrap(Expression e) => e switch
    {
        ParenthesizedExpression p => Unwrap(p.Expression),
        CastExpression c => Unwrap(c.Expression),
        _ => e,
    };

    internal static Expression UnwrapParens(Expression e) => e is ParenthesizedExpression p ? UnwrapParens(p.Expression) : e;

    private static bool IsAddressOfCastChain(Expression e) => UnwrapParens(e) switch
    {
        UnaryOperatorExpression { Operator: UnaryOperatorType.AddressOf } => true,
        CastExpression c => IsAddressOfCastChain(c.Expression),
        _ => false,
    };

    private static void RewriteUnresolvedDelegateCreations(IEnumerable<ObjectCreateExpression> delegOces)
    {
        foreach (var oce in delegOces)
        {
            if (oce.Parent is null || oce.Arguments.Count != 2) continue;
            var last = oce.Arguments.Last();
            if (TryGetAsmDelegateTarget(last, out var asmTarget))
            {
                oce.ReplaceWith(NativeIntrinsicsAst.Reinterpret(oce.Type.Clone(), asmTarget.Detach()));
                continue;
            }
            if (IsUnresolvedDelegatePtr(oce.Arguments.First(), last))
                oce.ReplaceWith(new InvocationExpression(
                    NativeIntrinsicsAst.ReinterpretReference(oce.Type.Clone()),
                    new PrimitiveExpression("unresolved delegate target")));
        }
    }

    private static bool TryGetAsmDelegateTarget(Expression last, out Expression target)
    {
        var core = UnwrapParens(last);
        if (core is CastExpression cast && IsNintAstType(cast.Type) && IsAsmInvocation(Unwrap(cast.Expression)))
        {
            target = cast;
            return true;
        }
        if (core is InvocationExpression { Target: MemberReferenceExpression { MemberName: "Reinterpret" } mr, Arguments.Count: 1 } reint
            && IsNintAstType(mr.TypeArguments.FirstOrDefault())
            && IsAsmInvocation(Unwrap(reint.Arguments.Single())))
        {
            target = reint;
            return true;
        }
        if (IsAsmInvocation(core))
        {
            target = core;
            return true;
        }
        target = core;
        return false;
    }

    private static bool IsAsmInvocation(Expression e) => e is InvocationExpression inv && inv.Target switch
    {
        IdentifierExpression { Identifier: "Asm" } => true,
        MemberReferenceExpression { MemberName: "Asm" } => true,
        _ => false,
    };

    private static bool IsUnresolvedDelegatePtr(Expression first, Expression last) => last switch
    {
        DefaultValueExpression d => IsNintAstType(d.Type),
        CastExpression c when UnwrapParens(c.Expression) is InvocationExpression { Target: IdentifierExpression { Identifier: "__ldftn" } } => true,
        CastExpression c when IsAddressOfCastChain(c) => true,
        CastExpression { Expression: PrimitiveExpression { Value: 0 } } c =>
            IsNintAstType(c.Type) || first is NullReferenceExpression,
        InvocationExpression { Target: MemberReferenceExpression { MemberName: "Reinterpret" } mr } =>
            IsNintAstType(mr.TypeArguments.FirstOrDefault()),
        InvocationExpression { Target: IdentifierExpression { Identifier: "__ldftn" } } => true,
        _ => false,
    };

    internal static bool IsNintAstType(AstType? type) => type switch
    {
        PrimitiveType { Keyword: "nint" } => true,
        SimpleType { TypeArguments.Count: 0, Identifier: "nint" or "IntPtr" } => true,
        MemberType { TypeArguments.Count: 0, MemberName: "IntPtr", Target: SimpleType { TypeArguments.Count: 0, Identifier: "System" or "global::System" } or MemberType { MemberName: "System", Target: SimpleType { Identifier: "global" } } } => true,
        _ => false,
    };

    private static bool IsSingleAstType(AstType? type) => type switch
    {
        PrimitiveType { Keyword: "float" } => true,
        SimpleType { TypeArguments.Count: 0, Identifier: "Single" or "float" } => true,
        MemberType { TypeArguments.Count: 0, MemberName: "Single", Target: SimpleType { TypeArguments.Count: 0, Identifier: "System" or "global::System" } or MemberType { MemberName: "System", Target: SimpleType { Identifier: "global" } } } => true,
        _ => false,
    };

    private static bool IsDoubleAstType(AstType? type) => type switch
    {
        PrimitiveType { Keyword: "double" } => true,
        SimpleType { TypeArguments.Count: 0, Identifier: "Double" or "double" } => true,
        MemberType { TypeArguments.Count: 0, MemberName: "Double", Target: SimpleType { TypeArguments.Count: 0, Identifier: "System" or "global::System" } or MemberType { MemberName: "System", Target: SimpleType { Identifier: "global" } } } => true,
        _ => false,
    };

    internal static bool IsUnsafeTarget(Expression expr) => expr switch
    {
        TypeReferenceExpression { Type: SimpleType { TypeArguments.Count: 0, Identifier: var id } } => id.EndsWith("Unsafe", StringComparison.Ordinal),
        TypeReferenceExpression { Type: MemberType { TypeArguments.Count: 0, MemberName: var mn } } => mn.EndsWith("Unsafe", StringComparison.Ordinal),
        IdentifierExpression { TypeArguments.Count: 0, Identifier: var id } => id.EndsWith("Unsafe", StringComparison.Ordinal),
        MemberReferenceExpression { TypeArguments.Count: 0, MemberName: var mn } => mn.EndsWith("Unsafe", StringComparison.Ordinal),
        _ => expr.ToString().EndsWith("Unsafe", StringComparison.Ordinal),
    };

    private static bool IsReinterpretCall(Expression e) => e is InvocationExpression { Target: MemberReferenceExpression { MemberName: "Reinterpret" } };

    private static bool IsPrimitive(Expression e) =>
        e.Annotation<ResolveResult>()?.Type is { } t && t.GetDefinition()?.KnownTypeCode is >= KnownTypeCode.Boolean and <= KnownTypeCode.Double;

    private static bool IsAccessor(InvocationExpression call) =>
        call.Annotation<InvocationResolveResult>()?.Member is IMethod { IsAccessor: true } or null;

    /// <summary>
    /// The receiver to spell after an accessor call is sugared into a member access. An accessor of an explicit
    /// interface implementation is only reachable through its interface, so the receiver keeps that cast — dropping it
    /// produces <c>obj.Prop</c> on a type that does not declare the property (CS1061).
    /// </summary>
    private static Expression AccessorTarget(InvocationExpression call, MemberReferenceExpression target)
    {
        var receiver = target.Target.Detach();
        if (call.Annotation<InvocationResolveResult>()?.Member is not IMethod { IsAccessor: true } accessor) return receiver;
        var owner = accessor.AccessorOwner as IMember ?? accessor;
        if (!owner.IsExplicitInterfaceImplementation && !accessor.IsExplicitInterfaceImplementation) return receiver;
        if (owner.DeclaringTypeDefinition is not { } declaring) return receiver;
        var simpleName = target.MemberName[(target.MemberName.IndexOf('_') + 1)..];
        foreach (var baseType in declaring.DirectBaseTypes)
        {
            if (baseType.Kind != TypeKind.Interface) continue;
            if (!baseType.GetMembers(m => m.Name == simpleName).Any()) continue;
            return new CastExpression(new TypeSystemAstBuilder().ConvertType(baseType), receiver);
        }
        return receiver;
    }

    private static bool SameGenericDefinition(AstType a, AstType b) =>
        a is SimpleType sa && b is SimpleType sb && sa.Identifier == sb.Identifier && sa.TypeArguments.Count == sb.TypeArguments.Count && sa.TypeArguments.Count > 0
        || a is MemberType ma && b is MemberType mb && ma.MemberName == mb.MemberName && ma.TypeArguments.Count == mb.TypeArguments.Count && ma.TypeArguments.Count > 0;

    private static void FoldDoubleUnaryMinus(SyntaxTree tree)
    {
        foreach (var u in AstWalk.Collect<UnaryOperatorExpression>(tree, static e => e.Operator == UnaryOperatorType.Minus))
        {
            if (u.Parent is null) continue;
            var rawInner = UnwrapParens(u.Expression);
            if (rawInner is PrimitiveExpression pe)
            {
                Expression? folded = pe.Value switch
                {
                    sbyte v when v < 0 && v != sbyte.MinValue => new PrimitiveExpression(-v),
                    short v when v < 0 && v != short.MinValue => new PrimitiveExpression(-v),
                    int v when v < 0 && v != int.MinValue => new PrimitiveExpression(-v),
                    long v when v < 0 && v != long.MinValue => new PrimitiveExpression(-v),
                    float v when v < 0f => new PrimitiveExpression(-v),
                    double v when v < 0d => new PrimitiveExpression(-v),
                    _ => null,
                };
                if (folded is not null)
                {
                    u.ReplaceWith(folded);
                    continue;
                }
                if (u.Expression is not ParenthesizedExpression && pe.Value is int.MinValue or long.MinValue)
                    u.Expression = new ParenthesizedExpression(u.Expression.Detach());
            }
            else if (rawInner is UnaryOperatorExpression { Operator: UnaryOperatorType.Minus } innerMinus)
            {
                if (UnwrapParens(innerMinus.Expression) is PrimitiveExpression innerPe)
                    u.ReplaceWith(innerPe.Detach());
                else if (u.Expression is not ParenthesizedExpression)
                    u.Expression = new ParenthesizedExpression(innerMinus.Detach());
            }
        }
    }

    private static void FixDoubleToFloatAndThisAddress(SyntaxTree tree, in TreeFlags flags)
    {
        static bool CoerceDoubleLiteralToFloat(Expression expr, out Expression replacement)
        {
            if (expr is PrimitiveExpression { Value: double d })
            {
                replacement = new PrimitiveExpression((float)d);
                return true;
            }
            if (expr is UnaryOperatorExpression { Operator: UnaryOperatorType.Minus, Expression: PrimitiveExpression { Value: double dn } })
            {
                replacement = new UnaryOperatorExpression(UnaryOperatorType.Minus, new PrimitiveExpression((float)dn));
                return true;
            }
            replacement = null!;
            return false;
        }

        var floatLocalNames = new HashSet<string>(StringComparer.Ordinal);
        foreach (var vds in AstWalk.Collect<VariableDeclarationStatement>(tree))
        {
            if (vds.Type is not PrimitiveType { Keyword: "float" }) continue;
            foreach (var v in vds.Variables)
            {
                floatLocalNames.Add(v.Name);
                if (v.Initializer is not null && CoerceDoubleLiteralToFloat(v.Initializer, out var rep))
                    v.Initializer = rep;
            }
        }

        foreach (var assign in AstWalk.Collect<AssignmentExpression>(tree))
        {
            if (assign.Operator != AssignmentOperatorType.Assign || assign.Right is null) continue;
            var isFloatTarget = assign.Left.Annotation<ResolveResult>()?.Type.IsKnownType(KnownTypeCode.Single) == true
                || (assign.Left is IdentifierExpression id && floatLocalNames.Contains(id.Identifier));
            if (isFloatTarget && CoerceDoubleLiteralToFloat(assign.Right, out var rep))
                assign.Right = rep;
        }

        if (!flags.HasPointerSyntax) return;
        foreach (var u in AstWalk.Collect<UnaryOperatorExpression>(tree, static x => x.Operator == UnaryOperatorType.AddressOf))
        {
            if (u.Parent is null || UnwrapParens(u.Expression) is not ThisReferenceExpression) continue;
            var enclosingTd = u.GetParent<TypeDeclaration>();
            if (enclosingTd is { ClassType: ClassType.Struct }) continue;

            AstNode cur = u;
            while (cur.Parent is ParenthesizedExpression pe) cur = pe;
            if (cur.Parent is CastExpression { Type: ComposedType { PointerRank: 1 } ptrType } cast)
            {
                AstNode afterCast = cast;
                while (afterCast.Parent is ParenthesizedExpression pe2) afterCast = pe2;
                if (afterCast.Parent is UnaryOperatorExpression { Operator: UnaryOperatorType.Dereference } deref
                    && deref.Parent is not DirectionExpression
                    && !(deref.Parent is AssignmentExpression ae && ae.Left == deref))
                {
                    deref.ReplaceWith(new InvocationExpression(
                        NativeIntrinsicsAst.ReinterpretReference(ptrType.BaseType.Clone()),
                        new ThisReferenceExpression()));
                    continue;
                }
            }

            u.ReplaceWith(new InvocationExpression(
                NativeIntrinsicsAst.ReinterpretReference(new SimpleType("nint")),
                new ThisReferenceExpression()));
        }
    }

    private static void FoldReinterpretFloatLocals(SyntaxTree tree)
    {
        foreach (var method in AstWalk.Collect<MethodDeclaration>(tree, static m => m.Body is not null))
        {
            var decls = new Dictionary<string, (VariableDeclarationStatement Stmt, VariableInitializer Init, bool IsDouble)>(StringComparer.Ordinal);
            foreach (var vds in AstWalk.Collect<VariableDeclarationStatement>(method.Body))
            {
                if (vds.Variables.Count != 1) continue;
                var v = vds.Variables.Single();
                var kw = (vds.Type as PrimitiveType)?.Keyword;
                if (kw is "int" or "long")
                    decls[v.Name] = (vds, v, kw == "long");
            }
            if (decls.Count == 0) continue;

            var writes = new Dictionary<string, List<(AssignmentExpression Assign, long Bits)>>(StringComparer.Ordinal);
            var reads = new Dictionary<string, List<(InvocationExpression Call, bool IsDouble)>>(StringComparer.Ordinal);
            var invalid = new HashSet<string>(StringComparer.Ordinal);

            foreach (var id in AstWalk.Collect<IdentifierExpression>(method.Body))
            {
                if (id.TypeArguments.Count > 0 || !decls.ContainsKey(id.Identifier)) continue;
                var name = id.Identifier;
                if (invalid.Contains(name)) continue;

                if (id.Parent is AssignmentExpression ae && ae.Left == id && ae.Operator == AssignmentOperatorType.Assign
                    && TryEvalConstInt(ae.Right, out var bits))
                {
                    (writes.TryGetValue(name, out var wl) ? wl : writes[name] = []).Add((ae, bits));
                    continue;
                }
                if (id.Parent is InvocationExpression inv && inv.Arguments.Count == 1 && inv.Arguments.Single() == id
                    && inv.Target is MemberReferenceExpression { MemberName: "Reinterpret" } mr
                    && mr.Target.ToString().EndsWith("NativeIntrinsics", StringComparison.Ordinal))
                {
                    var ta = mr.TypeArguments.FirstOrDefault();
                    if (IsSingleAstType(ta) || IsDoubleAstType(ta))
                    {
                        (reads.TryGetValue(name, out var rl) ? rl : reads[name] = []).Add((inv, IsDoubleAstType(ta)));
                        continue;
                    }
                }
                invalid.Add(name);
            }

            foreach (var (name, (stmt, init, _)) in decls)
            {
                var rlist = reads.GetValueOrDefault(name);
                var wlist = writes.GetValueOrDefault(name);
                if (rlist is null || rlist.Count == 0 || wlist is null || wlist.Count == 0) continue;
                var toDouble = rlist[0].IsDouble;
                if (rlist.Any(r => r.IsDouble != toDouble)) continue;
                if (init.Initializer is not (null or DefaultValueExpression or PrimitiveExpression { Value: 0 or 0L }))
                    continue;

                if (!invalid.Contains(name))
                {
                    var newType = new PrimitiveType(toDouble ? "double" : "float");
                    stmt.Type = newType;
                    if (init.Initializer is DefaultValueExpression dve)
                        dve.Type = newType.Clone();
                    else if (init.Initializer is PrimitiveExpression pe)
                        pe.ReplaceWith(new PrimitiveExpression(toDouble ? 0.0 : 0.0f));

                    foreach (var (ae, bits) in wlist)
                        ae.Right = toDouble
                            ? new PrimitiveExpression(BitConverter.Int64BitsToDouble(bits))
                            : new PrimitiveExpression(BitConverter.Int32BitsToSingle(unchecked((int)bits)));
                    foreach (var (call, _) in rlist)
                        call.ReplaceWith(new IdentifierExpression(name));
                    continue;
                }

                // When the compiler reuses the local later (e.g. num3 = transforms.Length; after the switch in UiManager.Start),
                // promote only the prefix before the first non-const write if all reads in that prefix are Reinterpret calls.
                var order = new Dictionary<AstNode, int>();
                var seq = 0;
                AstWalk.ForEachNode(method.Body, n => order[n] = seq++);
                var lastReadPos = rlist.Max(r => order.GetValueOrDefault(r.Call, -1));
                var allRefs = AstWalk.Collect<IdentifierExpression>(method.Body, id => id.Identifier == name && id.TypeArguments.Count == 0);
                var cutoff = allRefs
                    .Where(id => id.Parent is AssignmentExpression a && a.Left == id && !wlist.Any(w => w.Assign == a))
                    .Select(id => order.GetValueOrDefault(id, int.MaxValue))
                    .DefaultIfEmpty(int.MaxValue)
                    .Min();
                if (cutoff <= lastReadPos) continue;
                if (allRefs.Any(id => order.GetValueOrDefault(id, int.MaxValue) < cutoff
                    && !(id.Parent is AssignmentExpression a && a.Left == id && wlist.Any(w => w.Assign == a))
                    && !(id.Parent is InvocationExpression inv && rlist.Any(r => r.Call == inv))))
                    continue;

                var preWrites = wlist.Where(w => order.GetValueOrDefault(w.Assign, int.MaxValue) < cutoff).ToList();
                if (preWrites.Count == 0) continue;
                var usedNames = decls.Keys.ToHashSet(StringComparer.Ordinal);
                var freshName = name + "Float";
                while (!usedNames.Add(freshName)) freshName += "_";
                var freshType = new PrimitiveType(toDouble ? "double" : "float");
                var freshDecl = new VariableDeclarationStatement(freshType, freshName, new DefaultValueExpression(freshType.Clone()));
                if (stmt.Parent is BlockStatement parentBlock) parentBlock.Statements.InsertBefore(stmt, freshDecl);
                foreach (var (ae, bits) in preWrites)
                {
                    ae.Left = new IdentifierExpression(freshName);
                    ae.Right = toDouble
                        ? new PrimitiveExpression(BitConverter.Int64BitsToDouble(bits))
                        : new PrimitiveExpression(BitConverter.Int32BitsToSingle(unchecked((int)bits)));
                }
                foreach (var (call, _) in rlist)
                    call.ReplaceWith(new IdentifierExpression(freshName));
            }
        }
    }

    /// <summary>
    /// A cast between two value types neither of which converts to the other (<c>(MobModelParameter)genericValue</c>,
    /// <c>(int)keyValuePair</c>) is a reinterpretation of the same bytes. Numeric conversions are real conversions and
    /// are left alone.
    /// </summary>
    /// <summary>
    /// <c>Math.Round(intExpr, ...)</c>: an integer literal, cast, or local makes the call ambiguous between the
    /// <c>decimal</c> and <c>double</c> overloads (CS0121), because the lift omitted the widening conversion to
    /// <c>double</c>. Cast integer first-arguments explicitly to <c>double</c>.
    /// </summary>
    private static void DisambiguateMathRound(SyntaxTree tree)
    {
        foreach (var inv in AstWalk.Collect<InvocationExpression>(tree))
        {
            if (inv.Arguments.Count is < 1 or > 3) continue;
            if (inv.Target is not MemberReferenceExpression { MemberName: "Round" or "Ceiling" or "Floor" } rounding) continue;
            if (rounding.MemberName is "Ceiling" or "Floor" && inv.Arguments.Count != 1) continue;
            var callee = UnwrapParens(rounding.Target);
            if (callee is not (IdentifierExpression { Identifier: "Math" }
                or MemberReferenceExpression { MemberName: "Math" }
                or TypeReferenceExpression { Type: SimpleType { Identifier: "Math" } or MemberType { MemberName: "Math" } })) continue;
            if (inv.Arguments.Count == 3
                && UnwrapParens(inv.Arguments.ElementAt(2)) is not MemberReferenceExpression { MemberName: "AwayFromZero" or "ToEven" or "ToZero" or "ToNegativeInfinity" or "ToPositiveInfinity" }) continue;
            var operand = UnwrapParens(inv.Arguments.ElementAt(0));
            if (!IsAmbiguousIntegerOperand(operand)) continue;
            operand.ReplaceWith(new CastExpression(new PrimitiveType("double"), (Expression)operand.Clone()));
        }

        static bool IsAmbiguousIntegerOperand(Expression operand) => operand switch
        {
            PrimitiveExpression { Value: sbyte or byte or short or ushort or int or uint or long or ulong } => true,
            DefaultValueExpression { Type: var t } => IsIntegerAstType(t),
            CastExpression { Type: var t } => IsIntegerAstType(t),
            IdentifierExpression { Identifier: var id } => FindDeclaredType(operand, id) is { } dt && IsIntegerAstType(dt),
            InvocationExpression { Target: IdentifierExpression { Identifier: "Asm" or "CallNative" } } => true,
            InvocationExpression { Target: MemberReferenceExpression { MemberName: "Asm" or "CallNative" } } => true,
            InvocationExpression { Target: MemberReferenceExpression { MemberName: "Reinterpret", TypeArguments.Count: 1 } re } => IsIntegerAstType(re.TypeArguments.First()),
            _ => false,
        };

        static bool IsIntegerAstType(AstType? type) => type switch
        {
            PrimitiveType { Keyword: "sbyte" or "byte" or "short" or "ushort" or "int" or "uint" or "long" or "ulong" } => true,
            SimpleType { Identifier: "SByte" or "Byte" or "Int16" or "UInt16" or "Int32" or "UInt32" or "Int64" or "UInt64" } => true,
            MemberType { MemberName: "SByte" or "Byte" or "Int16" or "UInt16" or "Int32" or "UInt32" or "Int64" or "UInt64" } => true,
            _ => false,
        };

        static AstType? FindDeclaredType(AstNode origin, string name)
        {
            for (AstNode? n = origin; n is not null; n = n.Parent)
            {
                switch (n)
                {
                    case BlockStatement b:
                        foreach (var vds in b.Statements.OfType<VariableDeclarationStatement>())
                            if (vds.Variables.Any(v => v.Name == name))
                                return vds.Type;
                        break;
                    case MethodDeclaration m:
                        foreach (var p in m.Parameters)
                            if (p.Name == name) return p.Type;
                        return null;
                    case ConstructorDeclaration c:
                        foreach (var p in c.Parameters)
                            if (p.Name == name) return p.Type;
                        return null;
                    case OperatorDeclaration o:
                        foreach (var p in o.Parameters)
                            if (p.Name == name) return p.Type;
                        return null;
                    case Accessor a when a.Slot == PropertyDeclaration.SetterSlot && name == "value":
                        return (a.Parent as PropertyDeclaration)?.ReturnType;
                }
            }
            return null;
        }
    }

    /// <summary>
    /// Unity's IL2CPP <c>System.RuntimeTypeHandle</c> declares a private <c>value</c> field (even in Unity 7 CoreCLR),
    /// whereas pristine .NET 10 <c>System.Private.CoreLib</c> uses <c>m_type</c>. Rewriting field stores/reads on
    /// <c>RuntimeTypeHandle.value</c> to <c>RuntimeTypeHandle.FromIntPtr</c>/<c>ToIntPtr</c> compiles against both
    /// Mono <c>mscorlib</c> and CoreCLR <c>System.Private.CoreLib</c> cleanly.
    /// </summary>
    private static void RewriteRuntimeTypeHandleValueField(SyntaxTree tree)
    {
        foreach (var mr in AstWalk.Collect<MemberReferenceExpression>(tree))
        {
            if (mr.Parent is null || mr.MemberName != "value") continue;
            var recv = UnwrapParens(mr.Target);
            if (!IsRuntimeTypeHandleExpr(mr, recv)) continue;

            if (mr.Parent is AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: var lhs, Right: var rhs } assign
                && ReferenceEquals(UnwrapParens(lhs), mr))
            {
                var rthRef = new TypeReferenceExpression(new MemberType(new MemberType(new SimpleType("global"), "System") { IsDoubleColon = true }, "RuntimeTypeHandle"));
                var fromIntPtr = new InvocationExpression(new MemberReferenceExpression(rthRef, "FromIntPtr"), rhs.Detach());
                assign.ReplaceWith(new AssignmentExpression(recv.Detach(), fromIntPtr));
            }
            else if (mr.Parent is not DirectionExpression)
            {
                var rthRef = new TypeReferenceExpression(new MemberType(new MemberType(new SimpleType("global"), "System") { IsDoubleColon = true }, "RuntimeTypeHandle"));
                mr.ReplaceWith(new InvocationExpression(new MemberReferenceExpression(rthRef, "ToIntPtr"), recv.Detach()));
            }
        }

        static bool IsRuntimeTypeHandleExpr(AstNode context, Expression recv)
        {
            var resolved = recv.Annotation<ResolveResult>()?.Type ?? recv.Annotation<LocalResolveResult>()?.Type;
            if (resolved is not null && resolved.Kind != TypeKind.Unknown)
                return resolved.FullName == "System.RuntimeTypeHandle";
            if (recv is not IdentifierExpression id) return false;
            for (AstNode? n = context; n is not null; n = n.Parent)
            {
                switch (n)
                {
                    case BlockStatement b:
                        foreach (var vds in b.Statements.OfType<VariableDeclarationStatement>())
                            if (vds.Variables.Any(v => v.Name == id.Identifier))
                                return IsRthAstType(vds.Type);
                        break;
                    case MethodDeclaration m:
                        foreach (var p in m.Parameters)
                            if (p.Name == id.Identifier) return IsRthAstType(p.Type);
                        return false;
                    case ConstructorDeclaration c:
                        foreach (var p in c.Parameters)
                            if (p.Name == id.Identifier) return IsRthAstType(p.Type);
                        return false;
                }
            }
            return false;
        }

        static bool IsRthAstType(AstType t) =>
            t is SimpleType { Identifier: "RuntimeTypeHandle" } or MemberType { MemberName: "RuntimeTypeHandle" };
    }

    /// <summary>
    /// Evaluates constant integer arithmetic under C#'s compile-time overflow rules and wraps expressions that throw
    /// <see cref="OverflowException"/> in <c>unchecked(...)</c> (preventing CS0220).
    /// </summary>
    private static void WrapConstantOverflowInUnchecked(SyntaxTree tree)
    {
        foreach (var bin in AstWalk.Collect<BinaryOperatorExpression>(tree))
        {
            if (bin.Parent is null || IsInsideExplicitCheckedContext(bin)) continue;
            if (bin.Operator is not (BinaryOperatorType.Add or BinaryOperatorType.Subtract or BinaryOperatorType.Multiply
                or BinaryOperatorType.Divide or BinaryOperatorType.Modulus or BinaryOperatorType.ShiftLeft or BinaryOperatorType.ShiftRight))
                continue;
            if (TryEvalCheckedConst(bin, out _, out var overflowed) && overflowed)
                bin.ReplaceWith(new UncheckedExpression((Expression)bin.Clone()));
        }

        foreach (var un in AstWalk.Collect<UnaryOperatorExpression>(tree))
        {
            if (un.Parent is null || IsInsideExplicitCheckedContext(un)) continue;
            if (un.Operator != UnaryOperatorType.Minus) continue;
            if (TryEvalCheckedConst(un, out _, out var overflowed) && overflowed)
                un.ReplaceWith(new UncheckedExpression((Expression)un.Clone()));
        }

        foreach (var cast in AstWalk.Collect<CastExpression>(tree))
        {
            if (cast.Parent is null || IsInsideExplicitCheckedContext(cast)) continue;
            if (cast.Type is not (SimpleType or MemberType)) continue;
            if (TryEvalCheckedConst(cast.Expression, out var cval, out var overflowed)
                && (overflowed
                    || (cval is long lv && (lv < int.MinValue || lv > int.MaxValue))
                    || (cval is ulong uv && uv > uint.MaxValue)))
            {
                cast.ReplaceWith(new UncheckedExpression((Expression)cast.Clone()));
            }
        }

        static bool IsInsideExplicitCheckedContext(AstNode node)
        {
            for (var p = node.Parent; p is not null; p = p.Parent)
                if (p is UncheckedExpression or CheckedExpression or UncheckedStatement or CheckedStatement)
                    return true;
            return false;
        }

        static bool TryEvalCheckedConst(Expression expr, out object? value, out bool overflowed)
        {
            value = null;
            overflowed = false;
            expr = UnwrapParens(expr);
            switch (expr)
            {
                case PrimitiveExpression { Value: int or uint or long or ulong } pe:
                    value = pe.Value;
                    return true;
                case UnaryOperatorExpression { Operator: UnaryOperatorType.Minus } ue:
                {
                    if (!TryEvalCheckedConst(ue.Expression, out var inner, out overflowed)) return false;
                    if (overflowed) return true;
                    try
                    {
                        checked
                        {
                            value = inner switch
                            {
                                int i => -i,
                                long l => -l,
                                uint u => -(long)u,
                                _ => null,
                            };
                        }
                        return value is not null;
                    }
                    catch (OverflowException) { overflowed = true; return true; }
                }
                case UnaryOperatorExpression { Operator: UnaryOperatorType.Plus } ue:
                    return TryEvalCheckedConst(ue.Expression, out value, out overflowed);
                case BinaryOperatorExpression be:
                {
                    if (!TryEvalCheckedConst(be.Left, out var l, out var lo)
                        || !TryEvalCheckedConst(be.Right, out var r, out var ro))
                        return false;
                    if (lo || ro) { overflowed = true; return true; }
                    if (l is long || r is long)
                    {
                        if (l is ulong || r is ulong) return false;
                        long lv = Convert.ToInt64(l), rv = Convert.ToInt64(r);
                        try
                        {
                            checked
                            {
                                value = be.Operator switch
                                {
                                    BinaryOperatorType.Add => lv + rv,
                                    BinaryOperatorType.Subtract => lv - rv,
                                    BinaryOperatorType.Multiply => lv * rv,
                                    BinaryOperatorType.Divide => rv == 0 ? throw new OverflowException() : lv / rv,
                                    BinaryOperatorType.Modulus => rv == 0 ? throw new OverflowException() : lv % rv,
                                    BinaryOperatorType.ShiftLeft => lv << (int)rv,
                                    BinaryOperatorType.ShiftRight => lv >> (int)rv,
                                    _ => throw new NotSupportedException(),
                                };
                            }
                            return true;
                        }
                        catch (OverflowException) { overflowed = true; return true; }
                        catch (NotSupportedException) { return false; }
                    }
                    if (l is int li && r is int ri)
                    {
                        try
                        {
                            checked
                            {
                                value = be.Operator switch
                                {
                                    BinaryOperatorType.Add => li + ri,
                                    BinaryOperatorType.Subtract => li - ri,
                                    BinaryOperatorType.Multiply => li * ri,
                                    BinaryOperatorType.Divide => ri == 0 ? throw new OverflowException() : li / ri,
                                    BinaryOperatorType.Modulus => ri == 0 ? throw new OverflowException() : li % ri,
                                    BinaryOperatorType.ShiftLeft => li << ri,
                                    BinaryOperatorType.ShiftRight => li >> ri,
                                    _ => throw new NotSupportedException(),
                                };
                            }
                            return true;
                        }
                        catch (OverflowException) { overflowed = true; return true; }
                        catch (NotSupportedException) { return false; }
                    }
                    return false;
                }
                default:
                    return false;
            }
        }
    }

    /// <summary>
    /// <c>((Owner._Move_d__12)(object)this).__m__Finally1()</c>: the lifted <c>finally</c> body calls the compiler's cleanup
    /// method through a state-machine type, which is never emitted (CS0426). Those methods only release the enumerator
    /// temporaries the coroutine reconstruction already hoisted, so the leftover call is dropped.
    /// </summary>
    internal static void DropHiddenStateMachineCalls(SyntaxTree tree)
    {
        foreach (var stmt in AstWalk.Collect<ExpressionStatement>(tree))
        {
            if (stmt.Parent is null) continue;
            if (stmt.Expression is not InvocationExpression { Target: MemberReferenceExpression { MemberName: var name } target }) continue;
            if (!name.StartsWith("__m__Finally", StringComparison.Ordinal)) continue;
            if (UnwrapParens(target.Target) is not CastExpression cast) continue;
            var typeName = cast.Type is MemberType mt ? mt.MemberName : cast.Type is SimpleType st ? st.Identifier : null;
            if (typeName is null || !IsStateMachineTypeName(typeName)) continue;
            stmt.Remove();
        }
    }

    /// <summary>A compiler-generated state-machine type name (<c>&lt;Move&gt;d__12</c> as the lift spells it).</summary>
    private static bool IsStateMachineTypeName(string name)
    {
        var marker = name.IndexOf("_d__", StringComparison.Ordinal);
        return marker > 0 && marker + 4 < name.Length && name[(marker + 4)..].All(char.IsAsciiDigit);
    }

    /// <summary>An iterator factory's result type: the enumerator/enumerable interface it returns or the
    /// compiler-generated state-machine type it materialises.</summary>
    private static bool IsIteratorFactoryType(IType? type)
    {
        if (type is null) return false;
        var def = type.GetDefinition() ?? type;
        return def.Name is "IEnumerator" or "IEnumerable"
            || IsStateMachineTypeName(def.Name)
            || def.FullName is "System.Collections.IEnumerator" or "System.Collections.IEnumerable";
    }

    /// <summary>
    /// A reinterpretation written as a pointer only to be dereferenced — <c>ref *(Vector3*)Reinterpret&lt;Vector3&gt;(x)</c> —
    /// dropped the address it started from: the value itself is reinterpreted, and a value cannot be cast to a pointer.
    /// The reference form is the same operation, and is what the dereference wanted.
    /// </summary>
    private static void RetargetValuePointerCasts(SyntaxTree tree)
    {
        foreach (var cast in AstWalk.Collect<CastExpression>(tree))
        {
            if (cast.Parent is null) continue;
            if (cast.Type is not ComposedType { PointerRank: > 0, BaseType: not PrimitiveType { Keyword: "void" } } pointer) continue;
            var operand = UnwrapParens(cast.Expression);
            if (operand is PrimitiveExpression { Value: float or double } fpLit)
            {
                var isZero = fpLit.Value is float fv ? fv == 0f : fpLit.Value is double dv && dv == 0d;
                cast.Expression = isZero
                    ? new PrimitiveExpression(0)
                    : NativeIntrinsicsAst.Reinterpret(new SimpleType("nint"), fpLit.Detach());
                continue;
            }
            var opType = operand.Annotation<ResolveResult>()?.Type ?? operand.Annotation<LocalResolveResult>()?.Type;
            if (opType is not null && (opType.IsKnownType(KnownTypeCode.Single) || opType.IsKnownType(KnownTypeCode.Double)))
            {
                cast.Expression = NativeIntrinsicsAst.Reinterpret(new SimpleType("nint"), operand.Detach());
                continue;
            }
            if (pointer.PointerRank != 1) continue;
            if (operand is UnaryOperatorExpression { Operator: UnaryOperatorType.AddressOf, Expression: var rawAddr })
            {
                var addrInner = UnwrapParens(rawAddr);
                if (addrInner is MemberReferenceExpression or IndexerExpression
                    && (addrInner is MemberReferenceExpression mrAddr ? mrAddr.Target : ((IndexerExpression)addrInner).Target)
                        .Annotation<ResolveResult>()?.Type is not PointerType)
                {
                    AstNode castAnchor = cast;
                    while (castAnchor.Parent is ParenthesizedExpression) castAnchor = castAnchor.Parent;
                    if (castAnchor.Parent is PointerReferenceExpression pre && pre.Target == castAnchor)
                    {
                        var asRef = NativeIntrinsicsAst.AsRef(pointer.BaseType.Clone(), addrInner.Detach());
                        pre.ReplaceWith(new MemberReferenceExpression(asRef, pre.MemberName, pre.TypeArguments.Select(t => (AstType)t.Clone()).ToArray()));
                    }
                    else if (castAnchor.Parent is UnaryOperatorExpression { Operator: UnaryOperatorType.Dereference } deref)
                    {
                        deref.ReplaceWith(NativeIntrinsicsAst.Reinterpret(pointer.BaseType.Clone(), addrInner.Detach()));
                    }
                    else if (castAnchor.Parent is CastExpression { Type: PrimitiveType { Keyword: "object" } } objectCast
                        && (objectCast.Parent is MemberReferenceExpression or CastExpression))
                    {
                        // (T)(object)(&field).Member: the object cast of a managed pointer cannot
                        // bind (CS0030). AsRef<T>(field) supplies the managed reference the outer
                        // cast and member access need; the (object) wrapper is dropped.
                        var asRef = NativeIntrinsicsAst.AsRef(pointer.BaseType.Clone(), addrInner.Detach());
                        objectCast.ReplaceWith(asRef);
                    }
                    else
                    {
                        cast.ReplaceWith(NativeIntrinsicsAst.AsPointer(pointer.BaseType.Clone(), addrInner.Detach()));
                    }
                }
                continue;
            }
            if (operand is not InvocationExpression inv)
            {
                var member = cast.Parent is ParenthesizedExpression paren ? paren.Parent : cast.Parent;
                if (operand is IdentifierExpression or ThisReferenceExpression
                    && operand.Annotation<ResolveResult>()?.Type.IsReferenceType == true
                    && member is PointerReferenceExpression { MemberName: "Dispose", Parent: InvocationExpression { Arguments.Count: 0 } dispose }
                    && dispose.Parent is ExpressionStatement statement
                    && dispose.Annotation<InvocationResolveResult>()?.Member is IMethod method
                    && method.DeclaringType.Name == "Enumerator"
                    && method.DeclaringType.DeclaringType?.FullName == "System.Collections.Generic.List")
                {
                    // The framework's List<T>.Enumerator.Dispose is empty. A folded call can inherit
                    // a stale reference register as this, which cannot address an enumerator.
                    statement.Remove();
                    continue;
                }
                if (operand is ThisReferenceExpression
                    || (operand.Annotation<ResolveResult>()?.Type ?? operand.Annotation<LocalResolveResult>()?.Type)
                        is { IsReferenceType: true, Kind: not (TypeKind.Pointer or TypeKind.ByReference) })
                {
                    AstNode castAnchor = cast;
                    while (castAnchor.Parent is ParenthesizedExpression) castAnchor = castAnchor.Parent;
                    if (castAnchor.Parent is PointerReferenceExpression pre && pre.Target == castAnchor)
                    {
                        var asRef = NativeIntrinsicsAst.AsRef(pointer.BaseType.Clone(), operand.Detach());
                        pre.ReplaceWith(new MemberReferenceExpression(asRef, pre.MemberName, pre.TypeArguments.Select(t => (AstType)t.Clone()).ToArray()));
                    }
                    else if (castAnchor.Parent is UnaryOperatorExpression { Operator: UnaryOperatorType.Dereference } deref)
                    {
                        var isLValue = deref.Parent is DirectionExpression
                            || (deref.Parent is AssignmentExpression ae && ae.Left == deref);
                        deref.ReplaceWith(isLValue
                            ? NativeIntrinsicsAst.AsRef(pointer.BaseType.Clone(), operand.Detach())
                            : NativeIntrinsicsAst.Reinterpret(pointer.BaseType.Clone(), operand.Detach()));
                    }
                    else
                    {
                        cast.ReplaceWith(NativeIntrinsicsAst.AsPointer(pointer.BaseType.Clone(), operand.Detach()));
                    }
                }
                continue;
            }
            if (inv.Target is not MemberReferenceExpression { MemberName: "Reinterpret" } mr) continue;
            // (T*)Reinterpret<U>(x): the address of the reinterpreted value, not a cast of it. The pointer form keeps the
            // dereference that follows valid, including when the result is handed back by reference.
            var repl = new InvocationExpression(
                NativeIntrinsicsAst.AsPointerReference(pointer.BaseType.Clone()),
                inv.Arguments.Select(a => a.Detach()));
            if (inv.Annotation<ResolveResult>() is { } rr) repl.AddAnnotation(rr);
            cast.ReplaceWith(repl);
        }

        // The same folded call, printed as a plain member reference on a stale register's variable
        // instead of through a pointer cast: `(list).Dispose();`. Empty method bodies fold to one
        // address in native code, so the lifter resolves such a call to whichever empty spec shares
        // the address; the receiver variable is typed as the collection, which has no Dispose member,
        // so the printed call cannot bind (CS1061). Drop it only in that guaranteed-unbindable shape:
        // a zero-argument Dispose invocation whose receiver's resolved type declares no Dispose.
        foreach (var stmt in AstWalk.Collect<ExpressionStatement>(tree))
        {
            if (stmt.Expression is not InvocationExpression { Arguments.Count: 0 } dispose) continue;
            if (dispose.Target is not MemberReferenceExpression { MemberName: "Dispose", TypeArguments.Count: 0 } memberRef) continue;
            var receiver = UnwrapParens(memberRef.Target);
            var receiverType = receiver.Annotation<ResolveResult>()?.Type;
            if (receiverType is null || receiverType.Kind is TypeKind.TypeParameter or TypeKind.Pointer or TypeKind.ByReference) continue;
            if (receiverType.GetMembers().Any(m => m.Name == "Dispose" && !m.IsStatic)) continue;
            stmt.Remove();
        }

        // NativeIntrinsics.Reinterpret<T>(x).field = v: the store was made into the reinterpreted object, so the same
        // reference form is what carries it.
        foreach (var assign in AstWalk.Collect<AssignmentExpression>(tree))
        {
            if (assign.Parent is null) continue;
            var root = assign.Left;
            while (root is MemberReferenceExpression mr) root = mr.Target;
            if (root is not InvocationExpression inv) continue;
            if (inv.Target is not MemberReferenceExpression { MemberName: "Reinterpret", TypeArguments.Count: 1 } m) continue;
            if (ReferenceEquals(assign.Left, inv)) continue;
            if (m.Clone() is not MemberReferenceExpression target) continue;
            target.MemberName = "AsRef";
            inv.ReplaceWith(new InvocationExpression(target, inv.Arguments.Select(a => a.Detach())));
        }
    }

    /// <summary>
    /// A <c>ref</c>/<c>in</c> argument whose resolved overload takes the parameter by value (CS1615): the
    /// lifter resolved the call to a by-ref instantiation variant of shared generic code, but the printed
    /// source binds the by-value overload. Passing the variable by value is the source the native code was
    /// compiled from, so the direction wrapper is dropped.
    /// </summary>
    internal static void UnwrapRefArgumentsToValueParameters(SyntaxTree tree, ICompilation? compilation = null)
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
            if (!inv.Arguments.Any(arg => arg is DirectionExpression { FieldDirection: FieldDirection.Ref or FieldDirection.In }))
                continue;
            var method = (inv.Target.Annotation<MemberResolveResult>()?.Member ?? inv.Target.GetSymbol()) as IMethod
                ?? ResolveMethodFallback(inv, compilation, enclosingNs, usings);
            if (method is null) continue;
            if (method.Parameters.Count != inv.Arguments.Count) continue;
            for (var i = 0; i < inv.Arguments.Count; i++)
            {
                if (inv.Arguments.ElementAt(i) is not DirectionExpression dir) continue;
                if (dir.FieldDirection is not (FieldDirection.Ref or FieldDirection.In)) continue;
                if (method.Parameters[i].Type.Kind != TypeKind.ByReference)
                {
                    dir.ReplaceWith(dir.Expression.Detach());
                    continue;
                }
                // The IL operand resolved to a by-ref instantiation variant of shared generic code whose
                // constraints the actual type arguments violate (e.g. Value: struct instantiated with a
                // class), while a by-value overload of the same shape exists: source-level overload
                // resolution at the printed call binds the by-value overload, so the ref wrapper is
                // CS1615 there. Unwrap only when the resolved variant's own constraints are violated.
                if (!ConstraintsViolated(method, inv)) continue;
                var byValueSibling = method.DeclaringTypeDefinition?.Methods.Any(other =>
                    !ReferenceEquals(other, method) && other.Name == method.Name
                    && other.Parameters.Count == method.Parameters.Count
                    && other.Parameters[i].Type.Kind != TypeKind.ByReference) == true;
                if (!byValueSibling) continue;
                dir.ReplaceWith(dir.Expression.Detach());
            }
        }
    }

    /// <summary>
    /// An argument whose static type the erased shared generic code left as <c>object</c> (or an integral type
    /// the source spelled differently) bound to a typed parameter does not convert (CS1503). The native move
    /// carried the same bits, so cast to the parameter's element type; a <c>default(object)</c> becomes that
    /// type's default. Only the erased-object and integral-to-integral shapes are repaired.
    /// </summary>
    private static List<string> LeafTypes(ITypeDefinition def)
    {
        var leaves = new List<string>();
        void Expand(IType t, HashSet<string> seen)
        {
            var d = t.GetDefinition();
            if (d is null || !seen.Add(d.FullName)) { leaves.Add(t.FullName); return; }
            var fields = d.Fields.Where(f => !f.IsStatic).ToList();
            if (fields.Count == 0) leaves.Add(t.FullName);
            foreach (var f in fields) Expand(f.ReturnType, seen);
            seen.Remove(d.FullName);
        }
        Expand(def, new HashSet<string>(StringComparer.Ordinal));
        return leaves;
    }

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

    /// <summary>
    /// A <c>ref</c>/<c>out</c>/<c>in</c> argument with an explicit direction keyword must be an assignable variable,
    /// but a lifted native fallback hands over a value (<c>ref NativeIntrinsics.Reinterpret&lt;T&gt;(this)</c>,
    /// <c>in new Vector3(...)</c>). Materialize it in a local so the callee still sees a reference; only for a call
    /// that is a statement of its own, where the local has a scope to live in.
    ///
    /// When the original expression denotes storage (a member, indexer or identifier),
    /// the temp is only used when the callee's writes can be copied back into that storage
    /// right after the enclosing statement; otherwise materialization is refused and the
    /// original by-ref expression stays visible instead of silently losing the writes.
    /// A plain value expression has no storage to lose, so its temp is the spill slot.
    /// An <c>in</c> argument cannot be written through, so a copy needs no copy-back.
    /// </summary>
    internal static void MaterializeRefArguments(SyntaxTree tree, bool materializeAllNonAssignable = false, ICompilation? compilation = null)
    {
        var dirs = new List<DirectionExpression>();
        AstWalk.Collect(tree, static (DirectionExpression d) => d.FieldDirection is FieldDirection.Ref or FieldDirection.Out or FieldDirection.In, dirs);
        if (dirs.Count == 0) return;
        var used = new HashSet<string>(StringComparer.Ordinal);
        AstWalk.ForEachNode(tree, n =>
        {
            if (n is IdentifierExpression id) used.Add(id.Identifier);
        });
        var seq = 0;
        for (var i = dirs.Count - 1; i >= 0; i--)
        {
            var dir = dirs[i];
            if (dir.Parent is null) continue;
            while (dir.Expression is DirectionExpression nested && nested.FieldDirection == dir.FieldDirection
                && nested.Expression is { } nestedExpression)
                dir.Expression = nestedExpression.Detach();
            Expression? host = dir.Parent switch
            {
                InvocationExpression inv => inv,
                NamedArgumentExpression nae when nae.Parent is InvocationExpression ninv => ninv,
                NamedArgumentExpression nae when nae.Parent is ObjectCreateExpression noce => noce,
                ObjectCreateExpression oce => oce,
                _ => null,
            };
            if (host is null)
            {
                if (dir.FieldDirection == FieldDirection.In && !IsAssignableVariable(dir.Expression))
                    dir.ReplaceWith(dir.Expression.Detach());
                continue;
            }
            // A member/indexer chain rooted at a readonly variable (`in` parameter, foreach iteration
            // variable, using resource, or `ref readonly` local) is not assignable by ref (CS8329/CS8330),
            // and a copy-back assignment into it would not bind either, so a writable by-ref
            // argument rooted there is left visible rather than copied into a temp whose
            // writes would be lost.
            var readonlyRef = dir.FieldDirection is FieldDirection.Ref or FieldDirection.Out
                && IsReadonlyRooted(dir.Expression, compilation);
            if (!readonlyRef && IsAssignableVariable(dir.Expression)) continue;
            var storageCopyBack = dir.FieldDirection is FieldDirection.Ref or FieldDirection.Out
                && IsStorageExpression(dir.Expression);
            if (storageCopyBack && (readonlyRef || !CanCopyBackTo(dir.Expression))) continue;
            // A call that is not the whole statement is reached through a condition or a nested expression; the temp
            // still has to be declared before the innermost statement inside a block that contains the call
            // (`else if (F(ref 0f))`: the declaration goes in front of the whole `if`, not of its `else` branch).
            // Only a literal is taken there: any other by-ref value is a reinterpret the later by-ref passes rewrite.
            var statement = FindOwnScopeStatement(host, out var expressionLambda);
            var wholeStatement = statement is ExpressionStatement es && es.Expression == host;
            // Copy-back lands after the enclosing statement, so it is only exact when the
            // call is that whole statement: nested in a larger expression, a later read in
            // the same expression would still see the pre-call value, and in a condition or
            // return there is no point after the call that always runs before the value is
            // observed. Refuse those instead of losing or delaying the write.
            if (storageCopyBack && !wholeStatement) continue;
            if (!wholeStatement && dir.Expression is not PrimitiveExpression && !readonlyRef
                && !(materializeAllNonAssignable && dir.FieldDirection is FieldDirection.Ref or FieldDirection.Out && dir.Expression is not NullReferenceExpression))
            {
                // An `in` parameter accepts a plain expression (the compiler makes its own
                // temporary), so where no hoisted local can be declared the wrapper is dropped.
                if (dir.FieldDirection == FieldDirection.In) dir.ReplaceWith(dir.Expression.Detach());
                continue;
            }

            if (statement is null && expressionLambda is not null
                && !ConditionTools.UnderShortCircuit(host, expressionLambda.Body)
                && TryExpandExpressionLambdaToBlock(expressionLambda))
                statement = host.GetParent<Statement>();

            while (statement is not null && statement.Parent is not BlockStatement)
                statement = statement.Parent as Statement;
            if (statement is null || statement.Parent is not BlockStatement block)
            {
                if (dir.FieldDirection == FieldDirection.In) dir.ReplaceWith(dir.Expression.Detach());
                continue;
            }
            var copyBackTarget = storageCopyBack
                ? (Expression)UnwrapParens(dir.Expression).Clone()
                : null;
            var tempName = Materialize(block, statement, dir, used, ref seq, compilation);
            if (copyBackTarget is not null)
                block.Statements.InsertAfter(statement, new ExpressionStatement(
                    new AssignmentExpression(copyBackTarget, new IdentifierExpression(tempName))));
        }
    }

    /// <summary>True when the expression denotes storage a callee could write through a
    /// by-ref parameter, as opposed to a plain value with no home to write back to.</summary>
    private static bool IsStorageExpression(Expression e) => UnwrapParens(e) is
        IdentifierExpression or MemberReferenceExpression or IndexerExpression or ThisReferenceExpression;

    /// <summary>True when a copy-back assignment into this storage can be emitted: the
    /// target is assignable as far as its annotations prove, and re-evaluating its
    /// receiver/index parts for the assignment repeats no call or other side effect.</summary>
    private static bool CanCopyBackTo(Expression e) => UnwrapParens(e) switch
    {
        IdentifierExpression id => IsWritableMember(
            id.Annotation<MemberResolveResult>()?.Member ?? id.GetSymbol() as IMember),
        MemberReferenceExpression mr => IsWritableMember(
                mr.Annotation<MemberResolveResult>()?.Member ?? mr.GetSymbol() as IMember)
            && IsRepeatableTargetPart(mr.Target),
        IndexerExpression ix => IsWritableMember(
                ix.Annotation<MemberResolveResult>()?.Member ?? ix.GetSymbol() as IMember)
            && IsRepeatableTargetPart(ix.Target)
            && ix.Arguments.All(IsRepeatableTargetPart),
        _ => false,
    };

    private static bool IsWritableMember(IMember? member) => member switch
    {
        null => true,
        IProperty property => property.Setter is not null
            || property.ReturnType.Kind == TypeKind.ByReference,
        IField field => !field.IsReadOnly && !field.IsConst,
        _ => false,
    };

    private static bool IsRepeatableTargetPart(Expression e) => UnwrapParens(e) switch
    {
        IdentifierExpression or ThisReferenceExpression or BaseReferenceExpression
            or TypeReferenceExpression or PrimitiveExpression or NullReferenceExpression => true,
        MemberReferenceExpression mr => IsRepeatableTargetPart(mr.Target),
        IndexerExpression ix => IsRepeatableTargetPart(ix.Target)
            && ix.Arguments.All(IsRepeatableTargetPart),
        CastExpression cast => IsRepeatableTargetPart(cast.Expression),
        BinaryOperatorExpression bin => IsRepeatableTargetPart(bin.Left)
            && IsRepeatableTargetPart(bin.Right),
        UnaryOperatorExpression unary => IsRepeatableTargetPart(unary.Expression),
        _ => false,
    };

    /// <summary>Bitwise-not on a floating-point operand (CS0023): native code negates the bit pattern held in the
    /// register, so reinterpret the bits as the same-width integer before negating.</summary>
    /// <summary>
    /// An iterator factory whose arguments the lifter routed into state-machine field stores —
    /// <c>x = recv.Factory(); … x.triggerHash = h;</c> — does not bind (CS7036). When every factory
    /// parameter is stored into the result before any other use, fold the stores back into the call.
    /// </summary>
    private static void FoldIteratorFactoryStores(SyntaxTree tree)
    {
        foreach (var block in AstWalk.Collect<BlockStatement>(tree))
        {
            var stmts = block.Statements.ToList();
            for (var i = 0; i < stmts.Count; i++)
            {
                if (stmts[i].Parent is null) continue;
                InvocationExpression? inv;
                string? targetKey;
                VariableDeclarationStatement? declStmt = null;
                if (stmts[i] is ExpressionStatement { Expression: AssignmentExpression { Right: InvocationExpression e1 } a1 }
                    && a1.Left is IdentifierExpression or MemberReferenceExpression)
                {
                    inv = e1;
                    targetKey = a1.Left.ToString();
                }
                else if (stmts[i] is VariableDeclarationStatement { Variables.Count: 1 } vds
                    && vds.Variables.Single().Initializer is InvocationExpression e2)
                {
                    inv = e2;
                    targetKey = vds.Variables.Single().Name;
                    declStmt = vds;
                }
                else continue;
                var annotated = (inv.Annotation<InvocationResolveResult>()?.Member
                    ?? inv.Target.Annotation<MemberResolveResult>()?.Member
                    ?? inv.Target.GetSymbol()) as IMethod;
                var candidates = annotated is not null ? [annotated] : ReceiverTypeCandidates(inv);
                if (candidates.Count == 0) continue;
                // Only an iterator factory has parameter-named state-machine fields to receive the
                // arguments the lifter left out of the call. An ordinary factory returning a user
                // type with a same-named member (`var s = Map.GetSetting(id); s.id = id;`) is not
                // this shape: folding there duplicates the argument and drops the real store.
                var resultType = inv.Annotation<ResolveResult>()?.Type;
                var declTypeName = declStmt?.Type switch
                {
                    SimpleType dst => dst.Identifier,
                    MemberType dmt => dmt.MemberName,
                    _ => null,
                };
                var iteratorCandidates = candidates.Where(m => IsIteratorFactoryType(m.ReturnType)).ToList();
                var declIsIterator = declTypeName is "IEnumerator" or "IEnumerable"
                    || (declTypeName is not null && IsStateMachineTypeName(declTypeName));
                if (iteratorCandidates.Count == 0 && !IsIteratorFactoryType(resultType) && !declIsIterator)
                    continue;
                if (iteratorCandidates.Count > 0) candidates = iteratorCandidates;
                if (declStmt is not null)
                {
                    // A factory result declared with the state machine's own type does not convert
                    // from the factory's IEnumerator return (CS0266); spell the declared type as
                    // the factory's return type.
                    var ret = candidates[0].ReturnType;
                    var declType = declStmt.Type.Annotation<TypeResolveResult>()?.Type;
                    var isMachineType = declType?.GetDefinition() is { } def
                        && def.DeclaringTypeDefinition is not null
                        && def.DeclaringTypeDefinition.Equals(candidates[0].DeclaringTypeDefinition)
                        && !def.Equals(ret.GetDefinition());
                    if (!isMachineType && declType is null && declStmt.Type.ToString().Contains("_d__"))
                        isMachineType = true;
                    if (isMachineType && ret is not null && !ret.Equals(declType))
                        declStmt.Type = new TypeSystemAstBuilder().ConvertType(ret);
                }
                var paramNames = candidates.SelectMany(m => m.Parameters.Select(p => p.Name)).Distinct().ToList();
                if (paramNames.Count == 0) continue;
                var stores = new Dictionary<string, ExpressionStatement>();
                var argExprs = new Dictionary<string, Expression>();
                var complete = true;
                for (var j = i + 1; j < stmts.Count && stores.Count < paramNames.Count; j++)
                {
                    var s = stmts[j];
                    if (IsNativeHousekeepingStatement(s)) continue;
                    if (s is ExpressionStatement { Expression: AssignmentExpression storeAssign }
                        && storeAssign.Left is MemberReferenceExpression { Target: { } storeTarget, MemberName: var fname }
                        && storeTarget.ToString() == targetKey && paramNames.Contains(fname)
                        && storeAssign.Operator == AssignmentOperatorType.Assign
                        && !stores.ContainsKey(fname))
                    {
                        stores[fname] = (ExpressionStatement)s;
                        argExprs[fname] = storeAssign.Right;
                        continue;
                    }
                    if (AstWalk.HasAny(s, n => n is IdentifierExpression id && id.Identifier == targetKey
                            || n is MemberReferenceExpression mr && mr.Target.ToString() == targetKey))
                    {
                        complete = false;
                        break;
                    }
                }
                var method = candidates.FirstOrDefault(m =>
                    m.Parameters.Count == stores.Count && m.Parameters.All(p => stores.ContainsKey(p.Name)));
                if (!complete || method is null) continue;
                paramNames = method.Parameters.Select(p => p.Name).ToList();
                foreach (var p in paramNames)
                    inv.Arguments.Add(argExprs[p].Detach());
                foreach (var s in stores.Values) s.Remove();
            }
        }
    }

    /// <summary>A <c>(T)null</c> cast to a type parameter does not convert when T may be a non-nullable
    /// value type (CS0037); the native default-initialised slot is <c>default(T)</c>.</summary>
    private static void FixNullCastToStructTypeParameter(SyntaxTree tree)
    {
        foreach (var cast in AstWalk.Collect<CastExpression>(tree))
        {
            if (UnwrapParens(cast.Expression) is not NullReferenceExpression) continue;
            if (cast.Type.Annotation<TypeResolveResult>()?.Type is ITypeParameter tp
                && tp.GetDefinition() is { } def)
            {
                cast.ReplaceWith(new DefaultValueExpression(new TypeSystemAstBuilder().ConvertType(def)));
                continue;
            }
            if (cast.Type is SimpleType { TypeArguments.Count: 0 } simple)
            {
                var paramNames = cast.Ancestors.OfType<TypeDeclaration>()
                    .SelectMany(td => td.TypeParameters.Select(tp2 => tp2.Name))
                    .Concat(cast.Ancestors.OfType<MethodDeclaration>()
                        .SelectMany(md => md.TypeParameters.Select(tp2 => tp2.Name)));
                if (paramNames.Contains(simple.Identifier))
                    cast.ReplaceWith(new DefaultValueExpression(simple.Clone()));
            }
        }
    }

    /// <summary>A cast to a type-parameter name no enclosing declaration declares (CS0246) — the shared
    /// generic body's open parameter leaking into a closed instantiation. In an assignment the field's own
    /// type is the cast the native store performed.</summary>
    internal static void RetargetUnboundParameterCasts(SyntaxTree tree, ICompilation? compilation = null)
    {
        var enclosingNs = AstWalk.Collect<NamespaceDeclaration>(tree).FirstOrDefault()?.Name ?? "";
        foreach (var assign in AstWalk.Collect<AssignmentExpression>(tree))
        {
            if (assign.Operator != AssignmentOperatorType.Assign) continue;
            if (UnwrapParens(assign.Right) is not CastExpression cast) continue;
            if (cast.Type is not SimpleType { TypeArguments.Count: 0 } simple) continue;
            var inScope = cast.Ancestors.OfType<TypeDeclaration>()
                .SelectMany(td => td.TypeParameters.Select(tp => tp.Name))
                .Concat(cast.Ancestors.OfType<MethodDeclaration>()
                    .SelectMany(md => md.TypeParameters.Select(tp => tp.Name)));
            if (inScope.Contains(simple.Identifier)) continue;
            // Only a leaked type parameter is retargeted: a cast whose type node resolves
            // to a real type (`(Action)delegate { … }` assigned to an object slot) is a
            // genuine conversion and must keep its cast type.
            var annotated = cast.Type.Annotation<TypeResolveResult>()?.Type;
            if (annotated is { Kind: not (TypeKind.Unknown or TypeKind.TypeParameter) }) continue;
            if (annotated is null or { Kind: TypeKind.Unknown }
                && TypeFromPrinted(simple, compilation, enclosingNs) is { Kind: not (TypeKind.Unknown or TypeKind.TypeParameter) })
                continue;
            // The field's instantiated type comes from the receiver's own generic arguments:
            // `(pair2)._Second = (U)0` inside Scheduler<Client> stores into Pair<Event, int>.U.
            IType? leftType = null;
            if (UnwrapParens(assign.Left) is MemberReferenceExpression leftMember)
            {
                var recvExpr = UnwrapParens(leftMember.Target);
                var recvType = recvExpr.Annotation<ResolveResult>()?.Type
                    ?? recvExpr.Annotation<LocalResolveResult>()?.Type;
                leftType = recvType?.GetMembers(m => m.Name == leftMember.MemberName).OfType<IField>().FirstOrDefault()?.ReturnType
                    ?? recvType?.GetMembers(m => m.Name == leftMember.MemberName).OfType<IProperty>().FirstOrDefault()?.ReturnType;
            }
            leftType ??= UnwrapParens(assign.Left).Annotation<ResolveResult>()?.Type;
            if (leftType is ByReferenceType brLeft) leftType = brLeft.ElementType;
            if (leftType is not null && leftType.Kind != TypeKind.TypeParameter)
                cast.Type = new TypeSystemAstBuilder().ConvertType(leftType);
        }
    }

    /// <summary>Pointer arithmetic spelled on the pointer's static type — <c>0 - inStr</c> over a char array
    /// (CS0019). Native code computes on the address bits, so reinterpret both sides as long.</summary>
    private static void RepairPointerSubtraction(SyntaxTree tree)
    {
        foreach (var b in AstWalk.Collect<BinaryOperatorExpression>(tree))
        {
            if (b.Operator is not (BinaryOperatorType.Subtract or BinaryOperatorType.Add)) continue;
            var leftType = UnwrapParens(b.Left).Annotation<ResolveResult>()?.Type;
            var rightType = UnwrapParens(b.Right).Annotation<ResolveResult>()?.Type;
            if (!((IsPointerLike(leftType) && IsIntegralType(leftType) == false && IsIntegralType(rightType))
                || (IsIntegralType(leftType) && IsPointerLike(rightType))))
                continue;
            Expression ReinterpretLong(Expression e) =>
                NativeIntrinsicsAst.Reinterpret(new PrimitiveType("long"), UnwrapParens(e).Clone());
            b.Left.ReplaceWith(ReinterpretLong(b.Left));
            b.Right.ReplaceWith(ReinterpretLong(b.Right));
        }

        static bool IsPointerLike(IType? t) => t is not null
            && t.Kind is TypeKind.Array or TypeKind.Pointer;
        static bool IsIntegralType(IType? t) => t is not null
            && (t.IsKnownType(KnownTypeCode.SByte) || t.IsKnownType(KnownTypeCode.Byte)
                || t.IsKnownType(KnownTypeCode.Int16) || t.IsKnownType(KnownTypeCode.UInt16)
                || t.IsKnownType(KnownTypeCode.Int32) || t.IsKnownType(KnownTypeCode.UInt32)
                || t.IsKnownType(KnownTypeCode.Int64) || t.IsKnownType(KnownTypeCode.UInt64)
                || t.IsKnownType(KnownTypeCode.Char));
    }

    /// <summary>An assignment whose right side's static type the erased shared code left as <c>object</c> (or an
    /// integral/float type the source spelled differently) does not convert to the left's type (CS0266).
    /// The native move carried the same bits, so cast to the left type.</summary>
    // A throw whose operand's proven type is not an exception type does not bind
    // (CS0029). The operand is preserved under a visible reinterpretation: inventing
    // an exception type or message, or dropping a getter's side effects, would
    // fabricate what was thrown. An operand of unknown type stays as written.
    private static void WrapThrowOperands(SyntaxTree tree)
    {
        foreach (var ts in AstWalk.Collect<ThrowStatement>(tree))
        {
            if (ts.Expression is null) continue;
            var operand = UnwrapParens(ts.Expression);
            var type = operand.Annotation<ResolveResult>()?.Type
                ?? operand.Annotation<LocalResolveResult>()?.Type
                ?? (operand as MemberReferenceExpression)?.GetSymbol() switch
                {
                    IField f => f.ReturnType,
                    IProperty p => p.ReturnType,
                    _ => null,
                };
            if (type is null) continue;
            if (type.FullName == "System.Exception"
                || type.GetAllBaseTypes().Any(bt => bt.FullName == "System.Exception"))
                continue;
            var exceptionType = new MemberType(new SimpleType("System"), "Exception");
            ts.Expression = NativeIntrinsicsAst.Reinterpret(exceptionType, ts.Expression.Detach());
        }
    }

    // `0L as Widget` / `(Widget)0L`: no reference conversion exists from a numeric
    // literal (CS0039), and `(int)null` does not bind either (CS0037). Both keep the
    // operand under a visible reinterpretation instead of being replaced with a
    // fabricated default. Identity and otherwise known-compatible casts (a string
    // literal cast to string, a boxed value cast to an interface it implements)
    // are genuine conversions and stay untouched.
    internal static void FixNumericReferenceCasts(SyntaxTree tree, ICompilation? compilation = null)
    {
        string? enclosingNs = null;
        var sites = new List<(AstNode Node, AstType Type, Expression Operand)>();
        var relational = new List<BinaryOperatorExpression>();
        AstWalk.ForEachNode(tree, n =>
        {
            switch (n)
            {
                case NamespaceDeclaration ns when enclosingNs is null:
                    enclosingNs = ns.Name ?? "";
                    break;
                case CastExpression cast:
                    sites.Add((cast, cast.Type, cast.Expression));
                    break;
                case AsExpression asexpr:
                    sites.Add((asexpr, asexpr.Type, asexpr.Expression));
                    break;
                case BinaryOperatorExpression bin when bin.Operator is BinaryOperatorType.LessThan or BinaryOperatorType.LessThanOrEqual
                    or BinaryOperatorType.GreaterThan or BinaryOperatorType.GreaterThanOrEqual:
                    relational.Add(bin);
                    break;
            }
        });
        enclosingNs ??= "";
        foreach (var bin in relational)
        {
            if (bin.Parent is null) continue;
            if (UnwrapParens(bin.Left) is CastExpression { Type: PrimitiveType { Keyword: "object" } } leftCast)
                bin.Left.ReplaceWith(leftCast.Expression.Detach());
            if (UnwrapParens(bin.Right) is CastExpression { Type: PrimitiveType { Keyword: "object" } } rightCast)
                bin.Right.ReplaceWith(rightCast.Expression.Detach());
        }
        foreach (var (node, typeNode, rawOperand) in sites)
        {
            if (node.Parent is null) continue;
            var operand = UnwrapParens(rawOperand);
            // `(T)/*OpCode not supported: LdMemberToken*/`: the operand is an ILSpy
            // ErrorExpression placeholder (ldtoken has no C# spelling here). Keep the
            // failure visible as the delegate-placeholder shape instead of emitting
            // an empty cast, which does not bind (CS0119).
            if (operand is ErrorExpression)
            {
                node.ReplaceWith(NativeIntrinsicsAst.Reinterpret(
                    typeNode.Clone(), new PrimitiveExpression("unresolved member token")));
                continue;
            }
            // `(uint)(0 | int.MinValue)`: a constant int.MinValue cast to uint does not
            // bind (CS0221); the value spells exactly as the uint literal.
            if (typeNode is PrimitiveType { Keyword: "uint" } && IsIntMinValueConstant(operand))
            {
                node.ReplaceWith(new PrimitiveExpression(2147483648u));
                continue;
            }
            var target = typeNode.Annotation<TypeResolveResult>()?.Type
                ?? node.Annotation<ConversionResolveResult>()?.Type
                ?? node.Annotation<ResolveResult>()?.Type
                ?? TypeFromPrinted(typeNode, compilation, enclosingNs);
            if (node is AsExpression && IsReferenceTarget(target, typeNode)
                && (IsValueEscapeOperand(operand) || IsProvablyUnconvertible(operand, target)))
            {
                node.ReplaceWith(NativeIntrinsicsAst.Reinterpret(typeNode.Clone(), rawOperand.Detach()));
                continue;
            }
            if (operand is PrimitiveExpression or DefaultValueExpression)
            {
                // `object` is exempt: a numeric operand boxes legally, it is not null.
                if (target is null || target.Kind is not (TypeKind.Class or TypeKind.Interface or TypeKind.Delegate or TypeKind.Array)
                    || target.IsKnownType(KnownTypeCode.Object)) continue;
                if (operand is PrimitiveExpression { Value: null }) continue;
                if (operand is DefaultValueExpression { Type: null }) continue;
                if (IsKnownCompatibleOperand(operand, target, typeNode, compilation)) continue;
                node.ReplaceWith(NativeIntrinsicsAst.Reinterpret(typeNode.Clone(), rawOperand.Detach()));
            }
            else if (operand is NullReferenceExpression && !IsNullableTarget(target))
            {
                // PrimitiveType also spells the reference keywords object/string/dynamic.
                if (typeNode is PrimitiveType { Keyword: not ("object" or "string" or "dynamic") })
                {
                    node.ReplaceWith(NativeIntrinsicsAst.Reinterpret(typeNode.Clone(), rawOperand.Detach()));
                    continue;
                }
                if (target is null || target.Kind is not (TypeKind.Struct or TypeKind.Enum)) continue;
                node.ReplaceWith(NativeIntrinsicsAst.Reinterpret(typeNode.Clone(), rawOperand.Detach()));
            }
        }

        static bool IsReferenceTarget(IType? target, AstType printedType) =>
            target is not null
                ? target.Kind is TypeKind.Class or TypeKind.Interface or TypeKind.Delegate or TypeKind.Array
                    || target.IsKnownType(KnownTypeCode.Object)
                : printedType is not PrimitiveType;

        // Identity and known-compatible conversions are genuine casts: a string
        // literal cast to string (or to a base/interface of string), a numeric
        // literal boxed to an interface its type implements, and a default of the
        // target type itself. Anything not proven compatible stays residue.
        static bool IsKnownCompatibleOperand(Expression operand, IType target, AstType typeNode,
            ICompilation? compilation)
        {
            if (operand is DefaultValueExpression { Type: { } defaultType }
                && defaultType.ToString() == typeNode.ToString())
                return true;
            var source = operand.Annotation<ResolveResult>()?.Type
                ?? operand.Annotation<LocalResolveResult>()?.Type
                ?? (operand is DefaultValueExpression { Type: { } printed }
                    ? printed.Annotation<TypeResolveResult>()?.Type
                    : null)
                ?? PrimitiveLiteralType(operand, compilation);
            if (source is null || source.Kind is TypeKind.Unknown or TypeKind.TypeParameter)
                return false;
            return source.Equals(target)
                || source.GetAllBaseTypes().Any(b => b.Equals(target));
        }

        static IType? PrimitiveLiteralType(Expression operand, ICompilation? compilation)
        {
            if (compilation is null || operand is not PrimitiveExpression primitive) return null;
            var code = primitive.Value switch
            {
                string => KnownTypeCode.String,
                bool => KnownTypeCode.Boolean,
                char => KnownTypeCode.Char,
                sbyte => KnownTypeCode.SByte,
                byte => KnownTypeCode.Byte,
                short => KnownTypeCode.Int16,
                ushort => KnownTypeCode.UInt16,
                int => KnownTypeCode.Int32,
                uint => KnownTypeCode.UInt32,
                long => KnownTypeCode.Int64,
                ulong => KnownTypeCode.UInt64,
                float => KnownTypeCode.Single,
                double => KnownTypeCode.Double,
                decimal => KnownTypeCode.Decimal,
                _ => KnownTypeCode.None,
            };
            return code == KnownTypeCode.None ? null : compilation.FindType(code);
        }

        // A resolved source type that cannot convert to the target at all makes the
        // `as` a CS0039 (a value boxed to object, then `as` an interface it does not
        // implement): reinterpret is the compile-honest spelling. Guarded strictly on
        // annotations so genuine casts are untouched; an `(object)` cast operand is
        // resolved through to its inner type, since the boxing proves nothing.
        static bool IsProvablyUnconvertible(Expression operand, IType? target)
        {
            if (target is null) return false;
            var sourceExpr = operand is CastExpression { Type: PrimitiveType { Keyword: "object" } } objCast
                ? UnwrapParens(objCast.Expression) : operand;
            if (sourceExpr.Annotation<ResolveResult>()?.Type is not { } source) return false;
            if (source.Kind is TypeKind.Unknown or TypeKind.TypeParameter
                || target.Kind is TypeKind.Unknown or TypeKind.TypeParameter) return false;
            if (source.IsKnownType(KnownTypeCode.Object) || target.IsKnownType(KnownTypeCode.Object)) return false;
            if (source.Equals(target)) return false;
            if (source.GetAllBaseTypes().Any(b => b.Equals(target))
                || target.GetAllBaseTypes().Any(b => b.Equals(source))) return false;
            return !Equals(source.GetDefinition(), target.GetDefinition());
        }

        static bool IsValueEscapeOperand(Expression operand) => operand switch
        {
            InvocationExpression { Target: MemberReferenceExpression { MemberName: "Asm" or "CallNative" } } => true,
            InvocationExpression { Target: MemberReferenceExpression { MemberName: "Reinterpret", TypeArguments.Count: 1 } rw } =>
                rw.TypeArguments.First() is PrimitiveType { Keyword: "bool" or "char" or "sbyte" or "byte" or "short" or "ushort"
                    or "int" or "uint" or "long" or "ulong" or "float" or "double" } pr && pr.Keyword is not "string",
            CastExpression { Type: PrimitiveType { Keyword: "bool" or "char" or "sbyte" or "byte" or "short" or "ushort"
                or "int" or "uint" or "long" or "ulong" or "float" or "double" } } => true,
            _ => false,
        };

        static bool IsNullableTarget(IType? target) =>
            target is not null && target.Kind == TypeKind.Struct
            && target.Namespace == "System" && target.Name == "Nullable`1";
    }

    private static bool IsIntMinValueConstant(Expression e) => UnwrapParens(e) switch
    {
        PrimitiveExpression { Value: int.MinValue } => true,
        MemberReferenceExpression mr => mr.MemberName == "MinValue"
            && mr.Target is TypeReferenceExpression tre
            && (tre.Type is PrimitiveType { Keyword: "int" } || DottedName(tre.Type) == "int"),
        BinaryOperatorExpression { Operator: BinaryOperatorType.BitwiseOr } b =>
            (IsIntMinValueConstant(b.Left) && IsZeroConstant(b.Right))
            || (IsZeroConstant(b.Left) && IsIntMinValueConstant(b.Right)),
        _ => false,
    };

    private static bool IsZeroConstant(Expression e) =>
        UnwrapParens(e) is PrimitiveExpression { Value: 0 };

    private static bool IsTypeParameterAst(AstType type, AstNode context)
    {
        if (type is not SimpleType { TypeArguments.Count: 0 } st) return false;
        for (var p = context.Parent; p is not null; p = p.Parent)
        {
            if (p is MethodDeclaration md && md.TypeParameters.Any(tp => tp.Name == st.Identifier)) return true;
            if (p is TypeDeclaration td && td.TypeParameters.Any(tp => tp.Name == st.Identifier)) return true;
        }
        return false;
    }

    private static bool TypeParameterHasMember(AstNode context, AstType type, string memberName, ICompilation? compilation)
    {
        if (compilation is null || type is not SimpleType { TypeArguments.Count: 0 } st) return false;
        var method = context.GetParent<MethodDeclaration>()?.GetSymbol() as IMethod;
        var tp = method?.TypeParameters.FirstOrDefault(p => p.Name == st.Identifier);
        return tp is not null && tp.GetMembers(m => m.Name == memberName).Any();
    }

    internal static bool IsInterfaceTypedLocal(Expression target, ICompilation? compilation)
    {
        if (target is not IdentifierExpression id) return false;
        static bool IsLoose(IType type) =>
            type.Kind is TypeKind.Interface or TypeKind.TypeParameter
            || type.IsKnownType(KnownTypeCode.Object);
        var decl = target.GetParent<MethodDeclaration>()?.Descendants.OfType<VariableDeclarationStatement>()
            .FirstOrDefault(v => v.Variables.Any(x => x.Name == id.Identifier));
        if (decl?.Type is not null)
        {
            var last = decl.Type.ToString().Split('.', '+', ':', '/').Last();
            if (last.Length > 1 && last[0] == 'I' && char.IsUpper(last[1])) return true;
            var declType = TypeFromPrinted(decl.Type, compilation, "");
            if (declType is not null) return IsLoose(declType);
        }
        var type = target.Annotation<ResolveResult>()?.Type ?? target.Annotation<LocalResolveResult>()?.Type;
        return type is not null && IsLoose(type);
    }

    internal static IType? TypeFromPrintedText(string text, ICompilation? compilation, string enclosingNs)
    {
        if (string.IsNullOrWhiteSpace(text) || compilation is null) return null;
        var trimmed = text.Trim();
        if (trimmed.StartsWith("global::")) trimmed = trimmed["global::".Length..];
        if (PrimitiveKnownTypeCode(trimmed) is { } primitiveCode && primitiveCode != KnownTypeCode.None)
            return compilation.FindType(primitiveCode);
        // Generic form: Name<Arg1, Arg2>
        var lt = trimmed.IndexOf('<');
        if (lt >= 0 && trimmed.EndsWith(">"))
        {
            var head = trimmed[..lt];
            var inner = trimmed[(lt + 1)..^1];
            var argTexts = SplitTopLevelCommas(inner);
            if (argTexts is { } args && args.Length > 0)
            {
                var def = FindSimpleForText(head, args.Length, compilation, enclosingNs);
                if (def is ITypeDefinition typeDef && typeDef.TypeParameterCount == args.Length)
                {
                    var resolved = new List<IType>(args.Length);
                    foreach (var argText in args)
                    {
                        var argType = TypeFromPrintedText(argText, compilation, enclosingNs);
                        if (argType is null || argType.Kind == TypeKind.Unknown) return null;
                        resolved.Add(argType);
                    }
                    return new ParameterizedType(typeDef, resolved.ToArray());
                }
                return def;
            }
            return null;
        }
        return FindSimpleForText(trimmed, 0, compilation, enclosingNs);
    }

    private static string[]? SplitTopLevelCommas(string inner)
    {
        var parts = new List<string>();
        var depth = 0;
        var start = 0;
        for (var i = 0; i < inner.Length; i++)
        {
            var c = inner[i];
            if (c == '<') depth++;
            else if (c == '>') depth--;
            else if (c == ',' && depth == 0)
            {
                parts.Add(inner[start..i]);
                start = i + 1;
            }
        }
        parts.Add(inner[start..]);
        return parts.Select(p => p.Trim()).Where(p => p.Length > 0).ToArray();
    }

    private static IType? FindSimpleForText(string name, int arity, ICompilation compilation, string enclosingNs)
    {
        var dotted = name.StartsWith("global::") ? name["global::".Length..] : name;
        var segments = dotted.Split('.');
        IType? TryNs(string ns, string typeName)
        {
            if (arity > 0)
            {
                var generic = compilation.FindType(new TopLevelTypeName(ns, typeName, arity));
                if (generic.Kind != TypeKind.Unknown) return generic;
            }
            var plain = compilation.FindType(new TopLevelTypeName(ns, typeName));
            return plain.Kind == TypeKind.Unknown ? null : plain;
        }
        for (var split = segments.Length - 1; split >= 1; split--)
        {
            if (TryNs(string.Join(".", segments.Take(split)), segments[^1]) is { } found) return found;
        }
        if (TryNs(enclosingNs, dotted) is { } inNs) return inNs;
        if (segments.Length == 1)
        {
            for (var ns = enclosingNs; ns.Length > 0;)
            {
                var cut = ns.LastIndexOf('.');
                ns = cut < 0 ? "" : ns[..cut];
                if (ns.Length > 0 && TryNs(ns, dotted) is { } found) return found;
            }
        }
        return TryNs("", dotted);
    }

    internal static IType? TypeFromPrinted(AstType printed, ICompilation? compilation, string enclosingNs)
    {
        if (compilation is null) return null;
        if (printed.Annotation<TypeResolveResult>()?.Type is { Kind: not TypeKind.Unknown } ann
            && !IsUnusableTypeCandidate(ann)) return ann;
        if (printed is PrimitiveType prim && PrimitiveKnownTypeCode(prim.Keyword) is { } primitiveCode
            && primitiveCode != KnownTypeCode.None)
            return compilation.FindType(primitiveCode);
        var printedArgs = printed switch
        {
            SimpleType { TypeArguments.Count: > 0 } st => st.TypeArguments.ToList(),
            MemberType { TypeArguments.Count: > 0 } mt => mt.TypeArguments.ToList(),
            _ => null,
        };
        var arity = printedArgs?.Count ?? 0;
        IType? CompleteGeneric(IType? found)
        {
            if (found is null || found.Kind == TypeKind.Unknown || arity == 0) return found;
            if (found is ITypeDefinition def && def.TypeParameterCount == arity)
            {
                var args = new List<IType>(arity);
                foreach (var argAst in printedArgs!)
                {
                    var argType = TypeFromPrinted(argAst, compilation, enclosingNs);
                    if (argType is null || argType.Kind == TypeKind.Unknown) return found;
                    args.Add(argType);
                }
                return new ParameterizedType(def, args.ToArray());
            }
            return found;
        }
        IType? FindSimple(string ns, string name)
        {
            IType? found = null;
            if (arity > 0)
            {
                var generic = compilation.FindType(new TopLevelTypeName(ns, name, arity));
                if (generic.Kind != TypeKind.Unknown) found = generic;
            }
            found ??= compilation.FindType(new TopLevelTypeName(ns, name));
            return found is null || found.Kind == TypeKind.Unknown ? null : CompleteGeneric(found);
        }
        var dotted = DottedName(printed);
        if (dotted is null) return null;
        if (dotted.StartsWith("global::", StringComparison.Ordinal))
            dotted = dotted["global::".Length..];
        else if (dotted.StartsWith("global.", StringComparison.Ordinal))
            dotted = dotted["global.".Length..];
        var segments = dotted.Split('.');
        for (var split = segments.Length - 1; split >= 1; split--)
        {
            if (FindSimple(string.Join(".", segments.Take(split)), segments[^1]) is { } found)
                return found;
        }
        // Nested types print with dots; the metadata reflection name separates nested segments with '+'.
        for (var split = segments.Length - 2; split >= 1; split--)
        {
            var nsPrefix = string.Join(".", segments.Take(split));
            var reflectionName = (nsPrefix.Length == 0 ? "" : nsPrefix + ".")
                + segments[split] + (arity > 0 ? $"`{arity}" : "")
                + "+" + string.Join("+", segments.Skip(split + 1));
            if (compilation.FindType(new FullTypeName(reflectionName)) is { Kind: not TypeKind.Unknown } nested)
                return CompleteGeneric(nested);
        }
        if (FindSimple(enclosingNs, dotted) is { } inNs) return inNs;
        if (segments.Length == 1)
        {
            // An unqualified type usually arrives through a using directive.
            foreach (var uns in AstWalk.UsingNamespaces(printed))
            {
                if (FindSimple(uns, dotted) is { } found) return found;
            }
            for (var ns = enclosingNs; ns.Length > 0;)
            {
                var cut = ns.LastIndexOf('.');
                ns = cut < 0 ? "" : ns[..cut];
                if (ns.Length > 0 && FindSimple(ns, dotted) is { } found) return found;
            }
        }
        return FindSimple("", dotted);
    }

    private static KnownTypeCode PrimitiveKnownTypeCode(string keyword) => keyword switch
    {
        "bool" => KnownTypeCode.Boolean,
        "char" => KnownTypeCode.Char,
        "sbyte" => KnownTypeCode.SByte,
        "byte" => KnownTypeCode.Byte,
        "short" => KnownTypeCode.Int16,
        "ushort" => KnownTypeCode.UInt16,
        "int" => KnownTypeCode.Int32,
        "uint" => KnownTypeCode.UInt32,
        "long" => KnownTypeCode.Int64,
        "ulong" => KnownTypeCode.UInt64,
        "float" => KnownTypeCode.Single,
        "double" => KnownTypeCode.Double,
        "decimal" => KnownTypeCode.Decimal,
        "object" => KnownTypeCode.Object,
        "string" => KnownTypeCode.String,
        "void" => KnownTypeCode.Void,
        "nint" => KnownTypeCode.IntPtr,
        "nuint" => KnownTypeCode.UIntPtr,
        _ => KnownTypeCode.None,
    };

    internal static void RepairErasedAssignments(SyntaxTree tree, Il2CppStudio.Core.Metadata.MetadataModel? model = null)
    {
        foreach (var assign in AstWalk.Collect<AssignmentExpression>(tree))
        {
            if (assign.Operator != AssignmentOperatorType.Assign) continue;
            var leftType = UnwrapParens(assign.Left).Annotation<ResolveResult>()?.Type;
            if (leftType is ByReferenceType brLeft) leftType = brLeft.ElementType;
            if (RepairValue(assign, leftType, assign.Right, preferLayout: false) is { } repaired) assign.Right = repaired;
        }

        foreach (var vds in AstWalk.Collect<VariableDeclarationStatement>(tree))
        {
            if (vds.Variables.Count != 1) continue;
            var variable = vds.Variables.Single();
            if (variable.Initializer is null) continue;
            var leftType = vds.Type.Annotation<TypeResolveResult>()?.Type;
            if (RepairValue(vds, leftType, variable.Initializer, preferLayout: true) is { } repaired) variable.Initializer = repaired;
        }

        Expression? RepairValue(AstNode context, IType? leftType, Expression value, bool preferLayout)
        {
            if (leftType is null or ByReferenceType) return null;
            if (ContainsOutOfScopeTypeParameter(leftType, context)) return null;
            var right = UnwrapParens(value);
            if (right is DirectionExpression) return null;
            var rightType = right.Annotation<ResolveResult>()?.Type ?? right.Annotation<LocalResolveResult>()?.Type
                ?? (right is InvocationExpression invocation ? (invocation.Target.GetSymbol() as IMethod)?.ReturnType : null);
            if (rightType is null || leftType.Equals(rightType)) return null;
            if (preferLayout && SameLayout(leftType, rightType)) return ReinterpretAs(leftType, value);
            var erased = rightType.IsKnownType(KnownTypeCode.Object);
            var floatToIntegral = (rightType.IsKnownType(KnownTypeCode.Single) || rightType.IsKnownType(KnownTypeCode.Double))
                && IsIntegralType(leftType);
            var integralMismatch = IsIntegralType(leftType) && IsIntegralType(rightType)
                && !ImplicitIntegral(CodeOf(rightType), CodeOf(leftType));
            var erasedLeft = HasErasedLeftTypeArguments(leftType, rightType);
            if (!erased && !floatToIntegral && !integralMismatch && !erasedLeft)
                return !preferLayout && SameLayout(leftType, rightType) ? ReinterpretAs(leftType, value) : null;
            // Between two instantiations of one invariant generic type C# allows
            // no direct conversion (CS0030); the reference passes through object.
            var operand = value.Clone();
            if (erasedLeft && right is not CastExpression { Type: PrimitiveType { Keyword: "object" } })
                operand = new CastExpression(new PrimitiveType("object"), operand);
            return new CastExpression(new TypeSystemAstBuilder().ConvertType(leftType), operand);
        }

        static InvocationExpression ReinterpretAs(IType leftType, Expression right) =>
            NativeIntrinsicsAst.Reinterpret(new TypeSystemAstBuilder().ConvertType(leftType), right.Clone());

        static bool ContainsOutOfScopeTypeParameter(IType type, AstNode context)
        {
            HashSet<string>? inScope = null;
            bool Check(IType t)
            {
                if (t is ITypeParameter tp)
                {
                    if (inScope is null)
                    {
                        inScope = new HashSet<string>(StringComparer.Ordinal);
                        for (var n = context; n is not null; n = n.Parent)
                        {
                            if (n is TypeDeclaration td)
                                foreach (var p in td.TypeParameters) inScope.Add(p.Name);
                            else if (n is MethodDeclaration md)
                                foreach (var p in md.TypeParameters) inScope.Add(p.Name);
                        }
                    }
                    return !inScope.Contains(tp.Name);
                }
                foreach (var arg in t.TypeArguments)
                    if (Check(arg)) return true;
                return t switch
                {
                    ArrayType at => Check(at.ElementType),
                    PointerType pt => Check(pt.ElementType),
                    ByReferenceType br => Check(br.ElementType),
                    _ => false,
                };
            }
            return Check(type);
        }

        // Symmetric erasure: the left side's instantiation is the erased one
        // (`AsyncOperationBase<object>` local) while the right side carries the
        // concrete argument. Same definition, reference kinds only — an explicit
        // cast to the left type is the exact reference conversion the native
        // pointer move performed.
        static bool HasErasedLeftTypeArguments(IType leftType, IType rightType)
        {
            if (leftType is not ParameterizedType lp || rightType is not ParameterizedType rp) return false;
            if (lp.Kind is not (TypeKind.Class or TypeKind.Interface or TypeKind.Delegate)) return false;
            if (lp.GetDefinition() is not { } ldef || !ldef.Equals(rp.GetDefinition())) return false;
            if (lp.TypeArguments.Count == 0 || lp.TypeArguments.Count != rp.TypeArguments.Count) return false;
            return lp.TypeArguments.Zip(rp.TypeArguments).Any(p => p.First.IsKnownType(KnownTypeCode.Object)
                    && !p.Second.IsKnownType(KnownTypeCode.Object))
                && lp.TypeArguments.Zip(rp.TypeArguments).All(p => p.First.IsKnownType(KnownTypeCode.Object)
                    || p.First.Equals(p.Second));
        }

        bool SameLayout(IType a, IType b)
        {
            if (a.Kind != TypeKind.Struct || b.Kind != TypeKind.Struct
                || a.TypeArguments.Count != 0 || b.TypeArguments.Count != 0) return false;
            // The destination's primitive leaves must be a prefix of the source's: a native
            // struct copy moves min(size) bytes, so reinterpret is exact for truncating copies.
            if (a.GetDefinition() is { } da && b.GetDefinition() is { } db)
            {
                var fa = da.Fields.Where(f => !f.IsStatic).ToList();
                var fb = db.Fields.Where(f => !f.IsStatic).ToList();
                if (fa.Count > 0 && fb.Count > 0)
                {
                    var la = LeafTypes(da);
                    var lb = LeafTypes(db);
                    return la.Count > 0 && la.Count <= lb.Count && la.SequenceEqual(lb.Take(la.Count));
                }
            }
            // BCL-substituted types expose no fields through the type system; the metadata
            // model's field lists (name + type index) still prove identical layouts.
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

        static KnownTypeCode CodeOf(IType t) => (t as ITypeDefinition)?.KnownTypeCode ?? KnownTypeCode.None;

        static bool IsIntegralType(IType t) => t.IsKnownType(KnownTypeCode.SByte) || t.IsKnownType(KnownTypeCode.Byte)
            || t.IsKnownType(KnownTypeCode.Int16) || t.IsKnownType(KnownTypeCode.UInt16)
            || t.IsKnownType(KnownTypeCode.Int32) || t.IsKnownType(KnownTypeCode.UInt32)
            || t.IsKnownType(KnownTypeCode.Int64) || t.IsKnownType(KnownTypeCode.UInt64)
            || t.IsKnownType(KnownTypeCode.Char);

        static bool ImplicitIntegral(KnownTypeCode from, KnownTypeCode to) => from switch
        {
            KnownTypeCode.SByte => to is KnownTypeCode.Int16 or KnownTypeCode.Int32 or KnownTypeCode.Int64 or KnownTypeCode.Single or KnownTypeCode.Double or KnownTypeCode.Decimal,
            KnownTypeCode.Byte => to is KnownTypeCode.Int16 or KnownTypeCode.UInt16 or KnownTypeCode.Int32 or KnownTypeCode.UInt32 or KnownTypeCode.Int64 or KnownTypeCode.UInt64 or KnownTypeCode.Single or KnownTypeCode.Double or KnownTypeCode.Decimal,
            KnownTypeCode.Int16 => to is KnownTypeCode.Int32 or KnownTypeCode.Int64 or KnownTypeCode.Single or KnownTypeCode.Double or KnownTypeCode.Decimal,
            KnownTypeCode.UInt16 => to is KnownTypeCode.Int32 or KnownTypeCode.UInt32 or KnownTypeCode.Int64 or KnownTypeCode.UInt64 or KnownTypeCode.Single or KnownTypeCode.Double or KnownTypeCode.Decimal,
            KnownTypeCode.Int32 => to is KnownTypeCode.Int64 or KnownTypeCode.Single or KnownTypeCode.Double or KnownTypeCode.Decimal,
            KnownTypeCode.UInt32 => to is KnownTypeCode.Int64 or KnownTypeCode.UInt64 or KnownTypeCode.Single or KnownTypeCode.Double or KnownTypeCode.Decimal,
            KnownTypeCode.Int64 => to is KnownTypeCode.Single or KnownTypeCode.Double or KnownTypeCode.Decimal,
            KnownTypeCode.UInt64 => to is KnownTypeCode.Single or KnownTypeCode.Double or KnownTypeCode.Decimal,
            KnownTypeCode.Char => to is KnownTypeCode.UInt16 or KnownTypeCode.Int32 or KnownTypeCode.UInt32 or KnownTypeCode.Int64 or KnownTypeCode.UInt64 or KnownTypeCode.Single or KnownTypeCode.Double or KnownTypeCode.Decimal,
            _ => false,
        };
    }

    /// <summary>Base-constructor arguments the lifter routed into field stores at the top of the derived
    /// constructor body — <c>: base(game) { base.manager_ = manager; … }</c> — do not bind (CS7036).
    /// When every missing base parameter is stored from the first body statements, fold the stores
    /// back into the initializer.</summary>
    private static void FoldBaseConstructorStores(SyntaxTree tree)
    {
        foreach (var ctor in AstWalk.Collect<ConstructorDeclaration>(tree))
        {
            if (ctor.Initializer is null || ctor.Body is null) continue;
            if (ctor.Initializer is not { ConstructorInitializerType: ConstructorInitializerType.Base } init) continue;
            var td = ctor.GetParent<TypeDeclaration>();
            var resolvedType = td?.Annotation<TypeResolveResult>()?.Type ?? td?.GetSymbol() as IType;
            var baseType = resolvedType?.DirectBaseTypes.FirstOrDefault(b => b.Kind == TypeKind.Class && !b.IsKnownType(KnownTypeCode.Object));
            if (baseType is null) continue;
            var candidates = baseType.GetConstructors()
                .Where(c => !c.IsStatic && c.Parameters.Count > init.Arguments.Count).ToList();
            if (candidates.Count == 0) continue;
            var paramNames = candidates.SelectMany(c => c.Parameters.Select(p => p.Name)).Distinct().ToList();
            var stores = new Dictionary<string, (ExpressionStatement Stmt, Expression Rhs)>();
            foreach (var s in ctor.Body.Statements)
            {
                if (IsNativeHousekeepingStatement(s)) continue;
                string? fname = null;
                if (s is ExpressionStatement { Expression: AssignmentExpression assign0 }
                    && assign0.Operator == AssignmentOperatorType.Assign)
                {
                    fname = assign0.Left switch
                    {
                        MemberReferenceExpression { MemberName: var mn } lm when lm.Target is BaseReferenceExpression or ThisReferenceExpression => mn,
                        IdentifierExpression id => id.Identifier,
                        _ => null,
                    };
                    if (fname is not null && paramNames.Any(pn => FieldMatchesParam(fname, pn))
                        && baseType.GetMembers(m => m.Name == fname).Any()
                        && !stores.ContainsKey(fname))
                    {
                        stores[fname] = ((ExpressionStatement)s, assign0.Right);
                        continue;
                    }
                }
                break;
            }
            if (stores.Count == 0) continue;
            var chosen = candidates.FirstOrDefault(c =>
                c.Parameters.Count == init.Arguments.Count + stores.Count
                && c.Parameters.Skip(init.Arguments.Count).All(p => stores.Keys.Any(f => FieldMatchesParam(f, p.Name))));
            if (chosen is null) continue;
            foreach (var p in chosen.Parameters.Skip(init.Arguments.Count))
            {
                var key = stores.Keys.First(f => FieldMatchesParam(f, p.Name));
                init.Arguments.Add(stores[key].Rhs.Detach());
            }
            foreach (var (stmt, _) in stores.Values) stmt.Remove();
        }

        static bool FieldMatchesParam(string field, string param) =>
            field == param || field == param + "_";
    }

    /// <summary>A base initializer carrying more arguments than any base constructor takes (CS1729) — the
    /// intermediate constructor's own constant argument flattened into the derived call. Drop the
    /// arguments no base parameter corresponds to, matched by type in order.</summary>
    private static void TrimExcessBaseConstructorArguments(SyntaxTree tree)
    {
        foreach (var ctor in AstWalk.Collect<ConstructorDeclaration>(tree))
        {
            if (ctor.Initializer is null) continue;
            if (ctor.Initializer is not { ConstructorInitializerType: ConstructorInitializerType.Base } init) continue;
            var td = ctor.GetParent<TypeDeclaration>();
            var resolvedType = td?.Annotation<TypeResolveResult>()?.Type ?? td?.GetSymbol() as IType;
            var baseType = resolvedType?.DirectBaseTypes.FirstOrDefault(b => b.Kind == TypeKind.Class && !b.IsKnownType(KnownTypeCode.Object));
            if (baseType is null) continue;
            var argTypes = init.Arguments.Select(a => UnwrapParens(a).Annotation<ResolveResult>()?.Type).ToList();
            if (argTypes.Any(t => t is null)) continue;
            var candidates = baseType.GetConstructors()
                .Where(c => !c.IsStatic && c.Parameters.Count < init.Arguments.Count).ToList();
            IMethod? chosen = null;
            List<int>? chosenMap = null;
            foreach (var cand in candidates)
            {
                var map = new List<int>();
                var ai = 0;
                foreach (var p in cand.Parameters)
                {
                    var pt = p.Type is ByReferenceType br ? br.ElementType : p.Type;
                    var found = -1;
                    for (var k = ai; k < argTypes.Count; k++)
                        if (pt.Equals(argTypes[k]) || argTypes[k]!.IsKnownType(KnownTypeCode.Object)) { found = k; break; }
                    if (found < 0) { map = null; break; }
                    map.Add(found);
                    ai = found + 1;
                }
                if (map is not null && chosen is null) { chosen = cand; chosenMap = map; }
                else if (map is not null) { chosen = null; chosenMap = null; break; }
            }
            if (chosen is null || chosenMap is null) continue;
            var keep = init.Arguments.Cast<Expression>().Where((_, idx) => chosenMap!.Contains(idx)).ToList();
            foreach (var a in init.Arguments.ToList()) if (!keep.Contains(a)) a.Remove();
        }
    }

    private static bool CanAccessThroughBaseCast(IMember member, ITypeDefinition enclosing)
    {
        var sameAssembly = member.ParentModule?.AssemblyName is not { } memberAsm
            || enclosing.ParentModule?.AssemblyName is not { } enclosingAsm
            || memberAsm == enclosingAsm;
        if (sameAssembly)
            return member.Accessibility == Accessibility.Public
                || member.Accessibility is Accessibility.Internal or Accessibility.ProtectedOrInternal;
        // References in _references are publicized except protected virtual methods, which stay
        // protected so overrides in the compiled project keep matching them (CS1540 otherwise).
        return member switch
        {
            IMethod method => !ReferencePublicizer.StaysProtected(method),
            IProperty property => !((property.Getter is { } getter && ReferencePublicizer.StaysProtected(getter))
                || (property.Setter is { } setter && ReferencePublicizer.StaysProtected(setter))),
            _ => true,
        };
    }

    private static List<IMember> ResolveCastTypeMembers(ITypeDefinition castDef, string name)
    {
        for (var type = castDef; type is not null;
             type = type.DirectBaseTypes.FirstOrDefault(t => t.Kind == TypeKind.Class)?.GetDefinition())
        {
            var found = type.GetMembers(m => m.Name == name, GetMemberOptions.IgnoreInheritedMembers).ToList();
            if (found.Count > 0) return found;
        }
        return [];
    }

    private static bool HasHiddenMemberBetween(ITypeDefinition enclosing, ITypeDefinition castDef, string name)
    {
        for (var type = enclosing; type is not null && !type.Equals(castDef);
             type = type.DirectBaseTypes.FirstOrDefault(t => t.Kind == TypeKind.Class)?.GetDefinition())
        {
            var hidden = type.GetMembers(m => m.Name == name && !m.IsStatic, GetMemberOptions.IgnoreInheritedMembers)
                .Any(m => m switch
                {
                    IField => true,
                    IProperty property => !property.IsOverride,
                    IMethod method => !method.IsOverride,
                    _ => false,
                });
            if (hidden) return true;
        }
        return false;
    }

    /// <summary><c>((Base)this).Protected()</c> does not compile (CS1540): a protected member must be
    /// accessed through the derived type. The cast receiver is just <c>this</c>. A public member can
    /// need the cast to bind a hidden base member, so the member lookup decides from the cast type
    /// itself when the resolve result is missing (renamed backing-field stores remove it).</summary>
    internal static void DropBaseCastThisReceivers(SyntaxTree tree)
    {
        foreach (var mr in AstWalk.Collect<MemberReferenceExpression>(tree))
        {
            if (UnwrapParens(mr.Target) is not CastExpression cast) continue;
            if (cast.Type.Annotation<TypeResolveResult>()?.Type?.GetDefinition() is not { } castDef) continue;
            var enclosing = mr.GetParent<TypeDeclaration>()?.GetSymbol() as ITypeDefinition;
            if (enclosing is null) continue;
            var isBase = false;
            for (var b = enclosing.DirectBaseTypes.FirstOrDefault(t => t.Kind == TypeKind.Class)?.GetDefinition(); b is not null; b = b.DirectBaseTypes.FirstOrDefault(t => t.Kind == TypeKind.Class)?.GetDefinition())
            {
                if (b.Equals(castDef)) { isBase = true; break; }
                if (b.Equals(enclosing)) break;
            }
            if (!isBase) continue;
            var receiver = UnwrapParens(cast.Expression);
            var annotated = mr.Annotation<MemberResolveResult>()?.Member;
            if (annotated is not null
                && (annotated.Accessibility == Accessibility.Public
                    || annotated.Accessibility is Accessibility.Internal or Accessibility.ProtectedOrInternal
                        && annotated.ParentModule?.AssemblyName == enclosing.ParentModule?.AssemblyName))
                continue;
            if (receiver is ThisReferenceExpression
                && HasHiddenMemberBetween(enclosing, castDef, mr.MemberName)
                && ResolveCastTypeMembers(castDef, mr.MemberName).Any(m => CanAccessThroughBaseCast(m, enclosing)))
                continue;
            var throughThis = receiver is ThisReferenceExpression
                || receiver is CastExpression { Type: PrimitiveType { Keyword: "object" } } boxedThis
                    && UnwrapParens(boxedThis.Expression) is ThisReferenceExpression;
            if (!throughThis) continue;
            if (receiver is ThisReferenceExpression)
                mr.Target = new ThisReferenceExpression();
            else
                cast.Type = new TypeSystemAstBuilder().ConvertType(enclosing);
        }
    }

    /// <summary>A field/property store whose declaring type is hidden by a nearer same-name
    /// member in the receiver's hierarchy prints as a plain member access, which rebinds to
    /// the nearer member (wrong storage, or CS0029 when the types differ). The IL names the
    /// declaring type directly; the only C# spelling that binds it from a derived receiver
    /// is a cast: <c>((Base)this).field_ = value</c>.</summary>
    internal static void QualifyHiddenMemberReceivers(SyntaxTree tree)
    {
        foreach (var mr in AstWalk.Collect<MemberReferenceExpression>(tree))
        {
            if (mr.Parent is null || mr.Target is null) continue;
            IMember? member = mr.Annotation<MemberResolveResult>()?.Member ?? mr.GetSymbol() as IMember;
            if (member is null || member.IsStatic) continue;
            if (member is not (IField or IProperty)) continue;
            var declaring = member.DeclaringType?.GetDefinition();
            if (declaring is null) continue;
            var target = UnwrapParens(mr.Target);
            if (target is TypeReferenceExpression or CastExpression) continue;
            var enclosing = mr.GetParent<TypeDeclaration>()?.GetSymbol() as ITypeDefinition;
            IType? receiverType = target.Annotation<ResolveResult>()?.Type;
            Expression? castSource = null;
            if (target is ThisReferenceExpression)
            {
                receiverType ??= enclosing;
                castSource = target;
            }
            else if (target is BaseReferenceExpression)
            {
                receiverType ??= enclosing?.DirectBaseTypes.FirstOrDefault(t => t.Kind == TypeKind.Class);
                castSource = new ThisReferenceExpression();
            }
            else
            {
                castSource = target;
            }
            var receiverDef = receiverType?.GetDefinition();
            if (receiverDef is null || castSource is null) continue;
            // Walk the receiver hierarchy from nearest to farthest; the member the
            // plain spelling binds is the first same-name declaration. Only when
            // that declaration hides the resolved member's declaring type (which
            // must appear later in the same walk) is a cast required.
            var chain = new List<ITypeDefinition>();
            for (ITypeDefinition? def = receiverDef; def is not null; def = def.DirectBaseTypes.FirstOrDefault(t => t.Kind == TypeKind.Class)?.GetDefinition())
                chain.Add(def);
            var declaringIndex = chain.FindIndex(d => d.Equals(declaring) || d.FullName == declaring.FullName);
            if (declaringIndex <= 0) continue;
            var hides = chain.Take(declaringIndex).Any(def =>
                def.GetMembers(m => m.Name == member.Name).Any(m => m is (IField or IProperty) && !m.Equals(member)
                    && m.DeclaringType?.GetDefinition()?.FullName == def.FullName));
            if (!hides) continue;
            var castType = new TypeSystemAstBuilder { AlwaysUseGlobal = true, AddResolveResultAnnotations = true }
                .ConvertType(member.DeclaringType);
            mr.Target = new CastExpression(castType, castSource.Detach());
        }
    }

    private static IEnumerable<(string Name, AstType Type)> InScopeLocals(AstNode origin)
    {
        for (var node = origin; node.Parent is { } parent; node = parent)
        {
            switch (parent)
            {
                case BlockStatement block:
                    foreach (var statement in block.Statements)
                    {
                        if (ReferenceEquals(statement, node)) break;
                        if (statement is VariableDeclarationStatement vds)
                            foreach (var variable in vds.Variables)
                                yield return (variable.Name, vds.Type);
                    }
                    break;
                case LambdaExpression lambda:
                    foreach (var parameter in lambda.Parameters)
                        yield return (parameter.Name, parameter.Type);
                    break;
                case AnonymousMethodExpression anonymous:
                    foreach (var parameter in anonymous.Parameters)
                        yield return (parameter.Name, parameter.Type);
                    break;
                case MethodDeclaration method:
                    foreach (var parameter in method.Parameters)
                        yield return (parameter.Name, parameter.Type);
                    break;
                case ConstructorDeclaration constructor:
                    foreach (var parameter in constructor.Parameters)
                        yield return (parameter.Name, parameter.Type);
                    break;
            }
        }
    }

    internal static void RetargetDisjointFieldReceivers(SyntaxTree tree)
    {
        foreach (var m in AstWalk.Collect<MemberReferenceExpression>(tree))
        {
            if (m.Parent is null || m.Target is null) continue;
            if (UnwrapParens(m.Target) is TypeReferenceExpression or BaseReferenceExpression) continue;
            var member = m.Annotation<MemberResolveResult>()?.Member
                ?? (m.Parent is InvocationExpression pInv && pInv.Target == m ? pInv.Annotation<InvocationResolveResult>()?.Member : null)
                ?? m.GetSymbol() as IMember;
            if (member is null || member.IsStatic) continue;
            var isField = member is IField;
            var isProperty = member is IProperty;
            var isMethod = member is IMethod { IsExtensionMethod: false };
            if (!isField && !isProperty && !isMethod) continue;
            var declType = member.DeclaringType;
            if (declType is null || declType.Kind is not (TypeKind.Class or TypeKind.Struct or TypeKind.Interface)) continue;
            if (declType.Kind == TypeKind.Interface && isField) continue;
            if (declType.IsByRefLike || declType is PointerType) continue;
            if (declType.FullName is "System.Object" or "System.ValueType" or "System.Array" or "System.__Canon") continue;
            if (HasForeignTypeParameter(declType, m)) continue;

            var target = UnwrapParens(m.Target);
            var recvType = target.Annotation<ResolveResult>()?.Type
                ?? target.Annotation<LocalResolveResult>()?.Type
                ?? ((target as MemberReferenceExpression)?.GetSymbol() switch
                {
                    IField rf => rf.ReturnType,
                    IProperty rp => rp.ReturnType,
                    _ => null,
                });
            if (recvType is null || recvType.Kind is not (TypeKind.Array or TypeKind.Class or TypeKind.Struct or TypeKind.Delegate))
                continue;
            if (recvType.IsKnownType(KnownTypeCode.Object)) continue;
            if (recvType.Equals(declType) || string.Equals(recvType.FullName, declType.FullName, StringComparison.Ordinal))
                continue;
            if (recvType.GetAllBaseTypes().Any(b => b.Equals(declType) || string.Equals(b.FullName, declType.FullName, StringComparison.Ordinal)))
                continue;
            if (recvType.GetMembers(mem => mem.Name == m.MemberName).Any())
                continue;

            IType resolvedDeclType = declType is ITypeDefinition { TypeParameterCount: > 0 } declDef
                ? new ParameterizedType(declDef, Enumerable.Repeat(declDef.Compilation.FindType(KnownTypeCode.Object), declDef.TypeParameterCount).ToArray())
                : declType;
            var astDeclType = new TypeSystemAstBuilder().ConvertType(resolvedDeclType);
            var printedDecl = astDeclType.ToString();
            if (printedDecl.Contains("__Canon", StringComparison.Ordinal)
                || printedDecl.Contains("<>", StringComparison.Ordinal)
                || printedDecl.Contains("<,", StringComparison.Ordinal)
                || printedDecl.Contains(",>", StringComparison.Ordinal)
                || AstWalk.HasAny(astDeclType, static n => n is ComposedType { PointerRank: > 0 }))
                continue;

            var isMutableSlot = (isField || isProperty) && ((m.Parent is AssignmentExpression a && a.Left == m) || m.Parent is DirectionExpression);
            var helperName = isMutableSlot ? "AsRef" : "Reinterpret";
            m.Target = new InvocationExpression(
                NativeIntrinsicsAst.Member(helperName, astDeclType),
                target.Detach());
        }
    }

    private static void FixBitwiseNotOnFloatOperands(SyntaxTree tree)
    {
        foreach (var u in AstWalk.Collect<UnaryOperatorExpression>(tree))
        {
            if (u.Operator != UnaryOperatorType.BitNot) continue;
            var operand = UnwrapParens(u.Expression);
            var operandType = operand.Annotation<ResolveResult>()?.Type;
            var keyword = operandType is not null && operandType.IsKnownType(KnownTypeCode.Single) ? "int"
                : operandType is not null && operandType.IsKnownType(KnownTypeCode.Double) ? "long"
                : null;
            if (keyword is null) continue;
            u.Expression = NativeIntrinsicsAst.Reinterpret(new PrimitiveType(keyword), operand.Detach());
        }

        foreach (var b in AstWalk.Collect<BinaryOperatorExpression>(tree))
        {
            if (b.Parent is null) continue;
            if (b.Operator is not (BinaryOperatorType.BitwiseAnd or BinaryOperatorType.BitwiseOr
                or BinaryOperatorType.ExclusiveOr or BinaryOperatorType.ShiftLeft
                or BinaryOperatorType.ShiftRight or BinaryOperatorType.UnsignedShiftRight))
                continue;
            var isShift = b.Operator is BinaryOperatorType.ShiftLeft or BinaryOperatorType.ShiftRight or BinaryOperatorType.UnsignedShiftRight;
            var leftKw = FloatBitsKeyword(b.Left);
            if (leftKw is not null)
                b.Left = NativeIntrinsicsAst.Reinterpret(new PrimitiveType(leftKw), UnwrapParens(b.Left).Detach());
            var rightKw = FloatBitsKeyword(b.Right);
            if (rightKw is not null)
            {
                Expression repl = NativeIntrinsicsAst.Reinterpret(new PrimitiveType(rightKw), UnwrapParens(b.Right).Detach());
                if (isShift && rightKw == "long")
                    repl = new CastExpression(new PrimitiveType("int"), repl);
                b.Right = repl;
            }
        }

        static string? FloatBitsKeyword(Expression expr)
        {
            var e = UnwrapParens(expr);
            if (e is PrimitiveExpression { Value: float }) return "int";
            if (e is PrimitiveExpression { Value: double }) return "long";
            var t = e.Annotation<ResolveResult>()?.Type ?? e.Annotation<LocalResolveResult>()?.Type;
            if (t is not null && t.IsKnownType(KnownTypeCode.Single)) return "int";
            if (t is not null && t.IsKnownType(KnownTypeCode.Double)) return "long";
            return null;
        }
    }

    /// <summary>
    /// Finds the innermost statement around <paramref name="from"/> without crossing a function boundary.
    /// When the host is the body of an expression-bodied lambda, returns null and hands that lambda back
    /// so the ref temp can be declared inside a block body instead of leaking out of its scope.
    /// </summary>
    private static Statement? FindOwnScopeStatement(AstNode from, out LambdaExpression? expressionLambda)
    {
        expressionLambda = null;
        for (AstNode? node = from; node is not null; node = node.Parent)
        {
            if (node is LambdaExpression lambda && lambda.Body is Expression)
            {
                expressionLambda = lambda;
                return null;
            }
            if (node is LambdaExpression or AnonymousMethodExpression or LocalFunctionDeclarationStatement or EntityDeclaration)
                return null;
            if (node is Statement statement) return statement;
        }
        return null;
    }

    private static bool TryExpandExpressionLambdaToBlock(LambdaExpression lambda)
    {
        if (lambda.Body is not Expression body || lambda.IsAsync) return false;
        var context = FindLambdaContextType(lambda);
        if (IsExpressionTreeTarget(lambda, context)) return false;
        var annotated = lambda.Annotation<ResolveResult>()?.Type
            ?? lambda.Annotation<TypeResolveResult>()?.Type;
        var delegateType = annotated is { Kind: TypeKind.Delegate }
            ? annotated
            : context is { Kind: TypeKind.Delegate } ? context : null;
        if (delegateType?.GetDelegateInvokeMethod() is not { } invoke
            || invoke.ReturnType.Kind == TypeKind.ByReference)
            return false;
        var returnsVoid = invoke.ReturnType.IsKnownType(KnownTypeCode.Void);

        Statement bodyStatement = returnsVoid
            ? new ExpressionStatement(body.Detach())
            : new ReturnStatement(body.Detach());
        var block = new BlockStatement();
        block.Statements.Add(bodyStatement);
        lambda.Body = block;
        return true;
    }

    private static IType? FindLambdaContextType(LambdaExpression lambda)
    {
        AstNode node = lambda;
        while (node.Parent is ParenthesizedExpression or NamedArgumentExpression)
            node = node.Parent;

        return node.Parent switch
        {
            AssignmentExpression assign when assign.Right == node =>
                CompilePatterns.InferExprType(assign.Left)
                ?? (assign.Left.GetSymbol() as IMember)?.ReturnType
                ?? assign.Left.Annotation<MemberResolveResult>()?.Member.ReturnType,
            VariableInitializer vi when vi.Initializer == node && vi.Parent is VariableDeclarationStatement vds =>
                vds.Type.Annotation<TypeResolveResult>()?.Type
                ?? vds.Variables.FirstOrDefault()?.Annotation<ResolveResult>()?.Type,
            CastExpression cast when cast.Expression == node =>
                cast.Type.Annotation<TypeResolveResult>()?.Type,
            ReturnStatement ret when ret.Expression == node =>
                (ret.GetParent<EntityDeclaration>()?.GetSymbol() as IMember)?.ReturnType,
            InvocationExpression inv when node is Expression argExpr && inv.Arguments.Any(a => ReferenceEquals(a, node) || a is NamedArgumentExpression na && ReferenceEquals(na.Expression, argExpr)) =>
                LambdaArgumentType(inv, argExpr),
            ObjectCreateExpression oce when node is Expression argExpr && oce.Arguments.Any(a => ReferenceEquals(a, node) || a is NamedArgumentExpression na && ReferenceEquals(na.Expression, argExpr)) =>
                LambdaConstructorArgumentType(oce, argExpr),
            _ => null,
        };
    }

    private static bool IsExpressionTreeTarget(LambdaExpression lambda, IType? context)
    {
        static bool IsExpressionTree(IType? type) =>
            type?.GetDefinition()?.FullName == "System.Linq.Expressions.Expression"
            || type?.FullName is { } name
                && (name == "System.Linq.Expressions.Expression"
                    || name.StartsWith("System.Linq.Expressions.Expression`", StringComparison.Ordinal)
                    || name.StartsWith("System.Linq.Expressions.Expression<", StringComparison.Ordinal));
        return IsExpressionTree(lambda.Annotation<ResolveResult>()?.Type)
            || IsExpressionTree(lambda.Annotation<TypeResolveResult>()?.Type)
            || IsExpressionTree(context);
    }

    private static IType? LambdaArgumentType(InvocationExpression inv, Expression arg)
    {
        var method = (inv.Annotation<InvocationResolveResult>()?.Member
            ?? inv.Target.Annotation<MemberResolveResult>()?.Member
            ?? inv.Target.GetSymbol()) as IMethod;
        return method is null ? null : CompilePatterns.ArgumentType(inv, method, arg);
    }

    private static IType? LambdaConstructorArgumentType(ObjectCreateExpression oce, Expression arg) =>
        (oce.Annotation<InvocationResolveResult>()?.Member ?? oce.GetSymbol()) is IMethod ctor
            ? CompilePatterns.ArgumentType(oce.Arguments, ctor.Parameters, arg)
            : null;

    private static string Materialize(BlockStatement block, Statement before, DirectionExpression argument,
        HashSet<string> used, ref int seq, ICompilation? compilation = null)
    {
        string name;
        do { name = "__ref" + ++seq; } while (!used.Add(name));
        var init = argument.Expression.Detach();
        while (init is DirectionExpression nested && nested.Expression is { } nestedExpression)
            init = nestedExpression.Detach();
        AstType varType = new SimpleType("var");
        if (init is DefaultValueExpression { Type: null } dve)
        {
            var resolved = ResolveMaterializedDefaultType(argument, dve, compilation);
            varType = resolved is not null ? new TypeSystemAstBuilder().ConvertType(resolved) : new PrimitiveType("object");
            dve.Type = varType.Clone();
        }
        block.Statements.InsertBefore(before, new VariableDeclarationStatement(varType, name, init));
        argument.Expression = new IdentifierExpression(name);
        return name;
    }

    private static IType? ResolveMaterializedDefaultType(DirectionExpression argument, DefaultValueExpression dve, ICompilation? compilation)
    {
        if (dve.Annotation<ResolveResult>()?.Type is { Kind: not TypeKind.Unknown } dt)
            return dt is ByReferenceType br0 ? br0.ElementType : dt;
        var host = argument.Parent is NamedArgumentExpression nae ? nae.Parent : argument.Parent;
        if (host is InvocationExpression inv)
        {
            var method = inv.Annotation<InvocationResolveResult>()?.Member as IMethod
                ?? (inv.Target.GetSymbol() as IMethod);
            if (method is not null && CompilePatterns.ArgumentType(inv, method, argument) is { Kind: not TypeKind.Unknown } pt)
                return pt is ByReferenceType br1 ? br1.ElementType : pt;
        }
        else if (host is ObjectCreateExpression oce)
        {
            var ctor = oce.Annotation<InvocationResolveResult>()?.Member as IMethod
                ?? (oce.GetSymbol() as IMethod);
            if (ctor is not null && CompilePatterns.ArgumentType(oce.Arguments, ctor.Parameters, argument) is { Kind: not TypeKind.Unknown } pt)
                return pt is ByReferenceType br2 ? br2.ElementType : pt;
        }
        _ = compilation;
        return null;
    }

    private static bool IsReadonlyRooted(Expression expression, ICompilation? compilation)
    {
        Expression current = UnwrapParens(expression);
        while (true)
        {
            switch (current)
            {
                case MemberReferenceExpression mr:
                    current = UnwrapParens(mr.Target);
                    continue;
                case IndexerExpression ix:
                    current = UnwrapParens(ix.Target);
                    continue;
                case IdentifierExpression id:
                    var decl = FindRootDeclaration(id);
                    if (!decl.IsReadonly) return false;
                    var rootType = ResolveRootType(id, decl.Type, decl.SymbolType, compilation);
                    return rootType?.IsReferenceType != true;
                default:
                    return false;
            }
        }
    }

    private static (bool IsReadonly, AstType? Type, IType? SymbolType) FindRootDeclaration(IdentifierExpression id)
    {
        var name = id.Identifier;
        AstNode child = id;
        for (var scope = child.Parent; scope is not null; child = scope, scope = scope.Parent)
        {
            switch (scope)
            {
                case BlockStatement or SwitchSection:
                    for (var previous = child.PrevSibling; previous is not null; previous = previous.PrevSibling)
                    {
                        if (previous is VariableDeclarationStatement declaration && Declares(declaration)) return Local(declaration);
                        if (previous is UsingStatement { IsEnhanced: true, ResourceAcquisition: VariableDeclarationStatement usingDecl }
                            && Declares(usingDecl)) return Local(usingDecl, resource: true);
                    }
                    break;
                case SwitchStatement selection when selection.SwitchSections.Any(section => section.Statements
                    .OfType<VariableDeclarationStatement>().Any(Declares)):
                    return default;
                case ForStatement loop when loop.Initializers.OfType<VariableDeclarationStatement>().FirstOrDefault(Declares) is { } initializer:
                    return Local(initializer);
                case ForeachStatement loop when child == loop.EmbeddedStatement
                    && loop.VariableDesignation is SingleVariableDesignation designation && designation.Identifier == name:
                    return (loop.VariableType is not ComposedType { HasRefSpecifier: true, HasReadOnlySpecifier: false },
                        BaseType(loop.VariableType), (designation.GetSymbol() as IVariable)?.Type);
                case UsingStatement { ResourceAcquisition: VariableDeclarationStatement resource } usingStatement
                    when child == usingStatement.EmbeddedStatement && Declares(resource):
                    return Local(resource, resource: true);
                case CatchClause clause when clause.VariableName == name:
                    return default;
                case LambdaExpression lambda: return Parameter(lambda.Parameters);
                case AnonymousMethodExpression anonymous: return Parameter(anonymous.Parameters);
                case LocalFunctionDeclarationStatement local: return Parameter(local.Declaration.Parameters);
                case MethodDeclaration method: return Parameter(method.Parameters);
                case ConstructorDeclaration constructor: return Parameter(constructor.Parameters);
                case OperatorDeclaration op: return Parameter(op.Parameters);
                case Accessor { Parent: IndexerDeclaration indexer }: return Parameter(indexer.Parameters);
                case EntityDeclaration: return default;
            }
        }
        return default;

        bool Declares(VariableDeclarationStatement declaration) => declaration.GetVariable(name) is {};
        static AstType BaseType(AstType type) => type is ComposedType { HasRefSpecifier: true } reference ? reference.BaseType : type;
        (bool, AstType?, IType?) Local(VariableDeclarationStatement declaration, bool resource = false) =>
            (resource || declaration.Type is ComposedType { HasRefSpecifier: true, HasReadOnlySpecifier: true },
                BaseType(declaration.Type), (declaration.GetVariable(name)?.GetSymbol() as IVariable)?.Type);
        (bool, AstType?, IType?) Parameter(IEnumerable<ParameterDeclaration> parameters) =>
            parameters.FirstOrDefault(p => p.Name == name) is { ParameterModifier: ReferenceKind.In } parameter
                ? (true, parameter.Type, (parameter.GetSymbol() as IParameter)?.Type) : default;
    }

    private static IType? ResolveRootType(IdentifierExpression id, AstType? declaredType, IType? symbolType, ICompilation? compilation)
    {
        if (id.Annotation<ResolveResult>()?.Type is { Kind: not TypeKind.Unknown } resolveType) return resolveType;
        if (id.Annotation<LocalResolveResult>()?.Type is { Kind: not TypeKind.Unknown } localType) return localType;
        if (symbolType is { Kind: not TypeKind.Unknown }) return symbolType;
        if (declaredType is not null)
        {
            if (declaredType.Annotation<TypeResolveResult>()?.Type is { Kind: not TypeKind.Unknown } declaredAnnotation)
                return declaredAnnotation;
            if (compilation is not null && declaredType is not SimpleType { Identifier: "var" }
                && TypeFromPrinted(declaredType, compilation, id.GetParent<NamespaceDeclaration>()?.Name ?? "") is { Kind: not TypeKind.Unknown } printed)
                return printed;
        }
        return null;
    }

    private static bool IsAssignableVariable(Expression e) => e switch
    {
        InvocationExpression call => call.Annotation<InlinedCallReconstructor.OutlinedReference>() is not null
            || call.Annotation<ResolveResult>()?.Type.Kind == TypeKind.ByReference
            || call.Annotation<InvocationResolveResult>()?.Member.ReturnType.Kind == TypeKind.ByReference
            || (call.Target is MemberReferenceExpression { MemberName: "As", TypeArguments.Count: 2 } target
                && call.Arguments.Count == 1
                && call.Arguments.Single() is DirectionExpression { FieldDirection: FieldDirection.Ref }
                && target.Target is TypeReferenceExpression { Type: MemberType
                    { MemberName: "Unsafe", Target: MemberType
                        { MemberName: "CompilerServices", Target: MemberType
                            { MemberName: "Runtime", Target: SimpleType { Identifier: "System" or "global::System" } } } } }),
        IdentifierExpression id => (id.Annotation<MemberResolveResult>()?.Member ?? id.GetSymbol() as IMember)
            is not IProperty { ReturnType.Kind: not TypeKind.ByReference },
        ThisReferenceExpression self => self.GetParent<MethodDeclaration>() is { Parent: TypeDeclaration { ClassType: ClassType.Struct } owner } method
            && ((method.Modifiers | owner.Modifiers) & (Modifiers.Readonly | Modifiers.Static)) == 0,
        IndexerExpression or DeclarationExpression => true,
        MemberReferenceExpression mr => mr.Target is not TypeReferenceExpression
            && (mr.Annotation<MemberResolveResult>()?.Member ?? mr.GetSymbol() as IMember)
                is not IProperty { ReturnType.Kind: not TypeKind.ByReference },
        ParenthesizedExpression p => IsAssignableVariable(p.Expression),
        _ => false,
    };

    private static void UnwrapReinterpretBool(SyntaxTree tree)
    {
        foreach (var inv in AstWalk.Collect<InvocationExpression>(tree))
        {
            if (inv.Parent is null || !IsReinterpretCall(inv) || inv.Arguments.Count != 1) continue;
            var targetType = (inv.Target as MemberReferenceExpression)?.TypeArguments.FirstOrDefault();
            if (targetType is not PrimitiveType { Keyword: "int" or "uint" or "long" }) continue;
            if (UnwrapParens(inv.Arguments.Single()) is InvocationExpression innerInv
                && IsReinterpretCall(innerInv) && innerInv.Arguments.Count == 1
                && IsBoolZeroOneConditional(UnwrapParens(innerInv.Arguments.Single()), out _))
            {
                inv.ReplaceWith(innerInv.Arguments.Single().Detach());
            }
        }

        foreach (var cmp in AstWalk.Collect<BinaryOperatorExpression>(tree, static b =>
            b.Operator is BinaryOperatorType.Equality or BinaryOperatorType.InEquality))
        {
            if (cmp.Parent is null) continue;
            if (!TryEvalConstInt(cmp.Right, out var cmpVal) || cmpVal != 0) continue;
            var lhs = UnwrapParens(cmp.Left);
            Expression? innerCond = null;
            if (lhs is BinaryOperatorExpression { Operator: BinaryOperatorType.BitwiseAnd } bitAnd
                && TryEvalConstInt(bitAnd.Right, out var mask) && mask == 1)
            {
                var andLeft = UnwrapParens(bitAnd.Left);
                if (IsBoolZeroOneConditional(andLeft, out var c1)) innerCond = c1;
                else if (andLeft is InvocationExpression rInv && IsReinterpretCall(rInv) && rInv.Arguments.Count == 1
                    && IsBoolZeroOneConditional(UnwrapParens(rInv.Arguments.Single()), out var c2))
                    innerCond = c2;
            }
            if (innerCond is null) continue;
            if (cmp.Operator == BinaryOperatorType.Equality)
            {
                var arg = innerCond.Detach();
                if (arg is BinaryOperatorExpression or ConditionalExpression or AssignmentExpression)
                    arg = new ParenthesizedExpression(arg);
                cmp.ReplaceWith(new UnaryOperatorExpression(UnaryOperatorType.Not, arg));
            }
            else
            {
                cmp.ReplaceWith(innerCond.Detach());
            }
        }

        static bool IsBoolZeroOneConditional(Expression e, out Expression cond)
        {
            if (e is ConditionalExpression ce && TryEvalConstInt(ce.TrueExpression, out var tv) && tv == 1
                && TryEvalConstInt(ce.FalseExpression, out var fv) && fv == 0)
            {
                cond = ce.Condition;
                return true;
            }
            cond = null!;
            return false;
        }
    }

    private static void StripRedundantZeroFieldStores(SyntaxTree tree)
    {
        foreach (var block in AstWalk.Collect<BlockStatement>(tree))
        {
            var stmts = block.Statements.ToList();
            for (var i = 0; i < stmts.Count; i++)
            {
                // Case A: `T x = default(T);` followed by `x.field = 0;`
                if (stmts[i] is VariableDeclarationStatement { Variables.Count: 1 } vds
                    && vds.Type is not ComposedType { HasRefSpecifier: true }
                    && vds.Variables.Single() is { Initializer: DefaultValueExpression } dv)
                {
                    var k = i + 1;
                    while (k < stmts.Count && IsZeroFieldStoreOn(stmts[k], dv.Name))
                    {
                        stmts[k].Remove();
                        k++;
                    }
                    i = k - 1;
                    continue;
                }

                // Case B: contiguous run of `x.field = 0;` directly before a statement passing `out x` with no other ref to `x`.
                if (TryGetZeroFieldStoreTarget(stmts[i], out var targetName))
                {
                    var end = i + 1;
                    while (end < stmts.Count && IsZeroFieldStoreOn(stmts[end], targetName))
                        end++;
                    if (end < stmts.Count && IsSoleOutParamUseInStatement(stmts[end], targetName))
                    {
                        for (var k = i; k < end; k++)
                            stmts[k].Remove();
                        i = end - 1;
                        continue;
                    }
                }

                // Case C: contiguous run of pure field stores on local `x` immediately before `x = new T(...)` / `default(T)`
                // (with an RHS that does not read `x`). Covers MSVC pre-.ctor struct field clears across unsafe/multi-field chains.
                if (TryGetPureFieldStoreTarget(stmts[i], out var targetNameC))
                {
                    var end = i + 1;
                    while (end < stmts.Count && TryGetPureFieldStoreTarget(stmts[end], out var nextTarget) && nextTarget == targetNameC)
                        end++;
                    if (end < stmts.Count && IsUnconditionalOverwriteOfLocal(stmts[end], targetNameC))
                    {
                        for (var k = i; k < end; k++)
                            stmts[k].Remove();
                        i = end - 1;
                    }
                }
            }
        }

        static bool IsZeroFieldStoreOn(Statement s, string localName) =>
            TryGetZeroFieldStoreTarget(s, out var target) && target == localName;

        static bool TryGetZeroFieldStoreTarget(Statement s, out string localName)
        {
            localName = "";
            if (s is not ExpressionStatement { Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: MemberReferenceExpression mr, Right: var rhs } })
                return false;
            if (!IsZeroLiteralExpr(rhs)) return false;
            Expression cur = mr;
            while (cur is MemberReferenceExpression m)
            {
                if (m.Annotation<MemberResolveResult>()?.Member is IProperty) return false;
                cur = m.Target;
            }
            if (cur is not IdentifierExpression rootId) return false;
            localName = rootId.Identifier;
            return true;
        }

        static bool TryGetPureFieldStoreTarget(Statement s, out string localName)
        {
            localName = "";
            var inner = s switch
            {
                ExpressionStatement es => es,
                UnsafeStatement { Body.Statements.Count: 1 } us when us.Body.Statements.FirstOrDefault() is ExpressionStatement innerEs => innerEs,
                _ => null,
            };
            if (inner?.Expression is not AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: MemberReferenceExpression mr, Right: var rhs })
                return false;
            Expression cur = mr;
            while (cur is MemberReferenceExpression m)
            {
                if (m.Annotation<MemberResolveResult>()?.Member is IProperty) return false;
                cur = m.Target;
            }
            if (cur is not IdentifierExpression rootId) return false;
            var target = rootId.Identifier;
            localName = target;
            if (!IsSideEffectFreeForDeadStore(rhs)) return false;
            if (AstWalk.HasAny(rhs, id => id is IdentifierExpression ie && ie.Identifier == target))
                return false;
            return true;
        }

        static bool IsSideEffectFreeForDeadStore(Expression e)
        {
            e = UnwrapParens(e);
            return e switch
            {
                PrimitiveExpression or NullReferenceExpression or DefaultValueExpression or ThisReferenceExpression or IdentifierExpression => true,
                CastExpression c => IsSideEffectFreeForDeadStore(c.Expression),
                UncheckedExpression u => IsSideEffectFreeForDeadStore(u.Expression),
                UnaryOperatorExpression { Operator: UnaryOperatorType.Plus or UnaryOperatorType.Minus or UnaryOperatorType.Not or UnaryOperatorType.BitNot } u
                    => IsSideEffectFreeForDeadStore(u.Expression),
                MemberReferenceExpression mr when mr.Annotation<MemberResolveResult>()?.Member is not IProperty
                    => mr.Target is TypeReferenceExpression || IsSideEffectFreeForDeadStore(mr.Target),
                InvocationExpression { Target: MemberReferenceExpression { MemberName: "NullRef" }, Arguments.Count: 0 } => true,
                _ => false,
            };
        }

        static bool IsUnconditionalOverwriteOfLocal(Statement stmt, string localName) =>
            stmt is ExpressionStatement
            {
                Expression: AssignmentExpression
                {
                    Operator: AssignmentOperatorType.Assign,
                    Left: IdentifierExpression lid,
                    Right: var rhs
                }
            }
            && lid.Identifier == localName
            && UnwrapParens(rhs) is ObjectCreateExpression or DefaultValueExpression
            && !AstWalk.HasAny(rhs, n => n is IdentifierExpression ie && ie.Identifier == localName);

        static bool IsZeroLiteralExpr(Expression e)
        {
            e = UnwrapParens(e);
            return e switch
            {
                PrimitiveExpression { Value: 0 or 0L or 0u or 0UL or 0f or 0d or false or (byte)0 or (sbyte)0 or (short)0 or (ushort)0 } => true,
                NullReferenceExpression => true,
                DefaultValueExpression => true,
                CastExpression c => IsZeroLiteralExpr(c.Expression),
                MemberReferenceExpression { MemberName: "None" or "Empty" } mr when mr.Annotation<MemberResolveResult>()?.Member is IField { IsConst: true } f && f.GetConstantValue() is 0 => true,
                _ => false,
            };
        }

        static bool IsSoleOutParamUseInStatement(Statement stmt, string localName)
        {
            Expression? headExpr = stmt switch
            {
                IfElseStatement ifs => ifs.Condition,
                ExpressionStatement es => es.Expression,
                ReturnStatement rs => rs.Expression,
                VariableDeclarationStatement vd => vd.Variables.FirstOrDefault()?.Initializer,
                _ => null,
            };
            if (headExpr is null) return false;
            var ids = AstWalk.Collect<IdentifierExpression>(headExpr, id => id.Identifier == localName);
            return ids.Count == 1
                && ids[0].Parent is DirectionExpression { FieldDirection: FieldDirection.Out };
        }
    }

    /// <summary>Ref-assigning a result tied to narrower-scoped variables into a wider-scoped ref local does
    /// not compile (CS8374). When every use of the target stays inside the assignment's block, the declaration
    /// sinks to the assignment itself.</summary>
    internal static void SinkRefAssignTargetLocals(SyntaxTree tree)
    {
        foreach (var assign in AstWalk.Collect<AssignmentExpression>(tree))
        {
            if (assign.Operator != AssignmentOperatorType.Assign
                || assign.Left is not IdentifierExpression refId
                || assign.Right is not DirectionExpression { FieldDirection: FieldDirection.Ref })
                continue;
            if (assign.Parent is not ExpressionStatement stmt) continue;
            var assignBlock = stmt.GetParent<BlockStatement>();
            if (assignBlock is null) continue;
            VariableDeclarationStatement? refDecl = null;
            for (AstNode? n = assign; n is not null && refDecl is null; n = n.Parent)
            {
                if (n is BlockStatement b)
                    refDecl = b.Statements.OfType<VariableDeclarationStatement>()
                        .FirstOrDefault(v => v.Variables.Any(vi => vi.Name == refId.Identifier));
            }
            if (refDecl?.Parent is not BlockStatement refBlock) continue;
            var targetVar = refDecl.Variables.Single(v => v.Name == refId.Identifier);
            if (!IsDroppableDummyInit(targetVar.Initializer)) continue;
            var uses = AstWalk.Collect<IdentifierExpression>(refBlock)
                .Where(id => id.Identifier == refId.Identifier && id != refId).ToList();
            var stmtList = assignBlock.Statements.ToList();
            var stmtIndex = stmtList.IndexOf(stmt);
            bool OutsideOrBefore(IdentifierExpression u)
            {
                if (!u.AncestorsAndSelf.Contains(assignBlock)) return true;
                AstNode? top = u;
                while (top is not null && top.Parent != assignBlock) top = top.Parent;
                return top is not Statement topStmt || stmtList.IndexOf(topStmt) < stmtIndex;
            }
            if (uses.Any(OutsideOrBefore)) continue;
            if (refDecl is null) continue;
            refDecl.Remove();
            var declType = refDecl.Type.Clone();
            if (assign.Right is DirectionExpression { FieldDirection: FieldDirection.Ref }
                && declType is not ComposedType { HasRefSpecifier: true })
                declType = new ComposedType { BaseType = declType, HasRefSpecifier = true };
            stmt.ReplaceWith(new VariableDeclarationStatement(
                declType, refId.Identifier, assign.Right.Clone()));
        }

        static bool IsDroppableDummyInit(Expression? init) => init switch
        {
            null => false,
            DefaultValueExpression => true,
            DirectionExpression { Expression: { } e } => UnwrapParens(e) is IndexerExpression { Target: { } t }
                && UnwrapParens(t) is ObjectCreateExpression or ArrayCreateExpression,
            _ => false,
        };
    }

    private static void HoistRefAssignTargetLocals(SyntaxTree tree)
    {
        foreach (var assign in AstWalk.Collect<AssignmentExpression>(tree))
        {
            if (assign.Operator != AssignmentOperatorType.Assign
                || assign.Left is not IdentifierExpression refId
                || assign.Right is not DirectionExpression { FieldDirection: FieldDirection.Ref, Expression: var refTarget })
                continue;

            var cur = UnwrapParens(refTarget);
            while (cur is MemberReferenceExpression mr)
                cur = UnwrapParens(mr.Target);
            if (cur is not IdentifierExpression targetId) continue;

            var refDecl = FindEnclosingVarDecl(assign, refId.Identifier);
            var targetDecl = FindEnclosingVarDecl(assign, targetId.Identifier);
            if (refDecl?.Parent is not BlockStatement refBlock || targetDecl?.Parent is not BlockStatement targetBlock)
                continue;
            if (!targetBlock.Ancestors.Contains(refBlock) || targetDecl.Variables.Count != 1)
                continue;

            var targetVar = targetDecl.Variables.Single();
            if (refBlock.Statements.OfType<VariableDeclarationStatement>()
                .Any(v => v.Variables.Any(vi => vi.Name == targetVar.Name)))
                continue;

            var anchor = targetBlock.AncestorsAndSelf.OfType<Statement>().FirstOrDefault(s => s.Parent == refBlock)
                ?? refBlock.Statements.FirstOrDefault();
            if (targetVar.Initializer is null || targetVar.Initializer is DefaultValueExpression)
            {
                targetDecl.Remove();
                if (anchor is not null) refBlock.Statements.InsertBefore(anchor, targetDecl);
                else refBlock.Statements.Add(targetDecl);
            }
            else
            {
                var init = targetVar.Initializer.Detach();
                var hoisted = new VariableDeclarationStatement(
                    targetDecl.Type.Clone(), targetVar.Name, new DefaultValueExpression(targetDecl.Type.Clone()));
                targetDecl.ReplaceWith(new ExpressionStatement(new AssignmentExpression(
                    new IdentifierExpression(targetVar.Name), init)));
                if (anchor is not null) refBlock.Statements.InsertBefore(anchor, hoisted);
                else refBlock.Statements.Add(hoisted);
            }
        }

        static VariableDeclarationStatement? FindEnclosingVarDecl(AstNode origin, string name)
        {
            for (AstNode? n = origin; n is not null; n = n.Parent)
            {
                if (n is BlockStatement b)
                {
                    foreach (var vds in b.Statements.OfType<VariableDeclarationStatement>())
                        if (vds.Variables.Any(v => v.Name == name))
                            return vds;
                }
            }
            return null;
        }
    }

    /// <summary>An assignment to a local whose only declaration sits inside a sibling loop scope
    /// (folded into a <c>for</c> initializer) names no visible variable; redeclare it at the
    /// assignment with the type of the existing declaration.</summary>
    private static void DeclareUndeclaredAssignedLocals(SyntaxTree tree)
    {
        var roots = new List<AstNode>();
        roots.AddRange(AstWalk.Collect<MethodDeclaration>(tree));
        roots.AddRange(AstWalk.Collect<ConstructorDeclaration>(tree));
        roots.AddRange(AstWalk.Collect<Accessor>(tree));

        foreach (var root in roots)
        {
            // Only loop-scoped declarations (for-initializer, foreach variable) can strand a later
            // assignment outside their scope; other sibling declarations are not proof of reuse.
            var candidates = new Dictionary<string, (AstType Type, AstNode Node)>(StringComparer.Ordinal);
            foreach (var f in root.Descendants.OfType<ForStatement>())
                foreach (var decl in f.Initializers.OfType<VariableDeclarationStatement>())
                    foreach (var vi in decl.Variables)
                        if (vi.Name is { } n && n != "_" && !candidates.ContainsKey(n))
                            candidates[n] = (decl.Type, decl);
            foreach (var f in root.Descendants.OfType<ForeachStatement>())
                if (f.VariableDesignation is SingleVariableDesignation svd && svd.Identifier != "_" && !candidates.ContainsKey(svd.Identifier))
                    candidates[svd.Identifier] = (f.VariableType, f);
            if (candidates.Count == 0) continue;

            // Names introduced by declaration expressions (out/ref variables) are declared by
            // those expressions; never redeclare them.
            var expressionDeclared = new HashSet<string>(
                root.Descendants.OfType<DeclarationExpression>()
                    .Select(d => d.Designation)
                    .OfType<SingleVariableDesignation>()
                    .Select(d => d.Identifier));

            foreach (var assign in root.Descendants.OfType<AssignmentExpression>().ToList())
            {
                if (assign.Operator != AssignmentOperatorType.Assign
                    || assign.Left is not IdentifierExpression id
                    || assign.Parent is not ExpressionStatement stmt
                    || id.Identifier == "_"
                    || id.Annotation<MemberResolveResult>() is not null
                    || expressionDeclared.Contains(id.Identifier)
                    || !candidates.TryGetValue(id.Identifier, out var candidate)
                    || IsDeclaredAt(assign, id.Identifier, root))
                    continue;
                // A declaration inside a lambda body does not declare the name outside it.
                if (candidate.Node.Ancestors.OfType<LambdaExpression>().Any(l => !assign.Ancestors.Contains(l))
                    || candidate.Node.Ancestors.OfType<AnonymousMethodExpression>().Any(l => !assign.Ancestors.Contains(l)))
                    continue;
                stmt.ReplaceWith(new VariableDeclarationStatement(candidate.Type.Clone(), id.Identifier, assign.Right.Detach()));
            }
        }

        static bool IsDeclaredAt(AstNode origin, string name, AstNode root)
        {
            if (root is MethodDeclaration md && md.Parameters.Any(p => p.Name == name)) return true;
            if (root is ConstructorDeclaration cd && cd.Parameters.Any(p => p.Name == name)) return true;
            for (AstNode? n = origin; n is not null; n = n.Parent)
            {
                switch (n)
                {
                    case BlockStatement b when b.Statements.OfType<VariableDeclarationStatement>()
                        .Any(v => v.Variables.Any(vi => vi.Name == name)):
                        return true;
                    case ForStatement f when f.Initializers.OfType<VariableDeclarationStatement>()
                        .Any(v => v.Variables.Any(vi => vi.Name == name)):
                        return true;
                    case ForeachStatement f when f.VariableDesignation is SingleVariableDesignation svd && svd.Identifier == name:
                        return true;
                    case LambdaExpression l when l.Parameters.Any(p => p.Name == name):
                        return true;
                    case AnonymousMethodExpression a when a.Parameters.Any(p => p.Name == name):
                        return true;
                }
                if (n == root) break;
            }
            return false;
        }
    }

    /// <summary>A negated struct operand materializes as <c>0 - x</c> when the lift folds unary
    /// negation through a zero literal; no subtraction from int exists for it, so spell unary minus
    /// when the operand's type declares the unary operator.</summary>
    private static void SpellStructNegationAsUnaryMinus(SyntaxTree tree)
    {
        foreach (var bin in AstWalk.Collect<BinaryOperatorExpression>(tree))
        {
            if (bin.Operator != BinaryOperatorType.Subtract
                || UnwrapParens(bin.Left) is not PrimitiveExpression { Value: 0 }
                || bin.Right.Annotation<ResolveResult>()?.Type is not { Kind: TypeKind.Struct } operandType
                || operandType.GetDefinition()?.Methods.Any(m => m.Name == "op_UnaryNegation") != true
                || operandType.GetDefinition()?.Methods.Any(m => m.Name == "op_Subtraction"
                    && m.Parameters.Count == 2
                    && m.Parameters[0].Type.FullName is "System.SByte" or "System.Byte" or "System.Int16" or "System.UInt16"
                        or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64"
                        or "System.Single" or "System.Double" or "System.Decimal") == true)
                continue;
            var right = UnwrapParens(bin.Right).Detach();
            bin.ReplaceWith(new UnaryOperatorExpression(UnaryOperatorType.Minus,
                right is BinaryOperatorExpression or UnaryOperatorExpression or ConditionalExpression or AssignmentExpression
                    ? new ParenthesizedExpression(right)
                    : right));
        }
    }

    /// <summary>A numeric cast of a <c>KeyValuePair</c> value has no source form: the lift projected
    /// the pair's first field, so retarget the cast onto its <c>Key</c>.</summary>
    private static void RetargetKeyValuePairCasts(SyntaxTree tree)
    {
        foreach (var cast in AstWalk.Collect<CastExpression>(tree))
        {
            var targetName = cast.Type switch
            {
                PrimitiveType { Keyword: var kw } => kw,
                SimpleType { Identifier: var sn } => sn,
                _ => null,
            };
            if (targetName is not ("sbyte" or "byte" or "short" or "ushort" or "int" or "uint" or "long" or "ulong"
                or "char" or "float" or "double" or "decimal"
                or "SByte" or "Byte" or "Int16" or "UInt16" or "Int32" or "UInt32" or "Int64" or "UInt64"
                or "Char" or "Single" or "Double" or "Decimal"))
                continue;
            var inner = UnwrapParens(cast.Expression);
            var isPair = inner.Annotation<ResolveResult>()?.Type?.GetDefinition()
                is { Namespace: "System.Collections.Generic", Name: "KeyValuePair`2" };
            if (!isPair && inner is IdentifierExpression idExpr)
            {
                var root = cast.Ancestors.FirstOrDefault(a => a is MethodDeclaration or ConstructorDeclaration or Accessor);
                isPair = root?.Descendants.OfType<VariableDeclarationStatement>()
                    .Any(d => d.Variables.Any(v => v.Name == idExpr.Identifier)
                        && d.Type.ToString().Contains("KeyValuePair<")) == true;
            }
            if (!isPair) continue;
            cast.Expression = new MemberReferenceExpression(inner.Detach(), "Key");
        }
    }

    /// <summary>Case labels materialized wider than the governing switch type (long labels on an
    /// integral switch with no implicit conversion) are spelled in the governing type when they fit;
    /// a long-governed switch whose variable was declared narrower widens the declaration instead.</summary>
    private static void SpellSwitchLabelsInGoverningType(SyntaxTree tree)
    {
        foreach (var sw in AstWalk.Collect<SwitchStatement>(tree))
        {
            var governing = UnwrapParens(sw.Expression).Annotation<ResolveResult>()?.Type;
            var hasLongLabel = sw.SwitchSections.SelectMany(s => s.CaseLabels)
                .Any(l => l.Expression is PrimitiveExpression { Value: long });
            if (governing?.FullName == "System.Int64" && hasLongLabel
                && UnwrapParens(sw.Expression) is IdentifierExpression governingId)
            {
                var root = sw.Ancestors.FirstOrDefault(a => a is MethodDeclaration or ConstructorDeclaration or Accessor);
                var decl = root?.Descendants.OfType<VariableDeclarationStatement>()
                    .FirstOrDefault(d => d.Type is PrimitiveType { Keyword: "int" or "short" or "ushort" or "byte" or "sbyte" }
                        && d.Variables.Any(v => v.Name == governingId.Identifier));
                if (decl is not null) decl.Type = new PrimitiveType("long");
                continue;
            }
            if (governing?.FullName is not ("System.Int32" or "System.Int16" or "System.UInt16" or "System.Byte" or "System.SByte"))
                continue;
            foreach (var sec in sw.SwitchSections)
                foreach (var label in sec.CaseLabels)
                    if (label.Expression is PrimitiveExpression { Value: long lv } && lv is >= int.MinValue and <= int.MaxValue)
                        label.Expression = new PrimitiveExpression((int)lv);
        }
    }

    private static void StripImmutableKeyValuePairFieldStores(SyntaxTree tree)
    {
        foreach (var es in AstWalk.Collect<ExpressionStatement>(tree))
        {
            if (es.Parent is null
                || es.Expression is not AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: MemberReferenceExpression lhs })
                continue;

            var hitImmutableKvpValue = false;
            for (var cur = UnwrapParens(lhs.Target); cur is MemberReferenceExpression mr; cur = UnwrapParens(mr.Target))
            {
                if (mr.MemberName != "Value") continue;
                if (mr.Annotation<MemberResolveResult>()?.Member is IProperty { DeclaringTypeDefinition.Name: "KeyValuePair", ReturnType.IsReferenceType: false }
                    || (mr.Target is IdentifierExpression tid && IsKeyValuePairLocal(mr, tid.Identifier)))
                {
                    hitImmutableKvpValue = true;
                    break;
                }
            }
            if (hitImmutableKvpValue) es.Remove();
        }

        static bool IsKeyValuePairLocal(AstNode origin, string name)
        {
            for (AstNode? n = origin; n is not null; n = n.Parent)
            {
                if (n is BlockStatement b)
                {
                    foreach (var vds in b.Statements.OfType<VariableDeclarationStatement>())
                        if (vds.Variables.Any(v => v.Name == name))
                            return vds.Type is SimpleType { Identifier: "KeyValuePair" }
                                or MemberType { MemberName: "KeyValuePair" };
                }
            }
            return false;
        }
    }

    private static bool IsZeroIntLiteral(Expression e) =>
        UnwrapParens(e) is PrimitiveExpression { Value: 0 or 0L or 0u or 0UL };

    // `0[i]` / `0.member`: the receiver register was erased to a zero literal. The
    // zero stays as the operand of a visible reinterpretation to the receiver type
    // the annotations prove; a fabricated null array or a reference to address zero
    // would present invented storage as recovered code. When no receiver type is
    // proven for a member access, the zero receiver stays exactly as written.
    private static void RepairZeroIndexersAndMembers(SyntaxTree tree)
    {
        var typeBuilder = new TypeSystemAstBuilder { AlwaysUseGlobal = true };
        foreach (var idx in AstWalk.Collect<IndexerExpression>(tree))
        {
            if (idx.Parent is null || !IsZeroIntLiteral(idx.Target)) continue;
            IType? elemType = idx.Annotation<ResolveResult>()?.Type;
            if (elemType is null || elemType.Kind == TypeKind.Unknown)
            {
                if (idx.Parent is CastExpression ce && ce.Expression == idx)
                    elemType = ce.Type.Annotation<TypeResolveResult>()?.Type;
                else if (idx.Parent is InvocationExpression inv && inv.Arguments.Count == 1 && inv.Arguments.First() == idx
                    && inv.Annotation<InvocationResolveResult>()?.Member is IMethod { Parameters.Count: 1 } pm)
                    elemType = pm.Parameters[0].Type;
            }
            AstType elemAst = elemType is not null && elemType.Kind != TypeKind.Unknown
                ? typeBuilder.ConvertType(elemType)
                : new PrimitiveType("object");
            var arrType = new ComposedType { BaseType = elemAst };
            arrType.ArraySpecifiers.Add(new ArraySpecifier());
            idx.Target = NativeIntrinsicsAst.Reinterpret(arrType, idx.Target.Detach());
        }

        foreach (var mr in AstWalk.Collect<MemberReferenceExpression>(tree))
        {
            if (mr.Parent is null || !IsZeroIntLiteral(mr.Target)) continue;
            var member = mr.Annotation<MemberResolveResult>()?.Member ?? mr.GetSymbol() as IMember;
            if (member is null || member.IsStatic || member.DeclaringType is not { Kind: not TypeKind.Unknown } declType) continue;
            mr.Target = NativeIntrinsicsAst.Reinterpret(typeBuilder.ConvertType(declType), mr.Target.Detach());
        }
    }

    private static void PromoteMixedVectorBinaryOperands(SyntaxTree tree)
    {
        foreach (var bin in AstWalk.Collect<BinaryOperatorExpression>(tree))
        {
            if (bin.Parent is null || bin.Operator is not (BinaryOperatorType.Add or BinaryOperatorType.Subtract)) continue;
            var lt = VectorKindOf(bin.Left);
            var rt = VectorKindOf(bin.Right);
            if (lt is null || rt is null || lt == rt) continue;
            if (lt == "Vector2" && rt == "Vector3")
            {
                var v3Type = new MemberType(new MemberType(new SimpleType("global"), "UnityEngine") { IsDoubleColon = true }, "Vector3");
                var left = bin.Left.Detach();
                if (left is BinaryOperatorExpression or UnaryOperatorExpression or ConditionalExpression or AssignmentExpression)
                    left = new ParenthesizedExpression(left);
                bin.Left = new CastExpression(v3Type, left);
            }
            else if (lt == "Vector3" && rt == "Vector2")
            {
                var v3Type = new MemberType(new MemberType(new SimpleType("global"), "UnityEngine") { IsDoubleColon = true }, "Vector3");
                var right = bin.Right.Detach();
                if (right is BinaryOperatorExpression or UnaryOperatorExpression or ConditionalExpression or AssignmentExpression)
                    right = new ParenthesizedExpression(right);
                bin.Right = new CastExpression(v3Type, right);
            }
        }

        static string? VectorKindOf(Expression expr)
        {
            var e = UnwrapParens(expr);
            var t = e.Annotation<ResolveResult>()?.Type ?? e.Annotation<LocalResolveResult>()?.Type;
            if (t is not null)
            {
                if (t.FullName == "UnityEngine.Vector2") return "Vector2";
                if (t.FullName == "UnityEngine.Vector3") return "Vector3";
            }
            switch (e)
            {
                case InvocationExpression { Target: MemberReferenceExpression { MemberName: "Reinterpret" or "AsRef", TypeArguments.Count: 1 } mr }:
                    return VectorKindOfAstType(mr.TypeArguments.First());
                case CastExpression ce:
                    return VectorKindOfAstType(ce.Type);
                case ObjectCreateExpression oce:
                    return VectorKindOfAstType(oce.Type);
                case IdentifierExpression id:
                    for (AstNode? n = e.Parent; n is not null; n = n.Parent)
                    {
                        if (n is BlockStatement b)
                        {
                            foreach (var vds in b.Statements.OfType<VariableDeclarationStatement>())
                                if (vds.Variables.Any(v => v.Name == id.Identifier))
                                    return VectorKindOfAstType(vds.Type);
                        }
                        else if (n is MethodDeclaration m)
                        {
                            var p = m.Parameters.FirstOrDefault(p => p.Name == id.Identifier);
                            return p is null ? null : VectorKindOfAstType(p.Type);
                        }
                        else if (n is ConstructorDeclaration c)
                        {
                            var p = c.Parameters.FirstOrDefault(p => p.Name == id.Identifier);
                            return p is null ? null : VectorKindOfAstType(p.Type);
                        }
                    }
                    break;
            }
            return null;
        }

        static string? VectorKindOfAstType(AstType? t) => t switch
        {
            SimpleType { Identifier: "Vector2" } or MemberType { MemberName: "Vector2" } => "Vector2",
            SimpleType { Identifier: "Vector3" } or MemberType { MemberName: "Vector3" } => "Vector3",
            _ => null,
        };
    }

    private static void RepairConstrainedGenericObjectArgs(SyntaxTree tree, ICompilation? compilation)
    {
        static bool IsObjectTypeAst(AstType t) =>
            t is PrimitiveType { Keyword: "object" } || t.ToString() is "object" or "System.Object" or "global::System.Object";

        static bool IsKnownValueTypeExpr(Expression expr)
        {
            var e = UnwrapParens(expr);
            var t = e.Annotation<ResolveResult>()?.Type ?? e.Annotation<LocalResolveResult>()?.Type;
            if (t is not null && t.Kind != TypeKind.Unknown)
                return t.IsReferenceType == false;
            if (e is PrimitiveExpression { Value: not (null or string) }) return true;
            if (e is not IdentifierExpression id) return false;
            for (AstNode? n = e.Parent; n is not null; n = n.Parent)
            {
                if (n is BlockStatement b)
                {
                    foreach (var vds in b.Statements.OfType<VariableDeclarationStatement>())
                        if (vds.Variables.Any(v => v.Name == id.Identifier))
                            return vds.Type is PrimitiveType { Keyword: not ("object" or "string") };
                }
                else if (n is MethodDeclaration m)
                {
                    var p = m.Parameters.FirstOrDefault(p => p.Name == id.Identifier);
                    if (p is not null)
                        return p.Type is PrimitiveType { Keyword: not ("object" or "string") };
                    return false;
                }
                else if (n is ConstructorDeclaration c)
                {
                    var p = c.Parameters.FirstOrDefault(p => p.Name == id.Identifier);
                    if (p is not null)
                        return p.Type is PrimitiveType { Keyword: not ("object" or "string") };
                    return false;
                }
            }
            return false;
        }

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

        var typeBuilder = new TypeSystemAstBuilder { AlwaysUseGlobal = true };
        foreach (var inv in invocations)
        {
            if (inv.Parent is null || inv.Arguments.Count == 0) continue;
            var mr = inv.Target as MemberReferenceExpression;
            var idTarget = inv.Target as IdentifierExpression;
            var typeArgs = mr?.TypeArguments ?? idTarget?.TypeArguments;
            if (typeArgs is null) continue;

            var resolved = (inv.Annotation<InvocationResolveResult>()?.Member
                ?? inv.Target.Annotation<MemberResolveResult>()?.Member
                ?? inv.Target.GetSymbol()) as IMethod;
            if (resolved is null && mr is not null)
                resolved = ResolveMethodFallback(inv, compilation, enclosingNs, usings);
            if (resolved is null && idTarget is not null && compilation is not null
                && inv.GetParent<TypeDeclaration>()?.GetSymbol() is ITypeDefinition enclosingDef)
            {
                foreach (var bt in enclosingDef.GetAllBaseTypes())
                {
                    resolved = bt.GetMethods(m => m.Name == idTarget.Identifier
                        && m.TypeParameters.Count == idTarget.TypeArguments.Count
                        && m.Parameters.Count >= inv.Arguments.Count).FirstOrDefault();
                    if (resolved is not null) break;
                }
            }
            if (resolved is null) continue;
            var def = resolved.MemberDefinition as IMethod ?? resolved;
            if (def.TypeParameters.Count == 0 || def.Parameters.Count < inv.Arguments.Count) continue;

            var hasExplicitNonObjectTypeArg = typeArgs.Count > 0 && typeArgs.All(ta => !IsObjectTypeAst(ta));
            if (hasExplicitNonObjectTypeArg)
            {
                // e.g. Instantiate<NotebookScript>((object)num) or Instantiate<Sub>(Reinterpret<UnityEngine.Object>(x))
                var argList = inv.Arguments.ToList();
                for (var i = 0; i < argList.Count; i++)
                {
                    if (def.Parameters[i].Type is not ITypeParameter tp || tp.Index >= typeArgs.Count) continue;
                    var rawArg = argList[i];
                    var unwrapped = UnwrapParens(rawArg);
                    var taAst = typeArgs.ElementAt(tp.Index);
                    var taType = taAst.Annotation<TypeResolveResult>()?.Type;
                    if (unwrapped is CastExpression { Type: PrimitiveType { Keyword: "object" } } objCast)
                    {
                        var inner = UnwrapParens(objCast.Expression);
                        if (taType is not null && taType.IsReferenceType != true) continue;
                        if (IsKnownValueTypeExpr(inner))
                            rawArg.ReplaceWith(NativeIntrinsicsAst.Reinterpret(taAst.Clone(), inner.Detach()));
                        else
                            rawArg.ReplaceWith(e => new CastExpression(taAst.Clone(), (Expression)e));
                    }
                    else if (unwrapped is InvocationExpression { Arguments.Count: 1, Target: MemberReferenceExpression { MemberName: "Reinterpret", TypeArguments.Count: 1 } reintMr })
                    {
                        var reintTa = reintMr.TypeArguments.First();
                        var reintStr = reintTa.ToString();
                        var taStr = taAst.ToString();
                        if (reintStr == taStr) continue;
                        var reintType = reintTa.Annotation<TypeResolveResult>()?.Type;
                        if (IsObjectTypeAst(reintTa)
                            || (reintType is not null && taType is not null && IsStrictDerivedType(taType, reintType))
                            || reintStr.EndsWith("UnityEngine.Object", StringComparison.Ordinal)
                            || reintStr == "Object")
                        {
                            reintMr.TypeArguments.ReplaceWith([taAst.Clone()]);
                        }
                    }
                }
                continue;
            }

            // No explicit non-object type argument: check constrained reference-type params receiving object/Reinterpret<object>.
            var args = inv.Arguments.ToList();
            for (var i = 0; i < args.Count; i++)
            {
                if (def.Parameters[i].Type is not ITypeParameter tp) continue;
                var constraint = tp.EffectiveBaseClass;
                if (constraint is null || constraint.IsKnownType(KnownTypeCode.Object) || constraint.IsReferenceType != true)
                    continue;
                var constraintAst = typeBuilder.ConvertType(constraint);
                var rawArg = args[i];
                var unwrapped = UnwrapParens(rawArg);
                if (unwrapped is InvocationExpression { Arguments.Count: 1, Target: MemberReferenceExpression { MemberName: "Reinterpret", TypeArguments.Count: 1 } reintMr }
                    && IsObjectTypeAst(reintMr.TypeArguments.First()))
                {
                    reintMr.TypeArguments.ReplaceWith([constraintAst.Clone()]);
                }
                else if (unwrapped is CastExpression { Type: PrimitiveType { Keyword: "object" } } objCast)
                {
                    var inner = UnwrapParens(objCast.Expression);
                    if (IsKnownValueTypeExpr(inner))
                        rawArg.ReplaceWith(NativeIntrinsicsAst.Reinterpret(constraintAst.Clone(), inner.Detach()));
                    else
                        rawArg.ReplaceWith(e => new CastExpression(constraintAst.Clone(), (Expression)e));
                }
                else
                {
                    var argType = unwrapped.Annotation<ResolveResult>()?.Type ?? unwrapped.Annotation<LocalResolveResult>()?.Type;
                    if (argType is not null && argType.IsKnownType(KnownTypeCode.Object))
                        rawArg.ReplaceWith(e => new CastExpression(constraintAst.Clone(), (Expression)e));
                }
                if (typeArgs.Count > tp.Index && IsObjectTypeAst(typeArgs.ElementAt(tp.Index)))
                    typeArgs.ElementAt(tp.Index).ReplaceWith(constraintAst.Clone());
            }
        }
    }

    private static void CastFloatLiteralsAssignedToIntegrals(SyntaxTree tree)
    {
        foreach (var assign in AstWalk.Collect<AssignmentExpression>(tree))
        {
            if (assign.Parent is null || assign.Operator != AssignmentOperatorType.Assign) continue;
            var rhs = UnwrapParens(assign.Right);
            if (rhs is not PrimitiveExpression { Value: float or double } fpLit) continue;
            var targetKw = IntegralKeywordOf(assign.Left);
            if (targetKw is null) continue;
            var isZero = fpLit.Value is float fv ? fv == 0f : fpLit.Value is double dv && dv == 0d;
            if (isZero)
            {
                assign.Right = targetKw switch
                {
                    "long" => new PrimitiveExpression(0L),
                    "ulong" => new PrimitiveExpression(0UL),
                    "uint" => new PrimitiveExpression(0u),
                    _ => new PrimitiveExpression(0),
                };
            }
            else
            {
                assign.Right = new CastExpression(new PrimitiveType(targetKw), fpLit.Detach());
            }
        }

        static string? IntegralKeywordOf(Expression lhs)
        {
            lhs = UnwrapParens(lhs);
            var t = lhs.Annotation<ResolveResult>()?.Type ?? lhs.Annotation<LocalResolveResult>()?.Type;
            if (t is not null)
            {
                var kw = t.GetDefinition()?.KnownTypeCode switch
                {
                    KnownTypeCode.Int32 => "int",
                    KnownTypeCode.UInt32 => "uint",
                    KnownTypeCode.Int64 => "long",
                    KnownTypeCode.UInt64 => "ulong",
                    KnownTypeCode.Int16 => "short",
                    KnownTypeCode.UInt16 => "ushort",
                    KnownTypeCode.Byte => "byte",
                    KnownTypeCode.SByte => "sbyte",
                    _ => null,
                };
                if (kw is not null) return kw;
            }
            if (lhs is not IdentifierExpression id) return null;
            for (AstNode? n = lhs.Parent; n is not null; n = n.Parent)
            {
                if (n is BlockStatement b)
                    foreach (var vds in b.Statements.OfType<VariableDeclarationStatement>())
                        if (vds.Variables.Any(v => v.Name == id.Identifier) && vds.Type is PrimitiveType pt
                            && pt.Keyword is "int" or "uint" or "long" or "ulong" or "short" or "ushort" or "byte" or "sbyte")
                            return pt.Keyword;
                if (n is MethodDeclaration m)
                    return m.Parameters.FirstOrDefault(p => p.Name == id.Identifier)?.Type is PrimitiveType mp
                        && mp.Keyword is "int" or "uint" or "long" or "ulong" or "short" or "ushort" or "byte" or "sbyte" ? mp.Keyword : null;
            }
            return null;
        }
    }

}
