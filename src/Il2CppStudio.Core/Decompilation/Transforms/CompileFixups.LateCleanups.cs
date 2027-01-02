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
    internal static void MarkReturnOverloads(SyntaxTree tree, Lifting.StubAssemblyBuilder stubs, int image)
    {
        AstWalk.Visit<MethodDeclaration>(tree, method =>
        {
            if (!method.Name.StartsWith("__il2cpp_return_", StringComparison.Ordinal)
                || method.GetSymbol() is not IMethod { DeclaringTypeDefinition: { } owner } symbol
                || stubs.ReturnOverloadOriginal(image, owner.ReflectionName, symbol.Name) is not { } original) return;
            method.AddLeadingTrivia(new Comment(
                $" Il2CppStudio: renamed return-only overload of {System.Text.Json.JsonEncodedText.Encode(original)}. Original semantics unresolved.",
                CommentType.SingleLine));
        });
    }

    internal static void ApplyLateCleanups(SyntaxTree tree, ICompilation? compilation = null,
        Il2CppStudio.Core.Metadata.MetadataModel? model = null, Func<ITypeDefinition, bool>? isHiddenIterator = null)
    {
        RewriteLateIntrinsics(tree);
        DropZeroByteCopyBlockUnaligned(tree);
        SanitizeInaccessiblePointerAndByRefNodes(tree);
        SanitizeInvalidGenericArguments(tree, compilation);
        StripRedundantZeroFieldStores(tree);
        CastFixups.RepairUnboundGenericCasts(tree, compilation);
        CastFixups.RetargetInvalidValueCasts(tree, compilation);
        CastFixups.RepairUnconstrainedTypeParameterNullComparisons(tree);
        CastFixups.RetargetArrayStoreCasts(tree);
        DeclareUndeclaredAssignedLocals(tree);
        LocalTypeNarrowing.RetargetStateMachineInterfaceLocals(tree, compilation);
        LocalTypeNarrowing.WidenEnumeratorLocals(tree);
        NarrowUninitializedObjectLocals(tree);
        LocalTypeNarrowing.RewriteStateMachineBackPointerReads(tree, compilation);
        SpellStructNegationAsUnaryMinus(tree);
        RetargetKeyValuePairCasts(tree);
        SpellSwitchLabelsInGoverningType(tree);
        CastFixups.RetargetDelegateCastLambdaParameters(tree);
        BindingRepair.Apply(tree, compilation);
        RewriteMissingCorlibApis(tree, compilation);
        RepairBoolLiteralNullableMembers(tree);
        RepairOutVarUseBeforeDeclaration(tree);
        RetypeErasedOutVars(tree);
        DefiniteAssignment.HoistBypassedDeconstructions(tree);
        RepairCallNativeArguments(tree);
        RepairUndeclaredSiblingLocals(tree, compilation);
        RetypePlaceholderLocalsForExactContexts(tree, compilation);
        RespellUnconvertibleStructConversions(tree, compilation);
        RewriteByRefTypeOf(tree);
        var candidates = AstWalk.Collect<VariableDeclarationStatement>(tree)
            .Where(d => d.Variables.Count == 1)
            .ToList();
        CollapseCrossTypeCoroutineFactories(candidates);
        DeclineHiddenIteratorAllocations(candidates, isHiddenIterator);
        RemoveUnbindableStructLayoutAttributes(tree, compilation);
        StripSpecialNameAttributes(tree);
        MergeDuplicateConstraintClauses(tree);
        QualifyDeclarationTypes(tree);
        // The base initializer is restored on the printed tree after the main
        // pass list, so routed base stores only become foldable here; likewise
        // late passes can mint a bare null against an ambiguous overload.
        FoldBaseConstructorStores(tree, compilation, model);
        CastAmbiguousNullArguments(tree);
        // Late respells can mint a carrier construction in initializer position
        // after the main pass list; decompose it on the printed tree too.
        ReinterpretFixups.FixByRefLikeTypeArguments(tree);
        // Lambda/coroutine reconstruction can mint the bare iterator call
        // after the main pass list; fold uncaptured parameters here too.
        FoldIteratorFactoryStores(tree, compilation);
        // Erased generic collection casts are also minted late; the
        // object-mediated respell gets the final word on the printed tree.
        ErasedCollectionRepairs.CastIncompatibleCollectionMismatches(tree, compilation);
        // Named labels and merged-slot receivers can also be minted by the
        // late passes above, after the main pass list ran; the dropped-zero
        // and default-receiver restorations get the final word here too.
        RestoreDroppedZeroArguments(tree, compilation);
        RestoreDefaultReceiverLocals(tree, compilation);
        // Byref shapes can be minted by any late pass above; final word.
        RepairRefReadonlyAndInAssignments(tree);
        CastFixups.RenameDiscardTypeParameters(tree);
        ShortenGlobalQualification(tree);
    }


    // This pass sees a single output tree and the input metadata. Neither
    // resolves both spellings in the complete emitted compilation (including
    // global aliases from sibling files). Keep the explicit root.
    internal static void ShortenGlobalQualification(SyntaxTree tree)
    {
        if (!Diagnostics.ShapeCounters.Enabled || EnvSwitches.IsOn(EnvSwitches.NoGlobalShortening)) return;
        AstWalk.ForEachNode(tree, static node =>
        {
            if (node is MemberType { IsDoubleColon: true, Target: SimpleType { Identifier: "global" } }
                || node is SimpleType { Identifier: { } text } && text.StartsWith("global::", StringComparison.Ordinal))
                Diagnostics.ShapeCounters.Hit("global-shortening:decline=unproven-binding");
        });
    }

    /// <summary>
    /// An inlined iterator factory allocation whose constructor was inlined away
    /// lifts as <c>IEnumerator obj = RuntimeHelpers.GetUninitializedObject(typeof(_Run_d__1));</c>
    /// followed by a store into a machine-typed local (<c>result = obj;</c>). The
    /// allocation call returns <c>object</c>, so the initializer is CS0266, and the
    /// interface-typed local cannot store into the machine slot either (CS0266
    /// again). The <c>typeof</c> argument proves the allocated type exactly, so
    /// spell the cast the lift had (<c>castclass</c> to the machine) and narrow
    /// the declaration to that type. Narrowing declines when a use needs the
    /// interface spelling itself (member receiver, out/ref argument) or a later
    /// store could hold a different enumerator; the cast alone then remains and
    /// any residual error stays visible. Runs after enumerator widening, which
    /// would otherwise widen the narrowed local back to the interface.
    /// </summary>
    internal static void NarrowUninitializedObjectLocals(SyntaxTree tree)
    {
        static bool IsUninitializedAlloc(Expression? expr, out AstType allocType)
        {
            allocType = null!;
            if (expr is InvocationExpression
                {
                    Target: MemberReferenceExpression { MemberName: "GetUninitializedObject" },
                    Arguments.Count: 1,
                } inv
                && inv.Arguments.Single() is TypeOfExpression { Type: { } type })
            {
                allocType = type;
                return true;
            }
            return false;
        }

        static string LastSegment(string printed)
        {
            var name = printed.Replace("global::", "", StringComparison.Ordinal);
            var generic = name.IndexOf('<');
            if (generic >= 0) name = name[..generic];
            var dot = name.LastIndexOf('.');
            return dot >= 0 ? name[(dot + 1)..] : name;
        }

        foreach (var decl in AstWalk.Collect<VariableDeclarationStatement>(tree).ToList())
        {
            if (decl.Variables.Count != 1) continue;
            var variable = decl.Variables.Single();
            if (!IsUninitializedAlloc(variable.Initializer, out var allocType)) continue;
            var declaredName = LastSegment(decl.Type.ToString());
            if (declaredName is "object" or "Object" or "var") continue;

            var initializer = variable.Initializer!.Detach();
            variable.Initializer = new CastExpression(allocType.Clone(), initializer);

            // Only the enumerator-interface declaration narrows: the machine
            // implements that interface, so every remaining use that bound
            // against the interface still binds against the machine, while a
            // store into a machine slot starts binding too.
            if (declaredName is not ("IEnumerator" or "IEnumerable")) continue;
            if (!LastSegment(allocType.ToString()).Contains("d__", StringComparison.Ordinal)) continue;
            var body = decl.Ancestors.OfType<MethodDeclaration>().FirstOrDefault()?.Body
                ?? decl.Ancestors.OfType<ConstructorDeclaration>().FirstOrDefault()?.Body
                ?? decl.Ancestors.OfType<Accessor>().FirstOrDefault()?.Body;
            if (body is null) continue;
            var name = variable.Name;
            if (AstWalk.Collect<VariableDeclarationStatement>(body)
                    .Any(other => other != decl && other.Variables.Any(v => v.Name == name)))
                continue;

            var decline = false;
            foreach (var id in AstWalk.Collect<IdentifierExpression>(body))
            {
                if (id.Identifier != name || id.Ancestors.Contains(decl)) continue;
                AstNode node = id;
                while (node.Parent is ParenthesizedExpression paren) node = paren;
                switch (node.Parent)
                {
                    case MemberReferenceExpression member when ReferenceEquals(member.Target, node):
                    case DirectionExpression:
                        decline = true;
                        break;
                    case AssignmentExpression assign when ReferenceEquals(assign.Left, node):
                        var right = assign.Right;
                        if (right is NullReferenceExpression or DefaultValueExpression) break;
                        if (right is CastExpression cast
                            && cast.Type.ToString() == allocType.ToString()) break;
                        if (IsUninitializedAlloc(right, out var storeAlloc)
                            && storeAlloc.ToString() == allocType.ToString()) break;
                        if (right is IdentifierExpression source
                            && AstWalk.Collect<VariableDeclarationStatement>(body)
                                .Any(d => d.Type.ToString() == allocType.ToString()
                                    && d.Variables.Any(v => v.Name == source.Identifier))) break;
                        decline = true;
                        break;
                }
                if (decline) break;
            }
            if (!decline) decl.Type = allocType.Clone();
        }

        // The same allocation stored into an existing local or returned:
        // the cast to the typeof type is the conversion the lift had.
        foreach (var assign in AstWalk.Collect<AssignmentExpression>(tree).ToList())
        {
            if (assign.Operator != AssignmentOperatorType.Assign) continue;
            if (!IsUninitializedAlloc(assign.Right, out var allocType)) continue;
            if (assign.Left is not IdentifierExpression left) continue;
            var body = assign.Ancestors.OfType<MethodDeclaration>().FirstOrDefault()?.Body
                ?? assign.Ancestors.OfType<ConstructorDeclaration>().FirstOrDefault()?.Body
                ?? assign.Ancestors.OfType<Accessor>().FirstOrDefault()?.Body;
            if (body is null) continue;
            var targetDecl = AstWalk.Collect<VariableDeclarationStatement>(body)
                .FirstOrDefault(d => d.Variables.Any(v => v.Name == left.Identifier));
            if (targetDecl is null) continue;
            if (LastSegment(targetDecl.Type.ToString()) is "object" or "Object" or "var") continue;
            var right = assign.Right.Detach();
            assign.Right = new CastExpression(allocType.Clone(), right);
        }
        foreach (var ret in AstWalk.Collect<ReturnStatement>(tree).ToList())
        {
            if (!IsUninitializedAlloc(ret.Expression, out var allocType)) continue;
            var expression = ret.Expression!.Detach();
            ret.Expression = new CastExpression(allocType.Clone(), expression);
        }
    }

    /// <summary>
    /// The decompiler synthesizes <c>[StructLayout]</c> from metadata layout flags even when
    /// the reference corlib was stripped of <c>StructLayoutAttribute</c> itself (CS0246) —
    /// exactly the compiler-generated static-array-init structs. When the compilation cannot
    /// bind the attribute type, drop the synthesized attribute; the layout it described is
    /// already unrecoverable data-blob residue, not semantics the output can keep.
    /// </summary>
    internal static void RemoveUnbindableStructLayoutAttributes(SyntaxTree tree, ICompilation? compilation)
    {
        static bool IsAttr(ICSharpCode.Decompiler.CSharp.Syntax.Attribute attr, string shortName)
        {
            var name = attr.Type?.ToString() ?? "";
            return name == shortName || name == shortName + "Attribute"
                || name.EndsWith("." + shortName, StringComparison.Ordinal)
                || name.EndsWith("." + shortName + "Attribute", StringComparison.Ordinal);
        }
        // [FieldOffset] members prove explicit layout: the attribute is only
        // legal on an explicit-layout type, and the offsets describe the
        // union. When the layout attribute itself was lost (or would be
        // dropped below), restore it instead of emitting CS0636.
        foreach (var type in AstWalk.Collect<TypeDeclaration>(tree))
        {
            var hasFieldOffset = type.Members
                .SelectMany(m => m.Attributes)
                .SelectMany(section => section.Attributes)
                .Any(attr => IsAttr(attr, "FieldOffset"));
            if (!hasFieldOffset) continue;
            var hasLayout = type.Attributes
                .SelectMany(section => section.Attributes)
                .Any(attr => IsAttr(attr, "StructLayout"));
            if (hasLayout) continue;
            static MemberType InteropType(string name) => new MemberType(
                new MemberType(new MemberType(new SimpleType("System"), "Runtime"), "InteropServices"), name);
            var layout = new ICSharpCode.Decompiler.CSharp.Syntax.Attribute { Type = InteropType("StructLayout") };
            layout.Arguments.Add(new MemberReferenceExpression(
                new TypeReferenceExpression(InteropType("LayoutKind")), "Explicit"));
            if (type.Attributes.FirstOrDefault() is { } firstSection)
                type.Attributes.InsertBefore(firstSection, new AttributeSection(layout));
            else
                type.Attributes.Add(new AttributeSection(layout));
        }
        if (compilation is not null
            && compilation.FindType(new FullTypeName("System.Runtime.InteropServices.StructLayoutAttribute")).Kind != TypeKind.Unknown)
            return;
        foreach (var section in AstWalk.Collect<AttributeSection>(tree))
        {
            foreach (var attr in section.Attributes.ToList())
            {
                var name = attr.Type?.ToString() ?? "";
                if (name is not ("StructLayout" or "StructLayoutAttribute")
                    && !name.EndsWith(".StructLayout", StringComparison.Ordinal)
                    && !name.EndsWith(".StructLayoutAttribute", StringComparison.Ordinal))
                    continue;
                // Explicit layout is load-bearing beside [FieldOffset]
                // members: dropping it trades CS0246 for CS0636 and loses
                // the union the offsets describe. Keep it; only the
                // sequential/auto forms are safe to drop.
                if (attr.Arguments.Any(a => a.ToString().Contains("Explicit", StringComparison.Ordinal)))
                    continue;
                // The enum argument may print as its numeric value when the
                // reference corlib cannot bind LayoutKind; a [FieldOffset]
                // member on the same type still proves explicit layout.
                if (section.Parent is TypeDeclaration owner
                    && owner.Members.SelectMany(m => m.Attributes)
                        .SelectMany(sec => sec.Attributes)
                        .Any(a => IsAttr(a, "FieldOffset")))
                    continue;
                attr.Remove();
            }
            if (section.Attributes.Count == 0 && section.Parent is not null)
                section.Remove();
        }
    }

    // ILSpy materializes metadata flags as attributes even in stripped
    // reference sets. An unrelated attribute can have the same short name.
    internal static void StripSpecialNameAttributes(SyntaxTree tree)
    {
        const string ns = "System.Runtime.CompilerServices.";
        foreach (var section in AstWalk.Collect<AttributeSection>(tree))
        {
            foreach (var attr in section.Attributes.ToList())
            {
                var name = attr.Type?.ToString() ?? "";
                if (name.StartsWith("global::", StringComparison.Ordinal)) name = name[8..];
                var leaf = name[(name.LastIndexOf('.') + 1)..];
                if (leaf.EndsWith("Attribute", StringComparison.Ordinal)) leaf = leaf[..^9];
                if (leaf is not ("SpecialName" or "IndexerName")) continue;
                var resolved = attr.Type?.Annotation<TypeResolveResult>()?.Type.GetDefinition()
                    ?? (attr.GetSymbol() as IMethod)?.DeclaringTypeDefinition;
                if ((resolved is not null && resolved.FullName != ns + leaf + "Attribute")
                    || (name.Contains('.') && !name.StartsWith(ns, StringComparison.Ordinal)))
                {
                    Diagnostics.ShapeCounters.Hit("declaration-attribute:declined:other-type");
                    continue;
                }
                if (leaf == "SpecialName")
                {
                    if (attr.Arguments.Count != 0 || section.Parent?.GetSymbol() is not IMethod method
                        || method.ParentModule?.MetadataFile is not { } file
                        || method.MetadataToken.Kind != System.Reflection.Metadata.HandleKind.MethodDefinition
                        || method.MetadataToken.IsNil
                        || (file.Metadata.GetMethodDefinition((System.Reflection.Metadata.MethodDefinitionHandle)method.MetadataToken)
                            .Attributes & System.Reflection.MethodAttributes.SpecialName) == 0)
                    {
                        Diagnostics.ShapeCounters.Hit("declaration-attribute:declined:flag");
                        continue;
                    }
                    Diagnostics.ShapeCounters.Hit("declaration-attribute:special-name");
                }
                else
                {
                    if (section.Parent is not IndexerDeclaration indexer
                        || attr.Arguments.Count != 1 || attr.Arguments.First() is not PrimitiveExpression { Value: string original }
                        || indexer.GetSymbol() is not IProperty property || property.Name != original)
                    {
                        Diagnostics.ShapeCounters.Hit("declaration-attribute:declined:indexer");
                        continue;
                    }
                    indexer.AddLeadingTrivia(new Comment(" Il2CppStudio: metadata indexer name "
                        + System.Text.Json.JsonEncodedText.Encode(original), CommentType.SingleLine));
                    Diagnostics.ShapeCounters.Hit("declaration-attribute:indexer-name");
                }
                attr.Remove();
            }
            if (section.Attributes.Count == 0 && section.Parent is not null)
                section.Remove();
        }
    }

    /// <summary>
    /// Two <c>where</c> clauses for one type parameter is CS0409; the
    /// constraints are conjunctive, so merging them into one clause is the
    /// same declaration.
    /// </summary>
    private static void MergeDuplicateConstraintClauses(SyntaxTree tree)
    {
        foreach (var declaration in AstWalk.Collect<EntityDeclaration>(tree))
        {
            var clauses = declaration switch
            {
                TypeDeclaration t => t.Constraints,
                MethodDeclaration m => m.Constraints,
                _ => null,
            };
            if (clauses is null || clauses.Count < 2) continue;
            var byParameter = new Dictionary<string, Constraint>(StringComparer.Ordinal);
            foreach (var clause in clauses.ToList())
            {
                var typeParameterName = clause.TypeParameter?.Identifier;
                if (string.IsNullOrEmpty(typeParameterName)) continue;
                if (!byParameter.TryGetValue(typeParameterName, out var first))
                {
                    byParameter[typeParameterName] = clause;
                    continue;
                }
                foreach (var constraint in clause.BaseTypes.ToList())
                    first.BaseTypes.Add(constraint.Detach());
                clause.Remove();
            }
        }
    }

    /// <summary>
    /// <c>CallNative(name, a0..a3)</c> takes <c>long</c> slots. A by-ref
    /// wrapper around a native handle (<c>ref handle</c>, CS1503) or a bare
    /// <c>IntPtr</c>/interface value in a slot does not bind; the bits are
    /// what the native call received, so spell the conversion the lift had:
    /// explicit cast for <c>IntPtr</c>, reinterpretation for a reference.
    /// </summary>
    internal static void RepairCallNativeArguments(SyntaxTree tree)
    {
        foreach (var inv in AstWalk.Collect<InvocationExpression>(tree))
        {
            if (inv.Parent is null) continue;
            if (inv.Target is not MemberReferenceExpression { MemberName: "CallNative" }) continue;
            var args = inv.Arguments.ToList();
            for (var i = 1; i < args.Count; i++)
            {
                var arg = args[i];
                if (arg is DirectionExpression dir)
                {
                    var inner = dir.Expression.Detach();
                    arg.ReplaceWith(IsNativeHandleExpr(inner)
                        ? new CastExpression(new PrimitiveType("long"), inner)
                        : NativeIntrinsicsAst.Reinterpret(new PrimitiveType("long"), inner));
                }
                else if (IsNativeHandleExpr(UnwrapParens(arg)))
                {
                    arg.ReplaceWith(new CastExpression(new PrimitiveType("long"), arg.Detach()));
                }
                else if (UnwrapParens(arg).Annotation<ResolveResult>()?.Type is { IsReferenceType: true } refType
                    && !refType.IsKnownType(KnownTypeCode.String))
                {
                    arg.ReplaceWith(NativeIntrinsicsAst.Reinterpret(new PrimitiveType("long"), arg.Detach()));
                }
            }
        }

        static bool IsNativeHandleExpr(Expression expr)
        {
            var type = expr.Annotation<ResolveResult>()?.Type ?? expr.Annotation<LocalResolveResult>()?.Type;
            if (type is not null)
                return type.IsKnownType(KnownTypeCode.IntPtr) || type.IsKnownType(KnownTypeCode.UIntPtr);
            if (expr is not IdentifierExpression id) return false;
            for (AstNode? n = expr.Parent; n is not null; n = n.Parent)
            {
                if (n is BlockStatement b)
                    foreach (var vds in b.Statements.OfType<VariableDeclarationStatement>())
                        if (vds.Variables.Any(v => v.Name == id.Identifier))
                            return vds.Type is SimpleType { Identifier: "IntPtr" or "UIntPtr" }
                                or PrimitiveType { Keyword: "nint" or "nuint" };
                if (n is MethodDeclaration m)
                    return m.Parameters.FirstOrDefault(p => p.Name == id.Identifier)?.Type
                        is SimpleType { Identifier: "IntPtr" or "UIntPtr" }
                        or PrimitiveType { Keyword: "nint" or "nuint" };
            }
            return false;
        }
    }

    /// <summary>
    /// A read of a numbered local that was never declared (a <c>value5</c> beside
    /// a declared <c>value2</c>, CS0103): the declaration was lost, not the
    /// value. Declare it at the top of the enclosing body with the siblings'
    /// agreed type and a visible native placeholder initializer — inventing a
    /// default or renaming the read to a sibling would fabricate semantics.
    /// Sibling disagreement declines: the type is then not proven.
    /// Every declaration form counts, with its real scope: parameters
    /// (including lambda/anonymous-method/local-function), block, for, foreach,
    /// using and fixed declarations, catch variables, out/ref and pattern
    /// designations (including tuple deconstruction), and query variables. A
    /// read inside any such scope is declared and never gets a placeholder —
    /// a placeholder at body top would shadow-illegally collide with the real
    /// declaration (CS0128/CS0136) and cascade. When only out-of-scope reads
    /// are lost, they move to a fresh placeholder name for the same reason.
    /// The siblings' type is also cross-checked against each consuming
    /// context; a proven disagreement declines instead of minting a
    /// placeholder whose type breaks every use.
    /// </summary>
    /// <summary>
    /// Three byref shapes the printer spells in ways C# rejects:
    /// a write-barrier reload assigns a <c>ref readonly</c> local its own
    /// ref target again (<c>reference = help;</c>, CS0131) — an identity
    /// reload, so the statement drops; a plain <c>ref</c> local bound to a
    /// <c>ref readonly</c> local (CS1510) that is only read becomes a
    /// plain copy;
    /// and an <c>in</c> parameter the body assigns (CS8331) proves the
    /// original worked on a copy, so a local copy is declared first and
    /// body uses move to it, preserving the parameter name for named
    /// arguments and the calling convention. A ref assignment to a
    /// plain local (CS8373) unwraps to a value copy. A generic call carrying both an erased null
    /// <c>System.Type</c> placeholder and a named argument for the next
    /// parameter (CS1744) drops the placeholder: the type argument
    /// already supplies the type.
    /// </summary>
    internal static void RepairRefReadonlyAndInAssignments(SyntaxTree tree)
    {
        foreach (var inv in AstWalk.Collect<InvocationExpression>(tree))
        {
            if (EnvSwitches.IsOn(EnvSwitches.NoErasedPlaceholderDrop)) break;
            var typeArgCount = inv.Target switch
            {
                MemberReferenceExpression mr => mr.TypeArguments.Count,
                IdentifierExpression id => id.TypeArguments.Count,
                _ => 0,
            };
            // The placeholder drops only with resolved-target proof: the
            // callee's first parameter is not System.Type, so a genuine
            // first argument of that type is never removed. Without a
            // resolved target the shape is unproven and stays.
            var resolved = inv.Annotation<InvocationResolveResult>()?.Member as IMethod
                ?? (inv.Target as MemberReferenceExpression)?.Annotation<MemberResolveResult>()?.Member as IMethod;
            if (typeArgCount >= 1
                && resolved is not null
                && resolved.Parameters.Count >= 1
                && inv.Arguments.ElementAtOrDefault(1) is NamedArgumentExpression namedSecond
                && resolved.Parameters[0].Name == namedSecond.Name
                && resolved.Parameters[0].Type.FullName != "System.Type"
                && inv.Arguments.Count >= 2
                && inv.Arguments.ElementAt(1) is NamedArgumentExpression
                && UnwrapParens(inv.Arguments.First()) is CastExpression cast
                && cast.Type.ToString().EndsWith("System.Type", StringComparison.Ordinal)
                && UnwrapParens(cast.Expression) is NullReferenceExpression
                    or PrimitiveExpression { Value: null })
            {
                inv.Arguments.First().Remove();
                FixupCounters.RecordApplied("ErasedPlaceholderDrop.TypeSlot");
            }
            // An erased generic placeholder cast around null spells the
            // shared-body instantiation (List<object>) where the call
            // needs the concrete one (List<Widget>, CS1503). When the
            // call value is consumed, the placeholder is an extra
            // argument the returning overload does not take (the void
            // list-filling overload would bind instead, CS0029), so it
            // drops entirely; in statement position null itself converts
            // to the parameter type, so only the cast drops.
            var argList = inv.Arguments.ToList();
            for (var argIndex = 0; argIndex < argList.Count; argIndex++)
            {
                var arg = argList[argIndex];
                var value = arg is NamedArgumentExpression named ? named.Expression : arg;
                if (UnwrapParens(value) is CastExpression erasedCast
                    && UnwrapParens(erasedCast.Expression) is NullReferenceExpression
                        or PrimitiveExpression { Value: null }
                    && erasedCast.Type.DescendantsAndSelf.OfType<AstType>()
                        .Any(t => t.ToString() is "object" or "System.Object")
                    && erasedCast.Type.ToString().Contains('<'))
                {
                    if (!IsProvenErasedPlaceholder(resolved, arg, argIndex, erasedCast))
                    {
                        FixupCounters.RecordDeclined(
                            "ErasedPlaceholderDrop.Generic", FixupDeclineReason.NoWitness);
                        continue;
                    }
                    FixupCounters.RecordApplied("ErasedPlaceholderDrop.Generic");
                    if (inv.Parent is not ExpressionStatement
                        && arg is not NamedArgumentExpression
                        && (argIndex >= resolved!.Parameters.Count
                            || resolved!.ReturnType.IsKnownType(KnownTypeCode.Void)))
                        arg.Remove();
                    else if (arg is NamedArgumentExpression namedArg)
                        namedArg.Expression = new NullReferenceExpression();
                    else
                        arg.ReplaceWith(new NullReferenceExpression());
                }
            }
        }

        // Parameter-shape proof that a generic-object null cast is an
        // erased placeholder rather than a genuine argument: the
        // argument is extra (beyond the resolved parameter list), or
        // the resolved parameter is the same generic definition
        // instantiated with a non-object type argument. A parameter
        // genuinely typed with object type arguments, or an unresolved
        // target, declines.
        static bool IsProvenErasedPlaceholder(
            IMethod? resolved, Expression arg, int argIndex, CastExpression erasedCast)
        {
            if (resolved is null) return false;
            IParameter? parameter;
            if (arg is NamedArgumentExpression { Name: { } argName })
                parameter = resolved.Parameters.FirstOrDefault(p => p.Name == argName);
            else if (argIndex < resolved.Parameters.Count)
                parameter = resolved.Parameters[argIndex];
            else
                // Extra argument is placeholder proof only when no
                // params array could genuinely absorb it.
                return resolved.Parameters.All(p => !p.IsParams);
            if (parameter is null) return false;
            var castText = erasedCast.Type.ToString();
            var castDefText = castText[..castText.IndexOf('<')];
            var castDef = castDefText.Split('.').Last();
            if (parameter.Type is not ParameterizedType parameterized
                || parameterized.GetDefinition() is not { } paramDef
                || paramDef.Name != castDef
                || (castDefText.Contains('.')
                    && paramDef.FullName != castDefText))
                return false;
            // Positional proof: every object type argument in the cast
            // is instantiated concretely in the parameter, and every
            // concrete cast argument matches. A parameter genuinely
            // typed Dictionary<string, object> therefore declines.
            var castArgs = erasedCast.Type switch
            {
                MemberType memberType => memberType.TypeArguments.ToList(),
                SimpleType simpleType => simpleType.TypeArguments.ToList(),
                _ => [],
            };
            if (castArgs.Count != parameterized.TypeArguments.Count)
                return false;
            for (var i = 0; i < castArgs.Count; i++)
            {
                var castArg = castArgs[i].ToString();
                var paramArg = parameterized.TypeArguments[i];
                if (castArg is "object" or "System.Object")
                {
                    if (paramArg.IsKnownType(KnownTypeCode.Object))
                        return false;
                }
                else if (castArg.Contains('.')
                    ? paramArg.FullName != castArg
                    : paramArg.Name != castArg)
                    return false;
            }
            return true;
        }

        var bodies = new List<(BlockStatement Body, IEnumerable<ParameterDeclaration> Parameters)>();
        foreach (var m in AstWalk.Collect<MethodDeclaration>(tree))
            if (m.Body is { } b) bodies.Add((b, m.Parameters));
        foreach (var c in AstWalk.Collect<ConstructorDeclaration>(tree))
            if (c.Body is { } b) bodies.Add((b, c.Parameters));
        foreach (var o in AstWalk.Collect<OperatorDeclaration>(tree))
            if (o.Body is { } b) bodies.Add((b, o.Parameters));

        // Name-keyed matching must not cross a nested lambda, anonymous
        // method or local-function boundary: a shadowed name there is a
        // different storage. Captured uses keep the outer name, which is
        // the conservative spelling.
        static bool InOwnScope(AstNode node, BlockStatement body)
        {
            for (var ancestor = node.Parent; ancestor is not null && ancestor != body;
                 ancestor = ancestor.Parent)
                if (ancestor is LambdaExpression or AnonymousMethodExpression
                    or LocalFunctionDeclarationStatement)
                    return false;
            return true;
        }

        foreach (var (body, parameters) in bodies)
        {
            var refReadonly = new Dictionary<string, string?>(StringComparer.Ordinal);
            foreach (var decl in body.Descendants.OfType<VariableDeclarationStatement>()
                         .Where(d => InOwnScope(d, body)))
            {
                if (decl.Type is not ComposedType { HasRefSpecifier: true } composed
                    && !decl.Modifiers.HasFlag(Modifiers.Ref)) continue;
                foreach (var variable in decl.Variables)
                {
                    var target = variable.Initializer is DirectionExpression { FieldDirection: FieldDirection.Ref } dir
                        && UnwrapParens(dir.Expression) is IdentifierExpression targetId
                        ? targetId.Identifier
                        : null;
                    // A ref local bound to an in parameter is ref-readonly
                    // in effect whether or not the readonly modifier
                    // survived printing.
                    if (decl.Modifiers.HasFlag(Modifiers.Readonly)
                        || decl.Type is ComposedType { HasReadOnlySpecifier: true }
                        || (target is not null && parameters.Any(par =>
                            par.Name == target
                            && par.ParameterModifier == ReferenceKind.In)))
                        refReadonly[variable.Name] = target;
                    else if (target is not null && refReadonly.ContainsKey(target)
                             && decl.Variables.Count == 1
                             // A snapshot copy diverges from ref-view
                             // semantics if the alias is written through
                             // (assignment, increment, member assignment,
                             // ref/out passing) or the target storage is
                             // reassigned after the binding.
                             && !body.Descendants.OfType<IdentifierExpression>()
                                 .Where(id => InOwnScope(id, body))
                                 .Any(id => (id.Identifier == variable.Name
                                         && ((id.Parent is AssignmentExpression assign && assign.Left == id)
                                             || id.Parent is DirectionExpression
                                             || (id.Parent is UnaryOperatorExpression unary
                                                 && unary.Operator is UnaryOperatorType.Increment
                                                     or UnaryOperatorType.Decrement
                                                     or UnaryOperatorType.PostIncrement
                                                     or UnaryOperatorType.PostDecrement)
                                             || (id.Parent is MemberReferenceExpression memberRef
                                                 && memberRef.Target == id
                                                 && memberRef.Parent is AssignmentExpression memberAssign
                                                 && memberAssign.Left == memberRef)))
                                     || (id.Identifier == target
                                         && id.Parent is AssignmentExpression targetAssign
                                         && targetAssign.Left == id
                                         // The identity reload of the
                                         // ref-readonly local itself is
                                         // not a target reassignment.
                                         && !(refReadonly.TryGetValue(target, out var reloadTarget)
                                             && targetAssign.Right is IdentifierExpression reloadRight
                                             && reloadRight.Identifier == reloadTarget))))
                    {
                        // A plain ref local cannot bind a ref-readonly
                        // local (CS1510), and the printer spells the
                        // readonly modifier in an order C# rejects here.
                        // The alias is only read, so a plain copy of the
                        // value preserves every use.
                        decl.Modifiers &= ~Modifiers.Ref;
                        if (decl.Type is ComposedType refType)
                            decl.Type = refType.BaseType.Clone();
                        variable.Initializer = new IdentifierExpression(target);
                    }
                }
            }
            if (refReadonly.Count > 0)
                foreach (var statement in body.Descendants.OfType<ExpressionStatement>()
                             .Where(st => InOwnScope(st, body)).ToList())
                {
                    if (statement.Expression is AssignmentExpression
                        {
                            Left: IdentifierExpression left,
                            Right: IdentifierExpression right,
                        }
                        && refReadonly.TryGetValue(left.Identifier, out var target)
                        && target == right.Identifier)
                        statement.Remove();
                }

            foreach (var parameter in parameters
                         .Where(p => p.ParameterModifier == ReferenceKind.In).ToList())
            {
                var assigned = body.Descendants.OfType<IdentifierExpression>()
                    .Where(id => InOwnScope(id, body))
                    .Any(id => id.Identifier == parameter.Name
                        && ((id.Parent is AssignmentExpression assign && assign.Left == id)
                            || (id.Parent is UnaryOperatorExpression unary
                                && unary.Operator is UnaryOperatorType.Increment
                                    or UnaryOperatorType.Decrement
                                    or UnaryOperatorType.PostIncrement
                                    or UnaryOperatorType.PostDecrement)
                            || (id.Parent is DirectionExpression direction
                                && direction.FieldDirection is FieldDirection.Ref or FieldDirection.Out
                                && direction.Parent is InvocationExpression)));
                if (!assigned) continue;
                var taken = body.Descendants.OfType<IdentifierExpression>()
                    .Select(id => id.Identifier).ToHashSet(StringComparer.Ordinal);
                var fresh = parameter.Name + "_copy";
                var suffix = 1;
                while (taken.Contains(fresh)) fresh = parameter.Name + "_copy" + suffix++;
                var copy = new VariableDeclarationStatement(
                    parameter.Type!.Clone(), fresh, new IdentifierExpression(parameter.Name!));
                foreach (var id in body.Descendants.OfType<IdentifierExpression>()
                             .Where(id => InOwnScope(id, body)
                                 && id.Identifier == parameter.Name).ToList())
                    id.Identifier = fresh;
                if (body.Statements.FirstOrDefault() is { } first)
                    body.Statements.InsertBefore(first, copy);
                else
                    body.Statements.Add(copy);
            }

            var plainLocals = body.Descendants.OfType<VariableDeclarationStatement>()
                .Where(d => InOwnScope(d, body)
                    && !d.Modifiers.HasFlag(Modifiers.Ref)
                    && d.Type is not ComposedType { HasRefSpecifier: true })
                .SelectMany(d => d.Variables.Select(v => v.Name))
                .Concat(parameters.Where(p => p.ParameterModifier == ReferenceKind.None)
                    .Select(p => p.Name!))
                .ToHashSet(StringComparer.Ordinal);
            foreach (var assign in body.Descendants.OfType<AssignmentExpression>()
                         .Where(a => InOwnScope(a, body)).ToList())
            {
                if (assign.Left is IdentifierExpression lhs
                    && plainLocals.Contains(lhs.Identifier)
                    && UnwrapParens(assign.Right) is DirectionExpression
                        { FieldDirection: FieldDirection.Ref } direction)
                    assign.Right = direction.Expression.Detach();
            }

        }
    }

    /// <summary>
    /// A second loop over the same collection reuses the iteration slot: the
    /// decompiler uniquifies its declaration (<c>foreach (Material material3
    /// in materials)</c>, because an earlier loop already declared
    /// <c>material</c>) but the body reads keep the slot's original name
    /// (<c>material.HasProperty(...)</c>), which names nothing in that scope
    /// (CS0103). The read sits inside exactly one numbered iteration
    /// variable whose stem it spells, and no in-scope declaration, parameter
    /// or member carries the stem, so the iteration variable is the only
    /// storage it can mean: retarget the read to it. Writes decline (the
    /// iteration variable is read-only), as do reads an inner declaration
    /// could bind and reads whose proven type disagrees with the iteration
    /// type.
    /// </summary>
    private static void RetargetNumberedForeachVariableReads(SyntaxTree tree)
    {
        foreach (var loop in AstWalk.Collect<ForeachStatement>(tree))
        {
            if (loop.VariableDesignation is not SingleVariableDesignation designation) continue;
            var declaredName = designation.Identifier;
            var stem = declaredName.TrimEnd('0', '1', '2', '3', '4', '5', '6', '7', '8', '9');
            if (stem.Length == 0 || stem.Length == declaredName.Length) continue;
            if (loop.EmbeddedStatement is not { } embedded) continue;

            // The numbering only happens because the stem is declared
            // elsewhere in the body; without that witness the numbered name
            // may be the original and the stem read a different lost local.
            var entity = loop.Ancestors.FirstOrDefault(a =>
                a is MethodDeclaration or ConstructorDeclaration or OperatorDeclaration or Accessor or DestructorDeclaration);
            if (entity is null) continue;
            IEnumerable<ParameterDeclaration> parameters = entity switch
            {
                MethodDeclaration m => m.Parameters,
                ConstructorDeclaration c => c.Parameters,
                OperatorDeclaration o => o.Parameters,
                _ => [],
            };
            if (parameters.Any(p => p.Name == stem)) continue;
            var stemDeclaredElsewhere =
                AstWalk.Collect<VariableInitializer>(entity, v => v.Name == stem).Count > 0
                || AstWalk.Collect<SingleVariableDesignation>(entity,
                    d => d.Identifier == stem && !embedded.Ancestors.Contains(d) && d != designation).Count > 0
                || AstWalk.Collect<CatchClause>(entity, c => c.VariableName == stem).Count > 0;
            if (!stemDeclaredElsewhere) continue;
            var typeDecl = entity.Ancestors.OfType<TypeDeclaration>().FirstOrDefault();
            if (typeDecl is not null && typeDecl.Members.Any(m => m.Name == stem)) continue;

            foreach (var use in AstWalk.Collect<IdentifierExpression>(embedded, id => id.Identifier == stem))
            {
                if (use.Annotation<MemberResolveResult>() is not null
                    || use.Annotation<TypeResolveResult>() is not null) continue;
                // A write cannot mean the read-only iteration variable.
                if (use.Parent is AssignmentExpression assign && assign.Left == use) continue;
                if (use.Parent is DirectionExpression) continue;
                if (use.Parent is UnaryOperatorExpression
                    { Operator: UnaryOperatorType.Increment or UnaryOperatorType.Decrement
                        or UnaryOperatorType.PostIncrement or UnaryOperatorType.PostDecrement }) continue;
                // An inner declaration of the stem (or of another numbered
                // variant) between the read and this loop could bind it.
                var shadowed = false;
                for (AstNode? node = use.Parent; node is not null && node != loop; node = node.Parent)
                {
                    shadowed = node switch
                    {
                        BlockStatement block => block.Statements.OfType<VariableDeclarationStatement>()
                            .Any(d => d.Variables.Any(v => v.Name == stem)),
                        ForeachStatement inner => inner.VariableDesignation is SingleVariableDesignation innerDesignation
                            && (innerDesignation.Identifier == stem
                                || innerDesignation.Identifier.TrimEnd('0', '1', '2', '3', '4', '5', '6', '7', '8', '9') == stem),
                        ForStatement forLoop => forLoop.Initializers.OfType<VariableDeclarationStatement>()
                            .Any(d => d.Variables.Any(v => v.Name == stem)),
                        CatchClause clause => clause.VariableName == stem,
                        LambdaExpression lambda => lambda.Parameters.Any(p => p.Name == stem),
                        AnonymousMethodExpression anon => anon.Parameters.Any(p => p.Name == stem),
                        _ => false,
                    };
                    if (shadowed) break;
                }
                if (shadowed) continue;
                // A pattern/out designation of the stem inside the loop body
                // could be the declaration the read binds to.
                if (AstWalk.Collect<SingleVariableDesignation>(embedded, d => d.Identifier == stem).Count > 0)
                    continue;
                var useType = use.Annotation<ResolveResult>()?.Type
                    ?? use.Annotation<LocalResolveResult>()?.Type;
                var loopType = loop.VariableType?.Annotation<TypeResolveResult>()?.Type;
                if (useType is { Kind: not TypeKind.Unknown } && loopType is { Kind: not TypeKind.Unknown }
                    && useType.FullName != loopType.FullName) continue;
                use.Identifier = declaredName;
            }
        }
    }

    internal static void RepairUndeclaredSiblingLocals(SyntaxTree tree, ICompilation? compilation = null)
    {
        RetargetNumberedForeachVariableReads(tree);
        var bodies = new List<(BlockStatement Body, IEnumerable<ParameterDeclaration> Parameters, AstNode Root)>();
        foreach (var m in AstWalk.Collect<MethodDeclaration>(tree))
            if (m.Body is { } b) bodies.Add((b, m.Parameters, m));
        foreach (var c in AstWalk.Collect<ConstructorDeclaration>(tree))
            if (c.Body is { } b) bodies.Add((b, c.Parameters, c));
        foreach (var o in AstWalk.Collect<OperatorDeclaration>(tree))
            if (o.Body is { } b) bodies.Add((b, o.Parameters, o));
        foreach (var a in AstWalk.Collect<Accessor>(tree))
            if (a.Body is { } b)
            {
                // Setter/adder/remover bodies bind the implicit `value`
                // parameter (and indexer parameters); without registering
                // them a lost-local placeholder named `value` collides
                // with the parameter (CS0136).
                var parameters = new List<ParameterDeclaration>();
                switch (a.Parent)
                {
                    case PropertyDeclaration property when property.Setter == a:
                        parameters.Add(new ParameterDeclaration { Type = property.ReturnType.Clone(), Name = "value" });
                        break;
                    case IndexerDeclaration indexer:
                        parameters.AddRange(indexer.Parameters);
                        if (indexer.Setter == a)
                            parameters.Add(new ParameterDeclaration { Type = indexer.ReturnType.Clone(), Name = "value" });
                        break;
                    case CustomEventDeclaration eventDecl when eventDecl.AddAccessor == a || eventDecl.RemoveAccessor == a:
                        parameters.Add(new ParameterDeclaration { Type = eventDecl.ReturnType.Clone(), Name = "value" });
                        break;
                }
                bodies.Add((b, parameters, a));
            }
        foreach (var d in AstWalk.Collect<DestructorDeclaration>(tree))
            if (d.Body is { } b) bodies.Add((b, [], d));
        foreach (var lf in AstWalk.Collect<LocalFunctionDeclarationStatement>(tree))
            if (lf.Declaration.Body is { } b) bodies.Add((b, lf.Declaration.Parameters, lf));

        foreach (var (body, parameters, root) in bodies)
        {
            // Identifiers inside a nested local function belong to that body,
            // which is processed on its own; lambdas capture this body's locals.
            bool Own(AstNode n) => !n.Ancestors.TakeWhile(a => a != body)
                .Any(a => a is LocalFunctionDeclarationStatement);
            // A type mentioning a type parameter this body does not bind
            // (an erased generic instantiation, e.g. a sequence of the
            // element type of a generic helper) cannot be spelled here:
            // minting it trades the lost declaration for CS0246 plus a
            // cascade at every use. Such a type proves nothing; only a
            // context whose type is fully bound may type the placeholder.
            var boundTypeParameters = root.Ancestors.OfType<TypeDeclaration>()
                .SelectMany(td => td.TypeParameters.Select(tp => tp.Name))
                .Concat(root is MethodDeclaration md
                    ? md.TypeParameters.Select(tp => tp.Name)
                    : Enumerable.Empty<string>())
                .ToHashSet(StringComparer.Ordinal);
            bool ContainsUnboundTypeParameter(IType type) =>
                type is ITypeParameter tp
                    ? !boundTypeParameters.Contains(tp.Name)
                    : type.TypeArguments.Any(ContainsUnboundTypeParameter)
                        || type is ArrayType at && ContainsUnboundTypeParameter(at.ElementType)
                        || type is ByReferenceType br && ContainsUnboundTypeParameter(br.ElementType)
                        || type is PointerType pt && ContainsUnboundTypeParameter(pt.ElementType);
            bool AstContainsUnboundTypeParameter(AstType type) =>
                type.DescendantsAndSelf.OfType<AstType>()
                    .Select(t => t.Annotation<TypeResolveResult>()?.Type)
                    .Any(t => t is not null && ContainsUnboundTypeParameter(t));
            var declared = new Dictionary<string, AstType>(StringComparer.Ordinal);
            var declaredNames = new HashSet<string>(StringComparer.Ordinal);
            var scopes = new List<(string Name, AstNode Scope)>();
            void Declare(string? name, AstType? type, AstNode? scope = null)
            {
                if (name is not { Length: > 0 } || name == "_") return;
                declaredNames.Add(name);
                scopes.Add((name, scope ?? body));
                if (type is not null && type is not SimpleType { Identifier: "var" })
                    declared.TryAdd(name, type);
            }
            bool InScope(IdentifierExpression id)
            {
                foreach (var (scopeName, scope) in scopes)
                {
                    if (scopeName != id.Identifier) continue;
                    if (id.Ancestors.Contains(scope)) return true;
                }
                return false;
            }
            AstNode EnclosingScope(AstNode node) =>
                node.Ancestors.FirstOrDefault(a => a is BlockStatement or SwitchSection
                    or ForStatement or ForeachStatement or UsingStatement or FixedStatement
                    or CatchClause) ?? body;

            foreach (var par in parameters) Declare(par.Name, par.Type);
            foreach (var vds in body.Descendants.OfType<VariableDeclarationStatement>().Where(Own))
                foreach (var v in vds.Variables)
                {
                    var type = vds.Type;
                    if (type is SimpleType { Identifier: "var" }
                        && v.Initializer?.Annotation<ResolveResult>()?.Type is { } inferred
                        && !ContainsUnboundTypeParameter(inferred))
                        type = new TypeSystemAstBuilder { AlwaysUseGlobal = true }.ConvertType(inferred);
                    // A for/using/fixed initializer scopes to that statement,
                    // not the enclosing block; a block declaration scopes to
                    // its block (reads before it are use-before-declaration,
                    // not a lost declaration, and must not be redeclared).
                    var scope = vds.Parent switch
                    {
                        BlockStatement block => (AstNode)block,
                        ForStatement or UsingStatement or FixedStatement => vds.Parent,
                        SwitchSection section => section,
                        _ => EnclosingScope(vds),
                    };
                    Declare(v.Name, type, scope);
                }
            // Out/ref variables, pattern variables and deconstruction
            // designations all surface as SingleVariableDesignation.
            foreach (var svd in body.Descendants.OfType<SingleVariableDesignation>().Where(Own))
            {
                var type = svd.Ancestors.OfType<DeclarationExpression>().FirstOrDefault()?.Type;
                Declare(svd.Identifier, type, EnclosingScope(svd));
            }
            // The decompiler spells `out T x` / `out var x` as
            // OutVarDeclarationExpression, not a designation. Missing it
            // minted a same-named placeholder at body top for the out
            // variable's own reads, colliding with the declaration
            // (CS0128) or shadowing an enclosing local (CS0136).
            foreach (var outVar in body.Descendants.OfType<OutVarDeclarationExpression>().Where(Own))
                Declare(outVar.Variable.Name, outVar.Type, EnclosingScope(outVar));
            foreach (var f in body.Descendants.OfType<ForeachStatement>().Where(Own))
                if (f.VariableDesignation is SingleVariableDesignation svd)
                    Declare(svd.Identifier, f.VariableType, f);
            foreach (var c in body.Descendants.OfType<CatchClause>().Where(Own))
                Declare(c.VariableName, c.Type, c.Body ?? (AstNode)c);
            foreach (var lambda in body.Descendants.OfType<LambdaExpression>().Where(Own))
                foreach (var par in lambda.Parameters)
                    Declare(par.Name, par.Type, lambda);
            foreach (var anon in body.Descendants.OfType<AnonymousMethodExpression>().Where(Own))
                foreach (var par in anon.Parameters)
                    Declare(par.Name, par.Type, anon);
            foreach (var lf in body.Descendants.OfType<LocalFunctionDeclarationStatement>().Where(Own))
            {
                Declare(lf.Declaration.Name, null, EnclosingScope(lf));
                // A placeholder at body top would collide with a same-named
                // local-function parameter, so the name counts as declared
                // even though its reads belong to the nested body.
                foreach (var par in lf.Declaration.Parameters)
                    Declare(par.Name, null, lf);
            }
            foreach (var query in body.Descendants.OfType<QueryExpression>().Where(Own))
            {
                foreach (var clause in query.Clauses)
                {
                    switch (clause)
                    {
                        case QueryFromClause from:
                            Declare(from.Identifier, from.Type, query);
                            break;
                        case QueryLetClause let:
                            Declare(let.Identifier, null, query);
                            break;
                        case QueryJoinClause join:
                            Declare(join.JoinIdentifier, join.Type, query);
                            break;
                    }
                }
                foreach (var continuation in query.Descendants.OfType<QueryContinuationClause>())
                    Declare(continuation.Identifier, null, query);
            }

            var typeDecl = root.Ancestors.OfType<TypeDeclaration>().FirstOrDefault()
                ?? root as TypeDeclaration;
            var memberNames = typeDecl?.Members
                .SelectMany(m => m switch
                {
                    FieldDeclaration f => f.Variables.Select(v => v.Name),
                    PropertyDeclaration prop => [prop.Name],
                    MethodDeclaration mm => [mm.Name],
                    ConstructorDeclaration => Enumerable.Empty<string>(),
                    EventDeclaration e => [e.Name],
                    TypeDeclaration nested => [nested.Name],
                    _ => Enumerable.Empty<string>(),
                }).ToHashSet(StringComparer.Ordinal) ?? [];

            var usesByName = new Dictionary<string, List<IdentifierExpression>>(StringComparer.Ordinal);
            foreach (var id in body.Descendants.OfType<IdentifierExpression>().Where(Own))
            {
                var name = id.Identifier;
                // A discard (including the default switch arm `_ => ...`) is
                // not a lost sibling of every numbered local starting with '_'.
                if (name == "_") continue;
                if (memberNames.Contains(name)) continue;
                if (InScope(id)) continue;
                if (id.Annotation<MemberResolveResult>() is not null
                    || id.Annotation<TypeResolveResult>() is not null) continue;
                if (!declaredNames.Contains(name) && id.Annotation<LocalResolveResult>() is not null) continue;
                // A bare invocation target with a resolved member is a method
                // call, not a lost delegate local.
                if (id.Parent is InvocationExpression inv && inv.Target == id
                    && inv.Annotation<InvocationResolveResult>()?.Member is not null) continue;
                // A lost local need not carry a numeric suffix (a named
                // capture whose declaration block was inlined away); the
                // context proof below still gates the placeholder type.
                // But an unsuffixed name declared elsewhere in the body is
                // a sibling-scope read, not a lost declaration: only the
                // numbered form earns a placeholder there, and a write to
                // a read-only iteration variable must stay declined
                // rather than move to an invented local.
                if (declaredNames.Contains(name)
                    && name.TrimEnd('0', '1', '2', '3', '4', '5', '6', '7', '8', '9') == name)
                    continue;
                if (!usesByName.TryGetValue(name, out var uses))
                    usesByName[name] = uses = [];
                uses.Add(id);
            }

            foreach (var (name, uses) in usesByName)
            {
                var stem = name.TrimEnd('0', '1', '2', '3', '4', '5', '6', '7', '8', '9');
                // Numbered siblings may carry a longer stem than the lost
                // local (valueAngles2 beside value5): any declared local
                // sharing the stem and ending in a digit counts, provided
                // they all agree on the type.
                bool IsSibling(string key) => key.Length > stem.Length
                    && key.StartsWith(stem, StringComparison.Ordinal)
                    && char.IsDigit(key[^1]);
                var siblingTypes = declared
                    .Where(kv => IsSibling(kv.Key))
                    .Select(kv => kv.Value.ToString())
                    .Distinct(StringComparer.Ordinal)
                    .ToList();
                AstType? type = siblingTypes.Count == 1
                    ? declared.First(kv => IsSibling(kv.Key) && kv.Value.ToString() == siblingTypes[0]).Value
                    : null;
                if (type is not null && AstContainsUnboundTypeParameter(type))
                    type = null;

                var contexts = uses.Select(ContextType).ToList();
                // An exact (out/ref parameter) context proves the placeholder
                // type outright: a sibling-typed placeholder would not bind
                // at that argument at all, while the exact type binds there
                // and at every other use that does not prove a disagreement.
                var exactTypes = contexts
                    .Where(c => c.Exact && c.Type is { Kind: not TypeKind.Unknown }
                        && !ContainsUnboundTypeParameter(c.Type))
                    .Select(c => c.Type!)
                    .ToList();
                if (exactTypes.Count > 0 && exactTypes.All(p => SameType(p, exactTypes[0])))
                {
                    var exactAst = new TypeSystemAstBuilder { AlwaysUseGlobal = true }.ConvertType(exactTypes[0]);
                    if (type is null || contexts.Any(c => c.Type is not null && Disagrees(type, c)))
                    {
                        if (contexts.Any(c => !c.Exact && c.Type is not null && Disagrees(exactAst, c)))
                            continue;
                        type = exactAst;
                    }
                }
                else if (exactTypes.Count > 0)
                {
                    continue;
                }
                if (type is null)
                {
                    // No agreeing sibling: the consuming context can still
                    // prove the type when every proven context agrees.
                    var proven = contexts
                        .Where(c => c.Type is { Kind: not TypeKind.Unknown }
                            && !ContainsUnboundTypeParameter(c.Type))
                        .Select(c => c.Type!)
                        .ToList();
                    if (proven.Count == 0) continue;
                    if (proven.Any(p => !SameType(p, proven[0]))) continue;
                    type = new TypeSystemAstBuilder { AlwaysUseGlobal = true }.ConvertType(proven[0]);
                }
                else if (contexts.Any(c => c.Type is not null && Disagrees(type, c)))
                {
                    continue;
                }
                // An object placeholder cannot serve a member read the
                // object type does not declare.
                if (IsObjectType(type) && uses.Any(u =>
                        u.Parent is MemberReferenceExpression mr && mr.Target == u
                        && mr.MemberName is not ("ToString" or "GetHashCode" or "Equals" or "GetType")))
                    continue;

                // Any same-named declaration anywhere in the body makes a
                // same-named placeholder at body top shadow-illegal against
                // it, so only the lost reads move to a fresh name.
                var fresh = name;
                if (declaredNames.Contains(name))
                {
                    fresh = name + "_lost";
                    var suffix = 1;
                    while (declaredNames.Contains(fresh) || memberNames.Contains(fresh))
                        fresh = name + "_lost" + suffix++;
                    foreach (var use in uses) use.Identifier = fresh;
                }
                declaredNames.Add(fresh);
                var declaration = new VariableDeclarationStatement(type.Clone(), fresh,
                    NativeIntrinsicsAst.Reinterpret(type.Clone(),
                        new InvocationExpression(NativeIntrinsicsAst.Member("Asm"), new PrimitiveExpression(name))));
                if (body.Statements.FirstOrDefault() is { } first)
                    body.Statements.InsertBefore(first, declaration);
                else
                    body.Statements.Add(declaration);
            }

            // Parameter type proven by the printed receiver declaration:
            // resolve the receiver's printed type, then the named method on
            // it. Only a unique parameter type across overloads counts.
            IType? PrintedReceiverParameterType(InvocationExpression call, int index)
            {
                if (compilation is null
                    || call.Target is not MemberReferenceExpression member)
                    return null;
                var receiver = UnwrapParens(member.Target);
                var receiverAst = receiver switch
                {
                    IdentifierExpression receiverId => declared.GetValueOrDefault(receiverId.Identifier),
                    CastExpression cast => cast.Type,
                    TypeReferenceExpression typeRef => typeRef.Type,
                    _ => null,
                };
                var receiverType = (receiverAst is null
                        ? null
                        : TypeFromPrinted(receiverAst, compilation,
                            tree.Descendants.OfType<NamespaceDeclaration>().FirstOrDefault()?.Name ?? ""))
                    ?? receiver.Annotation<ResolveResult>()?.Type
                    ?? receiver.Annotation<TypeResolveResult>()?.Type;
                if (receiverType is null || receiverType.Kind == TypeKind.Unknown)
                    return null;
                var paramTypes = receiverType
                    .GetMethods(m => m.Name == member.MemberName
                        && m.Parameters.Count == call.Arguments.Count)
                    .Select(m => m.Parameters[index].Type is ByReferenceType byRef
                        ? byRef.ElementType
                        : m.Parameters[index].Type)
                    .ToList();
                if (paramTypes.Count == 0) return null;
                return paramTypes.All(p => SameType(p, paramTypes[0])) ? paramTypes[0] : null;
            }

            // The type a consuming context proves for one read, and whether
            // that proof is exact (out/ref parameter: the placeholder type
            // must be that type, not merely convertible to it).
            (IType? Type, bool Exact) ContextType(IdentifierExpression id)
            {
                AstNode node = id;
                var exact = false;
                if (id.Parent is DirectionExpression dir && dir.Expression == id)
                {
                    node = dir;
                    exact = true;
                }
                if (node.Parent is InvocationExpression call)
                {
                    var index = call.Arguments.IndexOf((Expression)node);
                    if (index < 0) return (null, exact);
                    // The printed receiver type is the proof that survives
                    // late passes: annotations on a rebuilt call may name the
                    // erased declaring instantiation (out T) while the
                    // receiver declaration in the tree spells the real one
                    // (a string-keyed object-valued map's out object).
                    var printedParam = PrintedReceiverParameterType(call, index);
                    if (printedParam is { Kind: not TypeKind.Unknown }
                        && !ContainsUnboundTypeParameter(printedParam))
                        return (printedParam, exact);
                    var callee = call.Annotation<InvocationResolveResult>()?.Member as IMethod
                        ?? call.Target?.Annotation<MemberResolveResult>()?.Member as IMethod;
                    if (callee is not null && index < callee.Parameters.Count)
                    {
                        var paramType = callee.Parameters[index].Type;
                        if (paramType is ByReferenceType byRef) paramType = byRef.ElementType;
                        return (paramType, exact);
                    }
                    return (null, exact);
                }
                if (exact) return (null, exact);
                if (id.Parent is AssignmentExpression assign)
                {
                    if (assign.Right == id)
                        return (assign.Left?.Annotation<ResolveResult>()?.Type, false);
                    if (assign.Left == id)
                        return (assign.Right?.Annotation<ResolveResult>()?.Type, false);
                }
                if (id.Parent is VariableInitializer initializer
                    && initializer.Parent is VariableDeclarationStatement vds
                    && vds.Type is not SimpleType { Identifier: "var" })
                {
                    // The declared type is printed, not resolved; compare by
                    // name through a synthetic check in Disagrees.
                    return (initializer.Annotation<ResolveResult>()?.Type
                        ?? vds.Type.Annotation<TypeResolveResult>()?.Type, false);
                }
                if (id.Parent is ReturnStatement)
                {
                    return ((root switch
                    {
                        MethodDeclaration md => md.Annotation<MemberResolveResult>()?.Member as IMethod,
                        _ => null,
                    })?.ReturnType, false);
                }
                return (null, false);
            }

            static bool SameType(IType a, IType b) =>
                a.FullName == b.FullName && a.TypeArguments.Count == b.TypeArguments.Count;

            static bool IsObjectType(AstType type) =>
                type is PrimitiveType { Keyword: "object" }
                || type.ToString() is "object" or "System.Object" or "global::System.Object";

            static string Normalize(string printed) =>
                printed.Replace("global::", "", StringComparison.Ordinal).Trim();

            // True only on proven disagreement: an exact context whose type
            // is not the sibling type, an object sibling consumed as a
            // concrete value type, or two different primitive types.
            bool Disagrees(AstType sibling, (IType? Type, bool Exact) context)
            {
                if (context.Type is not { } proven
                    || proven.Kind is TypeKind.Unknown
                    || ContainsUnboundTypeParameter(proven))
                    return false;
                var siblingName = Normalize(sibling.ToString());
                var provenName = proven.FullName;
                var primitiveNames = new Dictionary<string, string>(StringComparer.Ordinal)
                {
                    ["bool"] = "System.Boolean", ["byte"] = "System.Byte",
                    ["sbyte"] = "System.SByte", ["char"] = "System.Char",
                    ["short"] = "System.Int16", ["ushort"] = "System.UInt16",
                    ["int"] = "System.Int32", ["uint"] = "System.UInt32",
                    ["long"] = "System.Int64", ["ulong"] = "System.UInt64",
                    ["float"] = "System.Single", ["double"] = "System.Double",
                    ["decimal"] = "System.Decimal", ["string"] = "System.String",
                    ["object"] = "System.Object",
                };
                var siblingFull = primitiveNames.GetValueOrDefault(siblingName, siblingName);
                bool Matches() =>
                    siblingFull == provenName
                    || siblingFull.EndsWith("." + proven.Name, StringComparison.Ordinal)
                    || provenName.EndsWith("." + siblingFull, StringComparison.Ordinal)
                    || siblingFull == proven.Name;
                if (context.Exact) return !Matches();
                if (IsObjectType(sibling))
                    return proven.Kind is TypeKind.Struct or TypeKind.Enum
                        || primitiveNames.ContainsValue(provenName) && provenName != "System.Object";
                if (primitiveNames.ContainsKey(siblingName)
                    && primitiveNames.ContainsValue(provenName))
                    return siblingFull != provenName;
                return false;
            }
        }
    }

    /// <summary>
    /// A placeholder local minted before its exact consuming context was
    /// provable (a sibling-typed <c>Reinterpret&lt;T&gt;(Asm("name"))</c>
    /// declaration later passed as <c>out</c> to a printed receiver whose
    /// parameter is a different type) does not bind at that argument. When
    /// every exact out/ref context proves one type and every other use is
    /// syntactically compatible with it, the placeholder declaration and its
    /// reinterpretation take the exact type. Any use that might need the
    /// sibling type declines and stays visible.
    /// </summary>
    internal static void RetypePlaceholderLocalsForExactContexts(SyntaxTree tree, ICompilation? compilation)
    {
        if (compilation is null) return;
        var enclosingNs = tree.Descendants.OfType<NamespaceDeclaration>().FirstOrDefault()?.Name ?? "";
        var bodies = new List<BlockStatement>();
        foreach (var m in AstWalk.Collect<MethodDeclaration>(tree))
            if (m.Body is { } b) bodies.Add(b);
        foreach (var c in AstWalk.Collect<ConstructorDeclaration>(tree))
            if (c.Body is { } b) bodies.Add(b);
        foreach (var o in AstWalk.Collect<OperatorDeclaration>(tree))
            if (o.Body is { } b) bodies.Add(b);
        foreach (var a in AstWalk.Collect<Accessor>(tree))
            if (a.Body is { } b) bodies.Add(b);
        foreach (var d in AstWalk.Collect<DestructorDeclaration>(tree))
            if (d.Body is { } b) bodies.Add(b);
        foreach (var lf in AstWalk.Collect<LocalFunctionDeclarationStatement>(tree))
            if (lf.Declaration.Body is { } b) bodies.Add(b);

        foreach (var body in bodies)
        {
            bool Own(AstNode n) => !n.Ancestors.TakeWhile(a => a != body)
                .Any(a => a is LocalFunctionDeclarationStatement);
            var boundTypeParameters = body.Ancestors.OfType<TypeDeclaration>()
                .SelectMany(td => td.TypeParameters.Select(tp => tp.Name))
                .Concat(body.Ancestors.OfType<MethodDeclaration>()
                    .SelectMany(md => md.TypeParameters.Select(tp => tp.Name)))
                .ToHashSet(StringComparer.Ordinal);
            bool ContainsUnboundTypeParameter(IType type) =>
                type is ITypeParameter tp
                    ? !boundTypeParameters.Contains(tp.Name)
                    : type.TypeArguments.Any(ContainsUnboundTypeParameter)
                        || type is ArrayType at && ContainsUnboundTypeParameter(at.ElementType)
                        || type is ByReferenceType br && ContainsUnboundTypeParameter(br.ElementType)
                        || type is PointerType pt && ContainsUnboundTypeParameter(pt.ElementType);
            var declared = new Dictionary<string, AstType>(StringComparer.Ordinal);
            foreach (var vds in body.Descendants.OfType<VariableDeclarationStatement>().Where(Own))
                if (vds.Type is not SimpleType { Identifier: "var" })
                    foreach (var v in vds.Variables)
                        declared.TryAdd(v.Name, vds.Type);

            foreach (var vds in body.Descendants.OfType<VariableDeclarationStatement>().Where(Own).ToList())
            {
                if (vds.Variables.Count != 1) continue;
                var variable = vds.Variables.Single();
                if (variable.Initializer is not InvocationExpression
                    {
                        Target: MemberReferenceExpression { MemberName: "Reinterpret", TypeArguments.Count: 1 } reinterpret,
                        Arguments.Count: 1,
                    } initializer
                    || !NativeIntrinsicsAst.IsTarget(reinterpret.Target)
                    || initializer.Arguments.Single() is not InvocationExpression
                    {
                        Target: MemberReferenceExpression { MemberName: "Asm" },
                        Arguments.Count: 1,
                    } asm
                    || asm.Arguments.Single() is not PrimitiveExpression { Value: string asmName }
                    || (asmName != variable.Name
                        && !variable.Name.StartsWith(asmName + "_lost", StringComparison.Ordinal)))
                    continue;

                // A second declaration of the name would own some uses.
                var otherDeclarations = body.Descendants.OfType<VariableDeclarationStatement>()
                    .Where(other => other != vds && Own(other))
                    .SelectMany(other => other.Variables)
                    .Count(v => v.Name == variable.Name)
                    + body.Descendants.OfType<SingleVariableDesignation>()
                        .Count(svd => Own(svd) && svd.Identifier == variable.Name)
                    + body.Descendants.OfType<OutVarDeclarationExpression>()
                        .Count(outVar => Own(outVar) && outVar.Variable.Name == variable.Name);
                if (otherDeclarations > 0) continue;

                var uses = body.Descendants.OfType<IdentifierExpression>()
                    .Where(id => Own(id) && id.Identifier == variable.Name
                        && !id.Ancestors.Contains(vds))
                    .ToList();
                if (uses.Count == 0) continue;

                IType? exactType = null;
                var declined = false;
                foreach (var use in uses)
                {
                    if (use.Parent is DirectionExpression dir && dir.Expression == use
                        && dir.Parent is InvocationExpression call)
                    {
                        var index = call.Arguments.IndexOf(dir);
                        var paramType = index < 0 ? null : PrintedParameterType(call, index);
                        if (paramType is null
                            || paramType.Kind is TypeKind.Unknown
                            || ContainsUnboundTypeParameter(paramType))
                        {
                            declined = true;
                            break;
                        }
                        if (exactType is not null
                            && (exactType.FullName != paramType.FullName
                                || exactType.TypeArguments.Count != paramType.TypeArguments.Count))
                        {
                            declined = true;
                            break;
                        }
                        exactType = paramType;
                    }
                }
                if (declined || exactType is null) continue;
                var exactAst = new TypeSystemAstBuilder { AlwaysUseGlobal = true }.ConvertType(exactType);
                if (exactAst.ToString() == vds.Type.ToString()) continue;
                var exactIsObject = exactType.IsKnownType(KnownTypeCode.Object);
                foreach (var use in uses)
                {
                    if (UseCompatibleWithExactType(use, exactIsObject)) continue;
                    declined = true;
                    break;
                }
                if (declined) continue;

                vds.Type = exactAst;
                reinterpret.TypeArguments.ReplaceWith([exactAst.Clone()]);
                declared[variable.Name] = exactAst;
            }

            IType? PrintedParameterType(InvocationExpression call, int index)
            {
                if (call.Target is not MemberReferenceExpression member) return null;
                var receiver = UnwrapParens(member.Target);
                var receiverAst = receiver switch
                {
                    IdentifierExpression receiverId => declared.GetValueOrDefault(receiverId.Identifier),
                    CastExpression cast => cast.Type,
                    TypeReferenceExpression typeRef => typeRef.Type,
                    _ => null,
                };
                var receiverType = (receiverAst is null
                        ? null
                        : TypeFromPrinted(receiverAst, compilation, enclosingNs))
                    ?? receiver.Annotation<ResolveResult>()?.Type
                    ?? receiver.Annotation<TypeResolveResult>()?.Type;
                if (receiverType is null || receiverType.Kind == TypeKind.Unknown)
                    return null;
                var paramTypes = receiverType
                    .GetMethods(m => m.Name == member.MemberName
                        && m.Parameters.Count == call.Arguments.Count)
                    .Select(m => m.Parameters[index].Type is ByReferenceType byRef
                        ? byRef.ElementType
                        : m.Parameters[index].Type)
                    .ToList();
                if (paramTypes.Count == 0) return null;
                return paramTypes.All(p => p.FullName == paramTypes[0].FullName
                    && p.TypeArguments.Count == paramTypes[0].TypeArguments.Count)
                    ? paramTypes[0]
                    : null;
            }

            static bool UseCompatibleWithExactType(IdentifierExpression use, bool exactIsObject)
            {
                AstNode node = use;
                while (node.Parent is ParenthesizedExpression paren && paren.Expression == node)
                    node = paren;
                return node.Parent switch
                {
                    DirectionExpression dir when dir.Expression == node => true,
                    MemberReferenceExpression mr when mr.Target == node =>
                        !exactIsObject
                        || mr.MemberName is "ToString" or "GetHashCode" or "Equals" or "GetType",
                    BinaryOperatorExpression bin when bin.Left == node || bin.Right == node =>
                        !exactIsObject
                        || bin.Operator is BinaryOperatorType.Equality or BinaryOperatorType.InEquality,
                    AssignmentExpression assign when assign.Left == node => true,
                    CastExpression cast when cast.Expression == node => true,
                    ExpressionStatement statement when statement.Expression == node => true,
                    _ => false,
                };
            }
        }
    }

    /// <summary>
    /// A type token for a by-reference type prints as <c>typeof(ref T)</c>,
    /// which C# cannot parse (CS1073). The token's exact runtime type is the
    /// by-ref type itself, so spell it the way the BCL names it:
    /// <c>typeof(T).MakeByRefType()</c> returns that same <c>Type</c> object.
    /// Dropping the <c>ref</c> would silently change the type identity the
    /// native code loaded.
    /// </summary>
    internal static void RewriteByRefTypeOf(SyntaxTree tree)
    {
        foreach (var typeOf in AstWalk.Collect<TypeOfExpression>(tree))
        {
            if (typeOf.Parent is null) continue;
            if (typeOf.Type is not ComposedType { HasRefSpecifier: true } composed) continue;
            var element = (ComposedType)composed.Clone();
            element.HasRefSpecifier = false;
            var plain = new TypeOfExpression(element);
            typeOf.ReplaceWith(new InvocationExpression(
                new MemberReferenceExpression(plain, "MakeByRefType")));
        }
    }

    /// <summary>
    /// A raw-bits nullable read whose source folded to a bool literal prints as
    /// <c>false.HasValue</c> / <c>true.value</c> (CS1061): the literal is the
    /// nullable's storage bits, not a bool value. Restore the reinterpretation
    /// the bits came from — <c>Reinterpret&lt;bool?&gt;(false).HasValue</c> is
    /// false and <c>Reinterpret&lt;bool?&gt;(true).HasValue</c> is true with a
    /// false value, exactly the packed bytes. A bool-to-nullable conversion
    /// would invent a value the native code never had.
    /// </summary>
    internal static void RepairBoolLiteralNullableMembers(SyntaxTree tree)
    {
        foreach (var mr in AstWalk.Collect<MemberReferenceExpression>(tree))
        {
            if (mr.Parent is null || mr.MemberName is not ("HasValue" or "Value" or "value")) continue;
            if (UnwrapParens(mr.Target) is not PrimitiveExpression { Value: bool }) continue;
            var nullableBool = new ComposedType { BaseType = new PrimitiveType("bool"), HasNullableSpecifier = true };
            if (mr.Target is { } target) mr.Target = NativeIntrinsicsAst.Reinterpret(nullableBool, target.Detach());
        }
    }

    internal static void RetypeErasedOutVars(SyntaxTree tree)
    {
        foreach (var inv in AstWalk.Collect<InvocationExpression>(tree))
        {
            if (DictionaryLookups.OutSlot(inv, countDeclines: true) is not { } proof
                || proof.Value.IsKnownType(KnownTypeCode.Object)
                || inv.GetParent<MethodDeclaration>()?.Body is not { } body) continue;
            var (type, name, declaration) = proof.Slot switch
            {
                OutVarDeclarationExpression v => (v.Type, v.Variable.Name, (AstNode)v.Variable),
                DeclarationExpression { Designation: SingleVariableDesignation d } v => (v.Type, d.Identifier, d),
                _ => default,
            };
            if (type is null || !IsPrintedObjectType(type)) continue;
            // Never split a name across scopes. An observed value must have the
            // same local identity and the exact slot type before changing its type.
            var local = declaration.Annotation<ILVariableResolveResult>()?.Variable;
            if (body.Descendants.OfType<IdentifierExpression>().Any(id => id.Identifier == name
                && (local is null || !local.Type.Equals(proof.Value)
                    || !ReferenceEquals(local, id.Annotation<ILVariableResolveResult>()?.Variable))))
            {
                Diagnostics.ShapeCounters.Hit("dictionary-out:decline=uses");
                continue;
            }
            type.ReplaceWith(new SimpleType("var"));
            Diagnostics.ShapeCounters.Hit("dictionary-out:erased-declaration");
        }
    }

    /// <summary>
    /// <c>value &amp; TryGet(key, out var value)</c> uses the out variable before
    /// its declaration point (CS0841). For a commutative operator whose left
    /// operand is a pure read of exactly that variable, swapping the operands
    /// declares it first and preserves the value; the native evaluation order
    /// must have produced the variable before reading it. Conditional
    /// operators swap the same way: the call demonstrably ran before the read,
    /// so it was not short-circuited by the read.
    /// </summary>
    internal static void RepairOutVarUseBeforeDeclaration(SyntaxTree tree)
    {
        foreach (var bin in AstWalk.Collect<BinaryOperatorExpression>(tree))
        {
            if (bin.Parent is null) continue;
            if (bin.Operator is not (BinaryOperatorType.BitwiseAnd or BinaryOperatorType.BitwiseOr
                or BinaryOperatorType.ExclusiveOr or BinaryOperatorType.Equality
                or BinaryOperatorType.InEquality or BinaryOperatorType.ConditionalAnd
                or BinaryOperatorType.ConditionalOr)) continue;
            if (bin.Left is null || bin.Right is null) continue;
            // The declaration must be evaluated as part of the right operand,
            // not inside a lambda/local function the operand merely creates.
            // `out var x` arrives as OutVarDeclarationExpression from the
            // decompiler; DeclarationExpression is the same shape minted by
            // later passes. Both declare the variable at that point.
            bool EvaluatedInRight(AstNode d) => !d.Ancestors.TakeWhile(a => a != bin.Right)
                .Any(a => a is LambdaExpression or AnonymousMethodExpression
                    or LocalFunctionDeclarationStatement);
            var declared = bin.Right.DescendantsAndSelf.OfType<DeclarationExpression>()
                .Where(EvaluatedInRight)
                .Select(d => d.Designation).OfType<SingleVariableDesignation>()
                .Select(d => d.Identifier)
                .Concat(bin.Right.DescendantsAndSelf.OfType<OutVarDeclarationExpression>()
                    .Where(EvaluatedInRight)
                    .Select(d => d.Variable.Name))
                .ToHashSet(StringComparer.Ordinal);
            if (declared.Count == 0) continue;
            if (bin.Left.DescendantsAndSelf.Any(n => n is DeclarationExpression or OutVarDeclarationExpression)) continue;
            var readNodes = bin.Left.DescendantsAndSelf.OfType<IdentifierExpression>()
                .Where(id => declared.Contains(id.Identifier)).ToList();
            if (readNodes.Count == 0 || !IsPureRead(bin.Left)) continue;
            // No location guard: the printed shape is CS0841 whatever the
            // node locations say, and valid source cannot read an outer
            // variable of the same name here (the out variable's scope is
            // the enclosing block, so such a read is itself
            // use-before-declaration). The read therefore belongs to the
            // out variable, and swapping restores declaration-before-read
            // in print. A location-based guard previously declined exactly
            // the shapes whose declaration node carried an earlier location
            // than the read, leaving the error in the output.
            var newLeft = bin.Right.Detach();
            var newRight = bin.Left.Detach();
            bin.Left = newLeft;
            bin.Right = newRight;
        }

        static bool IsPureRead(Expression? expr) => expr switch
        {
            IdentifierExpression or PrimitiveExpression or ThisReferenceExpression
                or BaseReferenceExpression or NullReferenceExpression => true,
            ParenthesizedExpression paren => IsPureRead(paren.Expression),
            CastExpression cast => IsPureRead(cast.Expression),
            UnaryOperatorExpression unary => unary.Operator is UnaryOperatorType.Not
                or UnaryOperatorType.Minus or UnaryOperatorType.Plus or UnaryOperatorType.BitNot
                && IsPureRead(unary.Expression),
            MemberReferenceExpression mr => mr.TypeArguments.Count == 0 && IsPureRead(mr.Target),
            BinaryOperatorExpression binary => IsPureRead(binary.Left) && IsPureRead(binary.Right),
            ConditionalExpression cond => IsPureRead(cond.Condition)
                && IsPureRead(cond.TrueExpression) && IsPureRead(cond.FalseExpression),
            _ => false,
        };
    }

    internal static void RewriteMissingCorlibApis(SyntaxTree tree, ICompilation? compilation)
    {
        if (compilation is null || compilation.FindType(KnownTypeCode.Object).Kind == TypeKind.Unknown)
            return;
        var hasSingleToInt32 = HasStaticCorlibMethod(compilation, "System.BitConverter", "SingleToInt32Bits", 1);
        var hasInt32ToSingle = HasStaticCorlibMethod(compilation, "System.BitConverter", "Int32BitsToSingle", 1);
        var hasDoubleToInt64 = HasStaticCorlibMethod(compilation, "System.BitConverter", "DoubleToInt64Bits", 1);
        var hasInt64ToDouble = HasStaticCorlibMethod(compilation, "System.BitConverter", "Int64BitsToDouble", 1);
        var hasGetUninitialized = HasStaticCorlibMethod(compilation, "System.Runtime.CompilerServices.RuntimeHelpers", "GetUninitializedObject", 1);
        if (hasSingleToInt32 && hasInt32ToSingle && hasDoubleToInt64 && hasInt64ToDouble && hasGetUninitialized)
            return;
        foreach (var inv in AstWalk.Collect<InvocationExpression>(tree))
        {
            if (inv.Parent is null || inv.Arguments.Count != 1 || inv.Target is not MemberReferenceExpression mr)
                continue;
            var replace = (!hasSingleToInt32 && mr.MemberName == "SingleToInt32Bits"
                    && IsCorlibTypeTarget(mr.Target, "System.BitConverter", "BitConverter"))
                || (!hasInt32ToSingle && mr.MemberName == "Int32BitsToSingle"
                    && IsCorlibTypeTarget(mr.Target, "System.BitConverter", "BitConverter"))
                || (!hasDoubleToInt64 && mr.MemberName == "DoubleToInt64Bits"
                    && IsCorlibTypeTarget(mr.Target, "System.BitConverter", "BitConverter"))
                || (!hasInt64ToDouble && mr.MemberName == "Int64BitsToDouble"
                    && IsCorlibTypeTarget(mr.Target, "System.BitConverter", "BitConverter"))
                || (!hasGetUninitialized && mr.MemberName == "GetUninitializedObject"
                    && IsCorlibTypeTarget(mr.Target, "System.Runtime.CompilerServices.RuntimeHelpers", "RuntimeHelpers"));
            if (replace)
                mr.Target = CorlibPolyfillsTypeRef();
        }
    }

    private static bool HasStaticCorlibMethod(ICompilation compilation, string fullTypeName, string methodName, int arity)
    {
        var type = compilation.FindType(new FullTypeName(fullTypeName));
        return type.Kind != TypeKind.Unknown
            && type.GetMethods(m => m.IsStatic && m.Name == methodName && m.Parameters.Count == arity).Any();
    }

    private static TypeReferenceExpression CorlibPolyfillsTypeRef() =>
        new(new MemberType(
            new MemberType(
                new MemberType(new SimpleType("global"), "Il2CppStudio") { IsDoubleColon = true },
                "Native"),
            "CorlibPolyfills"));

    private static bool IsCorlibTypeTarget(Expression target, string fullName, string simpleName)
    {
        if (target.Annotation<TypeResolveResult>()?.Type.FullName == fullName)
            return true;
        var text = target.ToString();
        return text == simpleName
            || text == fullName
            || text == "global::" + fullName;
    }

    /// <summary>
    /// A pointer type cannot be a generic argument (CS0306) and a value type cannot
    /// satisfy a reference-type constraint (CS0453); neither spelling can be what the
    /// original source wrote, so both are recovery substitutions. A pointer argument
    /// is respelled with its pointer-sized carrier (<c>System.IntPtr</c>, preserving
    /// array shape), or with the erased <c>object</c> placeholder when the parameter
    /// is proven reference-constrained. A value-type argument under a proven
    /// reference-type constraint likewise falls back to the erased placeholder, and
    /// symmetrically a reference-type argument (the erased <c>System.ValueType</c>
    /// bound) under a proven value-type constraint falls back to the erased
    /// <c>int</c> placeholder the other erased-argument repairs already use.
    /// Anything not proven by the resolution annotation is left visible.
    /// </summary>
    private static void SanitizeInvalidGenericArguments(SyntaxTree tree, ICompilation? compilation)
    {
        // Unsafe.As shapes minted after the main pass list never met the
        // alignment leg; run it once on the printed tree before the
        // pointer respell, which owns identity collapse.
        if (!EnvSwitches.IsOn(EnvSwitches.NoUnsafeAsRetarget))
        {
            foreach (var inv in AstWalk.Collect<InvocationExpression>(tree))
            {
                if (inv.Target is not MemberReferenceExpression { MemberName: "As", TypeArguments.Count: 2 } asTarget)
                    continue;
                var before = asTarget.TypeArguments.ElementAt(0).ToString();
                SharedGenericRecovery.AlignUnsafeAsTypeArguments(inv, compilation,
                    inv.GetParent<NamespaceDeclaration>()?.Name ?? "");
                if (asTarget.TypeArguments.ElementAt(0).ToString() != before)
                    Diagnostics.ShapeCounters.Hit("unsafe-as-retarget:late-applied");
            }
        }
        RespellPointerUnsafeAsArguments(tree, compilation);
        foreach (var typeNode in AstWalk.Collect<AstType>(tree))
        {
            var printedArgs = typeNode switch
            {
                SimpleType simple => simple.TypeArguments.ToList(),
                MemberType member => member.TypeArguments.ToList(),
                _ => null,
            };
            if (printedArgs is null || printedArgs.Count == 0) continue;
            var parameterized = typeNode.Annotation<TypeResolveResult>()?.Type as ParameterizedType;
            // A synthesized type node (the typeof(ref T) rewrite) can carry no
            // annotation, or an unknown/type-parameter one; the printed name
            // still resolves through the compilation and proves the constraint.
            if (parameterized is null && compilation is not null)
                parameterized = TypeFromPrinted(typeNode, compilation,
                    typeNode.GetParent<NamespaceDeclaration>()?.Name ?? "") as ParameterizedType;
            var definition = parameterized?.GetDefinition();
            for (var i = 0; i < printedArgs.Count; i++)
            {
                var printed = printedArgs[i];
                if (printed.Parent is null) continue;
                var parameter = definition is not null && i < definition.TypeParameters.Count
                    ? definition.TypeParameters[i]
                    : null;
                var annotatedArg = parameterized is not null && i < parameterized.TypeArguments.Count
                    ? parameterized.TypeArguments[i]
                    : null;
                if ((annotatedArg is null || annotatedArg.Kind is TypeKind.Unknown or TypeKind.TypeParameter)
                    && compilation is not null)
                    annotatedArg = TypeFromPrinted(printed, compilation,
                        typeNode.GetParent<NamespaceDeclaration>()?.Name ?? "") ?? annotatedArg;
                var referenceConstrained = parameter?.HasReferenceTypeConstraint == true;

                if (printed is ComposedType { PointerRank: > 0 } pointer)
                {
                    AstType carrier = referenceConstrained
                        ? new PrimitiveType("object")
                        : new MemberType(new SimpleType("System"), "IntPtr");
                    if (pointer.ArraySpecifiers.Count > 0 && !referenceConstrained)
                    {
                        var composed = new ComposedType { BaseType = carrier };
                        foreach (var specifier in pointer.ArraySpecifiers)
                            composed.ArraySpecifiers.Add((ArraySpecifier)specifier.Clone());
                        carrier = composed;
                    }
                    printed.ReplaceWith(carrier);
                    continue;
                }

                var valueConstrained = parameter?.HasValueTypeConstraint == true;
                if (annotatedArg is null
                    || annotatedArg.Kind is TypeKind.Unknown or TypeKind.TypeParameter
                    || !(referenceConstrained && annotatedArg.IsReferenceType == false
                        || valueConstrained && annotatedArg.IsReferenceType == true))
                    continue;
                var printedName = printed switch
                {
                    PrimitiveType primitive => primitive.Keyword,
                    SimpleType simple => simple.Identifier,
                    MemberType member => member.MemberName,
                    ComposedType { HasNullableSpecifier: true, BaseType: PrimitiveType nullableBase } => nullableBase.Keyword,
                    ComposedType { HasNullableSpecifier: true, BaseType: SimpleType nullableSimple } => nullableSimple.Identifier,
                    _ => null,
                };
                // The printed argument must still name the annotated value type;
                // a stale annotation on a rewritten node proves nothing.
                var nullableArg = annotatedArg is ParameterizedType { TypeArguments.Count: 1 } nullable
                    && nullable.GetDefinition()?.FullName == "System.Nullable"
                        ? nullable.TypeArguments[0]
                        : null;
                if (printedName is null
                    || (printedName != annotatedArg.Name
                        && !IsValueKeywordFor(printedName, annotatedArg)
                        && !(nullableArg is not null
                            && (printedName == nullableArg.Name || IsValueKeywordFor(printedName, nullableArg)))))
                    continue;
                printed.ReplaceWith(new PrimitiveType(valueConstrained ? "int" : "object"));
            }
        }

        static bool IsValueKeywordFor(string keyword, IType type) => keyword switch
        {
            "bool" => type.IsKnownType(KnownTypeCode.Boolean),
            "byte" => type.IsKnownType(KnownTypeCode.Byte),
            "sbyte" => type.IsKnownType(KnownTypeCode.SByte),
            "char" => type.IsKnownType(KnownTypeCode.Char),
            "short" => type.IsKnownType(KnownTypeCode.Int16),
            "ushort" => type.IsKnownType(KnownTypeCode.UInt16),
            "int" => type.IsKnownType(KnownTypeCode.Int32),
            "uint" => type.IsKnownType(KnownTypeCode.UInt32),
            "long" => type.IsKnownType(KnownTypeCode.Int64),
            "ulong" => type.IsKnownType(KnownTypeCode.UInt64),
            "float" => type.IsKnownType(KnownTypeCode.Single),
            "double" => type.IsKnownType(KnownTypeCode.Double),
            "decimal" => type.IsKnownType(KnownTypeCode.Decimal),
            _ => false,
        };
    }

    /// <summary>
    /// The lifted IL may instantiate <c>Unsafe.As&lt;TFrom, TTo&gt;(ref slot)</c> with a
    /// pointer type argument — legal IL, but C# refuses a pointer as a type argument
    /// (CS0306), so that spelling cannot be what the original source wrote. The call
    /// reinterprets the slot's address, and C# spells exactly that two ways: when the
    /// destination is not a pointer, <c>Unsafe.AsRef&lt;TTo&gt;(&amp;slot)</c> returns the
    /// same managed reference with the same aliasing; when the destination is a pointer,
    /// dereferencing the cast address <c>*(TTo*)(&amp;slot)</c> is the same lvalue. The
    /// address-of spelling is only legal for a fixed or local slot, though: taking the
    /// address of a field chain rooted in a managed object is CS0212. Two legal
    /// spellings cover that shape. When the slot is a chain of proven offset-zero
    /// fields from a value whose type is exactly the destination, the reinterpreted
    /// reference is that value itself, so the call collapses to the parent lvalue
    /// (the same storage, no pinning, no copy). Otherwise the enclosing statement is
    /// wrapped in a <c>fixed</c> block pinning the slot and the call reads the pinned
    /// pointer — only for statement shapes where pinning before the statement cannot
    /// change evaluation (no short-circuit, await, yield, or other side-effecting
    /// subexpression). The AsRef spelling is used only when the compilation proves
    /// that exact runtime method exists; anything else (a non-addressable slot, a
    /// by-ref-like or void destination, an unproven target, a statement shape that
    /// cannot be pinned safely) is left visible rather than guessed. An identity instantiation
    /// <c>Unsafe.As&lt;T, T&gt;(ref slot)</c> is the slot itself — shared generic code
    /// spells it that way, and it is also the only spelling that binds when the slot
    /// is a readonly (<c>in</c>) parameter, which cannot be taken by <c>ref</c>
    /// (CS8329) but can be read and member-accessed directly.
    /// </summary>
    private static void RespellPointerUnsafeAsArguments(SyntaxTree tree, ICompilation? compilation)
    {
        foreach (var call in AstWalk.Collect<InvocationExpression>(tree))
        {
            if (call.Parent is null || call.Arguments.Count != 1) continue;
            if (call.Target is not MemberReferenceExpression { MemberName: "As", TypeArguments.Count: 2 } target)
                continue;
            if (!IsUnsafeTarget(target.Target)) continue;
            if (target.Target.Annotation<TypeResolveResult>() is { } resolved
                && resolved.Type.FullName != "System.Runtime.CompilerServices.Unsafe")
                continue;
            var fromType = target.TypeArguments.ElementAt(0);
            var toType = target.TypeArguments.ElementAt(1);
            var fromPointer = fromType is ComposedType { PointerRank: > 0, ArraySpecifiers.Count: 0 };
            var toPointer = toType is ComposedType { PointerRank: > 0, ArraySpecifiers.Count: 0 };
            if (call.Arguments.Single() is not DirectionExpression
                { FieldDirection: FieldDirection.Ref, Expression: var slot })
                continue;
            if (slot.Annotation<InlinedCallReconstructor.OutlinedReference>() is not null) continue;
            if (!IsAddressableSlot(slot)) continue;
            if (!fromPointer && !toPointer)
            {
                // Identity only when the printed types match and the annotations,
                // where both exist, agree — a same-named type from another scope
                // is a genuine reinterpretation and stays visible.
                var fromAnnotated = fromType.Annotation<TypeResolveResult>()?.Type
                    ?? (compilation is null ? null : TypeFromPrinted(fromType, compilation,
                        call.GetParent<NamespaceDeclaration>()?.Name ?? ""));
                var toAnnotated = toType.Annotation<TypeResolveResult>()?.Type
                    ?? (compilation is null ? null : TypeFromPrinted(toType, compilation,
                        call.GetParent<NamespaceDeclaration>()?.Name ?? ""));
                if (fromType.ToString() == toType.ToString()
                    && (fromAnnotated is null || toAnnotated is null || fromAnnotated.Equals(toAnnotated)))
                    call.ReplaceWith(slot.Detach());
                // Unsafe.As<Struct, FieldType>(ref slot) reads the field at
                // offset zero when the struct's first declared field has
                // exactly the destination type; spell the field access.
                else if (fromAnnotated?.GetDefinition() is { Kind: TypeKind.Struct } structDef
                    && toAnnotated is not null
                    && structDef.Fields.FirstOrDefault(f => !f.IsStatic) is { } firstField
                    && firstField.Type.Equals(toAnnotated)
                    && firstField.Accessibility == Accessibility.Public)
                {
                    call.ReplaceWith(new MemberReferenceExpression(slot.Detach(), firstField.Name));
                    Diagnostics.ShapeCounters.Hit("unsafe-as:first-field");
                }
                continue;
            }

            if (toType is PrimitiveType { Keyword: "void" }
                || toType is ComposedType { HasRefSpecifier: true })
                continue;
            if (toType.Annotation<TypeResolveResult>()?.Type.GetDefinition() is { IsByRefLike: true })
                continue;

            // Offset-zero parent collapse needs no address-of at all and is
            // exact for a non-pointer destination; a pointer destination is
            // an lvalue of pointer type, which the parent value is not.
            if (!toPointer
                && TryCollapseOffsetZeroParent(call, slot, toType, tree, compilation) is { } collapsed)
            {
                call.ReplaceWith(collapsed);
                continue;
            }

            if (!toPointer && (compilation is null || !CanCallRuntimeAsRef(compilation)))
                continue;

            Expression Replacement(Expression address) => toPointer
                ? new UnaryOperatorExpression(
                    UnaryOperatorType.Dereference,
                    new CastExpression(
                        new ComposedType { BaseType = toType.Clone(), PointerRank = 1 }, address))
                : new InvocationExpression(
                    AsRefTarget(target, toType), address);

            // A slot whose address may legally be taken in place (a local
            // value-type chain, a dereferenced pointer) keeps the direct
            // spelling; anything else must be pinned by a fixed block.
            if (IsFixedOrLocalSlot(slot))
            {
                call.ReplaceWith(Replacement(
                    new UnaryOperatorExpression(UnaryOperatorType.AddressOf, slot.Detach())));
                continue;
            }
            TryPinSlotInFixedBlock(call, slot, fromType, tree, Replacement);
        }
    }

    private static MemberReferenceExpression AsRefTarget(
        MemberReferenceExpression target, AstType toType)
    {
        var asRef = new MemberReferenceExpression(target.Target.Clone(), "AsRef");
        asRef.TypeArguments.Add(toType.Clone());
        return asRef;
    }

    /// <summary>
    /// True when <c>&amp;slot</c> is legal without a fixed block: a chain of
    /// field accesses rooted in a plain local variable (value-type storage on
    /// the stack), a dereferenced pointer, or a pointer member access. A ref
    /// local, a parameter, a field of a managed object, and an array element
    /// are all unfixed (CS0212) and must be pinned or collapsed instead.
    /// </summary>
    private static bool IsFixedOrLocalSlot(Expression slot)
    {
        var current = UnwrapParens(slot);
        var memberDepth = 0;
        while (current is MemberReferenceExpression member)
        {
            if (member.Annotation<MemberResolveResult>()?.Member is IProperty)
                return false;
            memberDepth++;
            current = UnwrapParens(member.Target);
        }
        switch (current)
        {
            case PointerReferenceExpression:
            case UnaryOperatorExpression { Operator: UnaryOperatorType.Dereference }:
                return true;
            case IdentifierExpression id:
                // Only a plain (non-ref) local declared in the enclosing body
                // is stack storage; parameters and fields are not proven so.
                // A field chain additionally needs the local itself to be a
                // value type: a field of a managed object stays unfixed even
                // when the reference sits in a local.
                var body = id.Ancestors.OfType<BlockStatement>().LastOrDefault();
                if (body is null) return false;
                var decls = AstWalk.Collect<VariableDeclarationStatement>(body)
                    .Where(d => d.Variables.Any(v => v.Name == id.Identifier))
                    .ToList();
                if (decls.Count != 1
                    || decls[0].Type is ComposedType { HasRefSpecifier: true })
                    return false;
                var declType = decls[0].Type;
                if (memberDepth == 0)
                    return declType is ComposedType { PointerRank: > 0 }
                        || declType is PrimitiveType { Keyword: not ("object" or "string") }
                        || declType.Annotation<TypeResolveResult>()?.Type.Kind
                            is TypeKind.Struct or TypeKind.Enum or TypeKind.Pointer;
                return declType.Annotation<TypeResolveResult>()?.Type.Kind
                    is TypeKind.Struct or TypeKind.Enum;
            default:
                return false;
        }
    }

    /// <summary>
    /// When the slot is a chain of proven offset-zero instance fields from a
    /// value whose type is exactly the destination struct type, the
    /// reinterpreted reference aliases that value's storage, so the call is
    /// the parent lvalue itself. A ref local whose single declaration binds
    /// it to such a chain collapses the same way, provided nothing rebinds
    /// it. Every link must be proven: field identity, struct declaring
    /// type, layout, and parent type equality; any gap declines.
    /// </summary>
    private static Expression? TryCollapseOffsetZeroParent(
        InvocationExpression call, Expression slot, AstType toType,
        SyntaxTree tree, ICompilation? compilation)
    {
        if (compilation is null) return null;
        var enclosingNs = tree.Descendants.OfType<NamespaceDeclaration>()
            .FirstOrDefault()?.Name ?? "";
        var toIType = toType.Annotation<TypeResolveResult>()?.Type
            ?? TypeFromPrinted(toType, compilation, enclosingNs);
        if (toIType is null || toIType.Kind != TypeKind.Struct) return null;
        var usings = AstWalk.Collect<UsingDeclaration>(tree);

        var chain = UnwrapParens(slot);
        if (chain is IdentifierExpression id)
        {
            // A ref local stands for the storage its declaration bound it to.
            var body = id.Ancestors.OfType<BlockStatement>().LastOrDefault();
            if (body is null) return null;
            var decls = AstWalk.Collect<VariableDeclarationStatement>(body)
                .Where(d => d.Variables.Any(v => v.Name == id.Identifier))
                .ToList();
            if (decls.Count != 1
                || decls[0].Type is not ComposedType { HasRefSpecifier: true }
                || decls[0].Variables.Single(v => v.Name == id.Identifier).Initializer
                    is not DirectionExpression { FieldDirection: FieldDirection.Ref } bound)
                return null;
            // A ref reassignment would rebind the local to other storage.
            if (AstWalk.Collect<AssignmentExpression>(body).Any(a =>
                    UnwrapParens(a.Left) is IdentifierExpression left
                    && left.Identifier == id.Identifier))
                return null;
            chain = UnwrapParens(bound.Expression);
        }

        var current = chain;
        while (current is MemberReferenceExpression member)
        {
            var parent = UnwrapParens(member.Target);
            var parentType = StaticTypeOfExpr(parent)
                ?? ExpressionType(call, parent, compilation, enclosingNs, usings);
            if (parentType is null) return null;
            var field = member.Annotation<MemberResolveResult>()?.Member as IField
                ?? parentType.GetMembers(m => m.Name == member.MemberName)
                    .OfType<IField>().FirstOrDefault();
            if (field is null || !IsOffsetZeroField(field, parentType)) return null;
            if (parentType.Equals(toIType)
                && IsPlainLvalue(parent)
                && !IsReadonlyParameterRoot(parent)
                && !AstWalk.Collect<InvocationExpression>(parent).Any())
                // Clone, not detach: the chain may sit in a ref local's
                // declaration initializer, which must stay intact.
                return parent.Clone();
            current = parent;
        }
        return null;
    }

    /// <summary>
    /// True when the expression is rooted in a readonly (<c>in</c>) parameter:
    /// a receiver use of the collapsed parent could defensively copy, and a
    /// fixed initializer cannot take its address, so both spellings decline.
    /// </summary>
    private static bool IsReadonlyParameterRoot(Expression expr)
    {
        var current = UnwrapParens(expr);
        while (current is MemberReferenceExpression member)
            current = UnwrapParens(member.Target);
        if (current is not IdentifierExpression id) return false;
        var parameters = id.Ancestors.OfType<MethodDeclaration>()
                .FirstOrDefault()?.Parameters
            ?? id.Ancestors.OfType<ConstructorDeclaration>()
                .FirstOrDefault()?.Parameters
            ?? id.Ancestors.OfType<LocalFunctionDeclarationStatement>()
                .FirstOrDefault()?.Declaration.Parameters;
        return parameters?.Any(p => p.Name == id.Identifier
            && p.ParameterModifier == ReferenceKind.In) == true;
    }

    private static bool IsPlainLvalue(Expression expr) => UnwrapParens(expr) switch
    {
        IdentifierExpression => true,
        MemberReferenceExpression member =>
            member.Annotation<MemberResolveResult>()?.Member is not IProperty,
        ThisReferenceExpression => true,
        PointerReferenceExpression => true,
        UnaryOperatorExpression { Operator: UnaryOperatorType.Dereference } => true,
        _ => false,
    };

    /// <summary>
    /// Proves a field sits at offset zero of its declaring struct: an
    /// explicit <c>[FieldOffset(0)]</c>, or the first instance field of a
    /// sequential-layout struct (the default), or the only instance field
    /// of an auto-layout struct. Explicit layout without a field offset,
    /// auto layout with several fields, a class declaring type (object
    /// header), and readonly fields (a receiver use could defensively
    /// copy) all decline.
    /// </summary>
    internal static bool IsOffsetZeroField(IField field, IType parentType)
    {
        if (field.IsStatic || field.IsConst || field.IsReadOnly) return false;
        var definition = parentType.GetDefinition();
        if (definition is null || definition.Kind != TypeKind.Struct) return false;
        if (!Equals(field.DeclaringTypeDefinition, definition)) return false;
        var instanceFields = definition.Fields
            .Where(f => !f.IsStatic && !f.IsConst).ToList();
        static int? AttributeInt(IEntity entity, string fullName)
        {
            var attribute = entity.GetAttributes()
                .FirstOrDefault(a => a.AttributeType.FullName == fullName);
            if (attribute is null || !attribute.FixedArguments.Any()) return null;
            var value = attribute.FixedArguments.First().Value;
            return value is null or string ? null : Convert.ToInt32(value);
        }
        if (AttributeInt(field, "System.Runtime.InteropServices.FieldOffsetAttribute")
            is { } fieldOffset)
            return fieldOffset == 0;
        if (instanceFields.Any(f => AttributeInt(
                f, "System.Runtime.InteropServices.FieldOffsetAttribute") is not null))
            return false;
        var layoutKind = AttributeInt(
            definition, "System.Runtime.InteropServices.StructLayoutAttribute");
        return layoutKind switch
        {
            2 => false, // Explicit: no field offset proven above.
            3 => instanceFields.Count == 1
                && instanceFields[0].Name == field.Name, // Auto may reorder.
            _ => instanceFields.Count > 0
                && instanceFields[0].Name == field.Name, // Sequential.
        };
    }

    /// <summary>
    /// Pins the slot with a <c>fixed</c> block around the enclosing
    /// statement and rewrites the call to read the pinned pointer. Only
    /// expression and return statements qualify, and only when pinning
    /// before the statement cannot change evaluation: the call must not sit
    /// under a conditional, short-circuit, lambda, await, or yield, and the
    /// statement must contain no other invocation, assignment, or increment
    /// besides the call's own ancestors. Anything else stays visible.
    /// </summary>
    private static void TryPinSlotInFixedBlock(
        InvocationExpression call, Expression slot, AstType fromType,
        SyntaxTree tree, Func<Expression, Expression> replacement)
    {
        if (fromType is ComposedType { ArraySpecifiers.Count: > 0 }
            or ComposedType { HasRefSpecifier: true })
            return;
        var statement = call.Ancestors.OfType<Statement>().FirstOrDefault();
        if (statement is not (ExpressionStatement or ReturnStatement)) return;
        for (AstNode? node = call; node is not null && node != statement; node = node.Parent)
        {
            if (node is ConditionalExpression or LambdaExpression
                or AnonymousMethodExpression
                or UnaryOperatorExpression { Operator: UnaryOperatorType.Await }
                or BinaryOperatorExpression
                {
                    Operator: BinaryOperatorType.ConditionalAnd
                        or BinaryOperatorType.ConditionalOr
                        or BinaryOperatorType.NullCoalescing
                })
                return;
        }
        bool SideEffectOutsideCall(AstNode node) =>
            node is InvocationExpression or AssignmentExpression
                or UnaryOperatorExpression
                {
                    Operator: UnaryOperatorType.Increment
                        or UnaryOperatorType.Decrement
                        or UnaryOperatorType.PostIncrement
                        or UnaryOperatorType.PostDecrement
                }
            && node != call
            && !call.Ancestors.Contains(node)
            && !call.Descendants.Contains(node);
        if (statement.Descendants.Any(SideEffectOutsideCall)) return;
        if (statement.Descendants.Any(n => n is YieldReturnStatement
                or YieldBreakStatement
                or UnaryOperatorExpression { Operator: UnaryOperatorType.Await }))
            return;
        if (AstWalk.Collect<InvocationExpression>(slot).Any()
            || AstWalk.Collect<AssignmentExpression>(slot).Any()
            || IsReadonlyParameterRoot(slot))
            return;

        var usedNames = new HashSet<string>(
            AstWalk.Collect<IdentifierExpression>(tree).Select(i => i.Identifier),
            StringComparer.Ordinal);
        var pinnedName = "__pinnedSlot";
        for (var i = 2; usedNames.Contains(pinnedName); i++)
            pinnedName = $"__pinnedSlot{i}";
        var pinnedType = fromType is ComposedType composed
            ? new ComposedType
            {
                BaseType = composed.BaseType.Clone(),
                PointerRank = composed.PointerRank + 1,
            }
            : new ComposedType { BaseType = fromType.Clone(), PointerRank = 1 };
        var address = new UnaryOperatorExpression(
            UnaryOperatorType.AddressOf, slot.Detach());
        call.ReplaceWith(replacement(new IdentifierExpression(pinnedName)));
        var fixedStatement = new FixedStatement
        {
            Type = pinnedType,
            EmbeddedStatement = new BlockStatement(),
        };
        fixedStatement.Variables.Add(new VariableInitializer(pinnedName, address));
        statement.ReplaceWith(fixedStatement);
        ((BlockStatement)fixedStatement.EmbeddedStatement).Add(statement);
    }

    private static bool IsAddressableSlot(Expression slot) => UnwrapParens(slot) switch
    {
        IdentifierExpression => true,
        // A member access is addressable only as a field; a proven property is not.
        MemberReferenceExpression member =>
            member.Annotation<MemberResolveResult>()?.Member is not IProperty,
        PointerReferenceExpression => true,
        UnaryOperatorExpression { Operator: UnaryOperatorType.Dereference } => true,
        _ => false,
    };

    private static bool CanCallRuntimeAsRef(ICompilation compilation) =>
        compilation.FindType(new FullTypeName("System.Runtime.CompilerServices.Unsafe"))
            .GetMethods(method => method is { Name: "AsRef", IsStatic: true, TypeParameters.Count: 1, Parameters.Count: 1 }
                && method.Parameters[0].ReferenceKind == ReferenceKind.None
                && method.Parameters[0].Type is PointerType pointer
                && pointer.ElementType.IsKnownType(KnownTypeCode.Void)
                && method.ReturnType is ByReferenceType { ElementType: ITypeParameter })
            .Any();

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
            if (call.Target is not MemberReferenceExpression { MemberName: "Reinterpret" or "AsRef", TypeArguments.Count: 1 } mr) continue;
            var rawArg = call.Arguments.Single();
            var unwrappedArg = UnwrapParens(rawArg);
            if (NativeIntrinsicsAst.IsTarget(mr.Target))
            {
                if (unwrappedArg is UnaryOperatorExpression { Operator: UnaryOperatorType.AddressOf, Expression: var addrTarget })
                {
                    rawArg.ReplaceWith(UnwrapParens(addrTarget).Detach());
                    continue;
                }
                if ((unwrappedArg.Annotation<ResolveResult>()?.Type ?? unwrappedArg.Annotation<LocalResolveResult>()?.Type)?.Kind == TypeKind.Pointer)
                {
                    // Lambda form: when the argument is not parenthesized the unwrapped
                    // node is the argument itself, so detaching it into a new cast first
                    // would make ReplaceWith insert that cast into itself.
                    rawArg.ReplaceWith(e => new CastExpression(new PrimitiveType("long"), (Expression)e));
                    continue;
                }
            }
            // A by-reference carrier argument cannot convert to the shim's
            // <c>object</c> parameter (CS1503): a ref struct does not box. The
            // carrier's single native-pointer leaf is exactly the address the
            // reinterpretation consumes, and it boxes, so spell the leaf and
            // keep the visible Reinterpret/AsRef residue around it.
            if (NativeIntrinsicsAst.IsTarget(mr.Target)
                && CarrierLeafField(unwrappedArg) is { } leafField)
            {
                // Lambda form: the unwrapped node may be the argument itself.
                rawArg.ReplaceWith(e => new MemberReferenceExpression((Expression)e, leafField));
                continue;
            }
            if (mr.MemberName != "Reinterpret") continue;
            var arg = unwrappedArg;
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

    /// <summary>
    /// The native-pointer leaf field of a proven <c>System.ByReference&lt;T&gt;</c>
    /// carrier expression, or null when the expression is not proven to be one.
    /// Proof comes from the resolution annotation, the member symbol, or the
    /// printed local declaration — never from the member name alone.
    /// </summary>
    private static string? CarrierLeafField(Expression expr)
    {
        var type = expr.Annotation<ResolveResult>()?.Type
            ?? expr.Annotation<LocalResolveResult>()?.Type;
        if (type is null && expr is MemberReferenceExpression member)
            type = (member.GetSymbol() as IField)?.ReturnType
                ?? (member.GetSymbol() as IProperty)?.ReturnType
                ?? (member.Annotation<MemberResolveResult>()?.Member as IField)?.ReturnType;
        if (type is not null)
        {
            if (type.Name is not ("ByReference" or "ByReference`1")) return null;
            var fields = type.GetDefinition()?.Fields.Where(f => !f.IsStatic).ToArray();
            return fields is { Length: 1 } ? fields[0].Name : "_value";
        }
        if (expr is IdentifierExpression id
            && InScopeLocals(id).FirstOrDefault(l => l.Name == id.Identifier).Type is { } printed
            && printed.ToString().Contains("ByReference<", StringComparison.Ordinal))
            return "_value";
        return null;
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
        static Expression? UnwrapCasts(Expression? e)
        {
            while (true)
            {
                e = UnwrapParens(e);
                if (e is CastExpression ce) { e = ce.Expression; continue; }
                return e;
            }
        }
        static bool IsZeroExpr(Expression? e)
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

    /// <summary>
    /// An iterator factory inlined into a caller in another type lifts as a
    /// direct state-machine allocation plus its initial-state and
    /// <c>this</c> stores. The machine class is hidden behind the
    /// reconstructed factory in its declaring type, so the qualified
    /// allocation names a type that no longer exists in the output
    /// (CS0426); the factory call is the exact source shape. Only the
    /// proven parameterless shape collapses: any captured-parameter store
    /// means the factory takes arguments whose order this tree cannot see,
    /// and a non-initial state store would restart a primed machine, so
    /// both decline and stay visible.
    /// </summary>
    private static void CollapseCrossTypeCoroutineFactories(List<VariableDeclarationStatement> candidates)
    {
        foreach (var decl in candidates)
        {
            if (decl.Parent is not BlockStatement block) continue;
            var v = decl.Variables.Single();
            MemberType? mt = null;
            var validInitialState = true;
            switch (v.Initializer)
            {
                case ObjectCreateExpression { Type: MemberType oceType } oce:
                    mt = oceType;
                    validInitialState = oce.Arguments.Count == 0
                        || (oce.Arguments.Count == 1 && IsInitialState(oce.Arguments.Single()));
                    break;
                // Allocation whose constructor was inlined away:
                // (Outer._Run_d__1)RuntimeHelpers.GetUninitializedObject(typeof(Outer._Run_d__1))
                case CastExpression
                {
                    Type: MemberType castType,
                    Expression: InvocationExpression
                    {
                        Target: MemberReferenceExpression { MemberName: "GetUninitializedObject" },
                        Arguments.Count: 1,
                    } alloc,
                } when alloc.Arguments.Single() is TypeOfExpression { Type: var typeofType }
                    && typeofType.ToString().Contains(castType.MemberName, StringComparison.Ordinal):
                    mt = castType;
                    break;
            }
            if (mt is null || !validInitialState
                || ParseStateMachineFactory(mt.MemberName) is not { } factoryName) continue;
            var stmts = block.Statements.ToList();
            var idx = stmts.IndexOf(decl) + 1;
            var setup = new List<Statement>();
            Expression? receiver = null;
            var bad = false;
            while (idx < stmts.Count && stmts[idx] is ExpressionStatement { Expression: AssignmentExpression { Left: MemberReferenceExpression { Target: IdentifierExpression id } m } a }
                && id.Identifier == v.Name)
            {
                if (m.MemberName is "<>1__state" or "__1__state")
                {
                    if (!IsInitialState(a.Right)) { bad = true; break; }
                }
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
            // The receiver expression moves from its setup store to the use
            // site. That delay is exact only when the use immediately
            // follows the setup, or the receiver is a plain local/this that
            // nothing between setup and use assigns to.
            var useStmt = stmts.FirstOrDefault(s => s.DescendantsAndSelf.Contains(uses[0]));
            var useIndex = useStmt is null ? -1 : stmts.IndexOf(useStmt);
            if (useIndex != idx)
            {
                if (useIndex < idx) continue;
                var between = stmts.Skip(idx).Take(useIndex - idx).ToList();
                var delaySafe = receiver switch
                {
                    ThisReferenceExpression => true,
                    IdentifierExpression rid => !between.Any(s => s.DescendantsAndSelf.Any(n =>
                        n is AssignmentExpression { Left: IdentifierExpression w } && w.Identifier == rid.Identifier
                        || n is VariableDeclarationStatement vd && vd.Variables.Any(x => x.Name == rid.Identifier)
                        || n is DirectionExpression { Expression: IdentifierExpression d } && d.Identifier == rid.Identifier)),
                    _ => false,
                };
                if (!delaySafe) continue;
            }
            uses[0].ReplaceWith(new InvocationExpression(new MemberReferenceExpression(receiver.Clone(), factoryName)));
            foreach (var s in setup) s.Remove();
            decl.Remove();
        }

        // Iterator factories prime the machine at 0 (IEnumerator) or -2
        // (IEnumerable); any other state is a resume point, not a factory.
        static bool IsInitialState(Expression expr) =>
            expr is PrimitiveExpression { Value: 0 or -2 }
            || expr is UnaryOperatorExpression
            {
                Operator: UnaryOperatorType.Minus,
                Expression: PrimitiveExpression { Value: 2 },
            };
    }

    private static string? ParseStateMachineFactory(string memberName)
    {
        if (memberName.StartsWith('<') && memberName.IndexOf(">d__", StringComparison.Ordinal) is > 1 and var idx1)
            return memberName[1..idx1];
        if (memberName.StartsWith('_') && memberName.IndexOf("_d__", StringComparison.Ordinal) is > 1 and var idx2)
            return memberName[1..idx2];
        return null;
    }

}
