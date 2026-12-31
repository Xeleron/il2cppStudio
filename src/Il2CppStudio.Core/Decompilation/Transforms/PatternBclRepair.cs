using System.Diagnostics.CodeAnalysis;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>Member-reference and static-initializer patterns left by the BCL surface of a lifted body.</summary>
internal static class PatternBclRepair
{
    public static void RepairInstanceStatements(List<ExpressionStatement> bclAssignStmts)
    {
        foreach (var s in bclAssignStmts)
        {
            if (s.Parent is null || s.Expression is not AssignmentExpression { Left: MemberReferenceExpression lm2 } bclAssign) continue;
            var unwrappedTarget = CompilePatterns.UnwrapParens(lm2.Target);
            var tType = (lm2.Target.Annotation<ResolveResult>() ?? unwrappedTarget.Annotation<ResolveResult>())?.Type
                ?? (unwrappedTarget as CastExpression)?.Type.Annotation<TypeResolveResult>()?.Type;
            if (tType is not null && tType.Kind != TypeKind.Unknown
                && CompilePatterns.IsSystemNamespace(tType.Namespace)
                && !TypeSystemCache.TypeHasMember(tType, lm2.MemberName))
            {
                if (AstWalk.HasAny(bclAssign.Right, static n => n is InvocationExpression or ObjectCreateExpression)
                    || bclAssign.Right is InvocationExpression or ObjectCreateExpression)
                    s.Expression = bclAssign.Right.Detach();
                else
                    s.Remove();
            }
        }
    }

    public static void RepairOpenGenericReceivers(List<MemberReferenceExpression> allMrs)
    {
        var astBuilder = new TypeSystemAstBuilder();
        foreach (var mr in allMrs)
        {
            if (mr.Parent is null || (mr.Parent is AssignmentExpression a0 && a0.Left == mr)
                || (mr.Parent is InvocationExpression invB && invB.Target == mr))
                continue;
            var enclosingTd0 = mr.GetParent<TypeDeclaration>()?.GetSymbol() as ITypeDefinition;
            var tType = CompilePatterns.InferExprType(mr.Target);
            if (tType is TupleType tuple)
            {
                if (CompilePatterns.RewriteTupleElement(tuple, mr)) continue;
                if (CompilePatterns.IsTuplePositional(tuple, mr.MemberName)) continue;
            }
            if (tType is null || tType.Kind == TypeKind.Unknown
                || !CompilePatterns.IsSystemNamespace(tType.Namespace)
                || CompilePatterns.HasAccessibleMember(tType, mr.MemberName, enclosingTd0)
                // Present but private/internal: the project references are publicized copies, so the access binds.
                || CompilePatterns.HasAnyMember(tType, mr.MemberName)
                || tType.GetNestedTypes().Any(nt => nt.Name == mr.MemberName))
                continue;
            if (tType.FullName == "System.Collections.Generic.KeyValuePair"
                && mr.MemberName is "key" or "_key" or "value" or "_value")
            {
                var prop = mr.MemberName is "key" or "_key" ? "Key" : "Value";
                if (CompilePatterns.HasAccessibleMember(tType, prop, enclosingTd0))
                {
                    mr.MemberName = prop;
                    mr.RemoveAnnotations<ResolveResult>();
                    continue;
                }
            }
            if (tType.Namespace == "System.Collections.Generic" && tType.Name == "Enumerator"
                && mr.MemberName is "current" or "_current"
                && CompilePatterns.HasAccessibleMember(tType, "Current", enclosingTd0))
            {
                mr.MemberName = "Current";
                mr.RemoveAnnotations<ResolveResult>();
                continue;
            }
            // This repair is for receivers whose *instantiation* the resolver could not follow (an open or
            // substituted generic such as `Dictionary<object, object>.Enumerator`). A non-generic receiver names its
            // members literally, so a lookup miss there is a gap in the reference view, not an unresolved
            // instantiation: `System.Math.PI` is a public const in mscorlib, yet it missed here and every `Math.PI`
            // in the export was replaced by `default(float)`, i.e. 0. Leave those references alone.
            if (tType.GetDefinition()?.TypeParameters.Count is not > 0 && tType.TypeArguments.Count == 0)
                continue;

            if (mr.Parent is DirectionExpression dir)
            {
                AstType dirType = dir.Parent is InvocationExpression invD && invD.Annotation<InvocationResolveResult>()?.Member is IMethod mD
                    && CompilePatterns.ArgumentType(invD, mD, dir) is { Kind: not (TypeKind.Unknown or TypeKind.Null) } argTD
                    ? astBuilder.ConvertType(argTD)
                    : new PrimitiveType("int");
                dir.ReplaceWith(CompilePatterns.MakeRefDefaultExpr(dirType));
                continue;
            }
            Expression replacement = mr.Parent switch
            {
                _ when CompilePatterns.IsBooleanContext(mr) => new PrimitiveExpression(false),
                CastExpression ce when ce.Expression == mr
                    && ce.Type.Annotation<TypeResolveResult>()?.Type is { Kind: not (TypeKind.Unknown or TypeKind.Null) } ct =>
                    new DefaultValueExpression(astBuilder.ConvertType(ct)),
                InvocationExpression invArg when invArg.Annotation<InvocationResolveResult>()?.Member is IMethod invM
                    && CompilePatterns.ArgumentType(invArg, invM, mr) is { Kind: not (TypeKind.Unknown or TypeKind.Null) } argT =>
                    new DefaultValueExpression(astBuilder.ConvertType(argT)),
                AssignmentExpression ae when ae.Right == mr
                    && ae.Left.Annotation<ResolveResult>()?.Type is { Kind: not (TypeKind.Unknown or TypeKind.Null) } lt =>
                    new DefaultValueExpression(astBuilder.ConvertType(lt)),
                VariableInitializer vi when vi.Parent is VariableDeclarationStatement vds
                    && vds.Type is not SimpleType { Identifier: "var" } =>
                    new DefaultValueExpression(vds.Type.Clone()),
                BinaryOperatorExpression boe
                    when (boe.Left == mr ? boe.Right : boe.Left)?.Annotation<ResolveResult>()?.Type.Kind == TypeKind.Null =>
                    new NullReferenceExpression(),
                BinaryOperatorExpression boe
                    when (boe.Left == mr ? boe.Right : boe.Left)?.Annotation<ResolveResult>()?.Type is { Kind: not (TypeKind.Unknown or TypeKind.Null) } ot =>
                    new DefaultValueExpression(astBuilder.ConvertType(ot)),
                _ => new PrimitiveExpression(0),
            };
            mr.ReplaceWith(replacement);
        }
    }

    public static void RepairMemberReferences(List<MemberReferenceExpression> allMrs, Func<IMember, bool>? visibleInReference)
    {
        var astBuilder = new TypeSystemAstBuilder();
        foreach (var mr in allMrs)
        {
            if (mr.Parent is null) continue;
            var parentInv = mr.Parent is InvocationExpression inv0 && inv0.Target == mr ? inv0 : null;
            if (parentInv?.Annotation<CompileFixups.DeferredConstructor>() is not null) continue;
            var member = parentInv?.Annotation<InvocationResolveResult>()?.Member
                ?? mr.Annotation<MemberResolveResult>()?.Member;
            if (member is null || member.DeclaringTypeDefinition is not { } declTd)
            {
                if (parentInv is not null && mr.MemberName == "FindEntry")
                    Diagnostics.ShapeCounters.Hit("dictionary-wrapper:findentry-decline=unresolved");
                continue;
            }
            if (member is IField { IsConst: true } obsoleteField
                && obsoleteField.DeclaringTypeDefinition is { Kind: TypeKind.Enum }
                && obsoleteField.GetAttributes().Any(a => a.AttributeType.FullName == "System.ObsoleteAttribute"
                    && a.FixedArguments.Count() >= 2 && a.FixedArguments.ElementAt(1).Value is true)
                && obsoleteField.GetConstantValue() is { } constant)
            {
                mr.ReplaceWith(new CastExpression(astBuilder.ConvertType(obsoleteField.DeclaringType),
                    new PrimitiveExpression(constant)));
                continue;
            }
            var enclosingTd = mr.GetParent<TypeDeclaration>()?.GetSymbol() as ITypeDefinition
                ?? (mr.GetParent<EntityDeclaration>()?.GetSymbol() as IMember)?.DeclaringTypeDefinition;
            if (enclosingTd is null) continue;

            // Module instances can differ for the same assembly (a reference copy versus the decompiled module), so
            // identity alone would report a private/internal member of the *same* assembly as cross-assembly and
            // replace a perfectly legal internal call with a native one.
            var crossAsm = member.ParentModule != enclosingTd.ParentModule
                && !string.Equals(member.ParentModule?.AssemblyName, enclosingTd.ParentModule?.AssemblyName, StringComparison.OrdinalIgnoreCase);
            // ReferencePublicizer publicizes all fields and non-virtual members in cross-assembly references;
            // valid-identifier cross-assembly fields remain bindable, while unspeakable names (<...>) get escaped by
            // IdentifierEscaper in C# source and no longer match metadata in referenced DLLs.
            if (crossAsm && member is IField
                && string.Equals(IdentifierEscaper.Escape(member.Name), member.Name, StringComparison.Ordinal))
                continue;
            // A declined lookup is visible residue. The inaccessible-member
            // fallback would replace the receiver and arguments with a native call.
            if (parentInv is not null && mr.MemberName is "FindEntry" or "TryGetValue")
            {
                if (crossAsm && mr.MemberName == "FindEntry" && member.Name == mr.MemberName)
                    CompilePatterns.TryRemapInaccessibleBinding(parentInv, mr, member, declTd);
                continue;
            }
            if (crossAsm && parentInv is not null && member is IMethod { Name: "TryInsert" }
                && CompilePatterns.TryRemapInaccessibleBinding(parentInv, mr, member, declTd))
                continue;
            var lockedProtectedOverride = member.Accessibility == Accessibility.Protected && member.IsOverride
                && InheritanceHelper.GetBaseMembers(member, includeImplementedInterfaces: false).Any(bm => bm.ParentModule != enclosingTd.ParentModule);
            if ((crossAsm || lockedProtectedOverride) && member.Accessibility != Accessibility.Public)
            {
                var isRewrittenExplicitImpl = (member.IsExplicitInterfaceImplementation
                        || (mr.MemberName != member.Name && member.Name.EndsWith("." + mr.MemberName, StringComparison.Ordinal)))
                    && (mr.Target is ParenthesizedExpression { Expression: CastExpression }
                        || CompilePatterns.HasAccessibleMember(member.DeclaringType, mr.MemberName, enclosingTd));
                if (isRewrittenExplicitImpl)
                    continue;
                // A locked (cross-assembly protected override) member stays callable through
                // base/this from a derived type: the reference copy keeps it protected, and a
                // protected base member is exactly what a derived class may reach that way.
                var derivedOk = member.Accessibility is Accessibility.Protected or Accessibility.ProtectedOrInternal
                    && (enclosingTd.Equals(declTd) || CompilePatterns.IsStrictDerivedType(enclosingTd, declTd))
                    && (!lockedProtectedOverride || mr.Target is BaseReferenceExpression or ThisReferenceExpression);
                if (!derivedOk)
                {
                    if (parentInv is not null)
                    {
                        if (CompilePatterns.TryRemapInaccessibleBinding(parentInv, mr, member, declTd))
                            continue;
                        // The project's reference copy is publicized, so a member that is private here may be public there;
                        // keep the lifted call and let the compiler bind it instead of emitting a native call.
                        if (visibleInReference?.Invoke(member) == true)
                            continue;
                        var nativeCall = new InvocationExpression(
                            NativeIntrinsicsAst.Member("CallNative"),
                            new PrimitiveExpression($"inaccessible:{member.DeclaringType.Name}.{member.Name}"),
                            new PrimitiveExpression(0L), new PrimitiveExpression(0L), new PrimitiveExpression(0L), new PrimitiveExpression(0L));
                        if (parentInv.Parent is ExpressionStatement)
                            parentInv.ReplaceWith(nativeCall);
                        else if (!member.ReturnType.IsKnownType(KnownTypeCode.Void))
                            parentInv.ReplaceWith(new InvocationExpression(
                                NativeIntrinsicsAst.ReinterpretReference(astBuilder.ConvertType(member.ReturnType)),
                                nativeCall));
                        else
                            parentInv.ReplaceWith(nativeCall);
                    }
                    else if (mr.Parent is AssignmentExpression ae && ae.Left == mr && ae.Parent is ExpressionStatement es)
                    {
                        if (ae.Right is InvocationExpression or ObjectCreateExpression || AstWalk.HasAny(ae.Right, static n => n is InvocationExpression or ObjectCreateExpression))
                            es.Expression = ae.Right.Detach();
                        else
                            es.Remove();
                    }
                    else if (mr.Parent is not DirectionExpression && !member.ReturnType.IsKnownType(KnownTypeCode.Void))
                    {
                        mr.ReplaceWith(new DefaultValueExpression(astBuilder.ConvertType(member.ReturnType)));
                    }
                    continue;
                }
            }

            if (mr.Target is ThisReferenceExpression or BaseReferenceExpression) continue;
            if (member.IsStatic || !(member.Accessibility == Accessibility.Protected || (crossAsm && member.Accessibility == Accessibility.ProtectedOrInternal))) continue;
            if (!CompilePatterns.IsStrictDerivedType(enclosingTd, declTd)) continue;
            var tgtT = mr.Target.Annotation<ResolveResult>()?.Type
                ?? (mr.Target as DefaultValueExpression)?.Type?.Annotation<TypeResolveResult>()?.Type;
            if (tgtT is null || tgtT.Equals(enclosingTd) || CompilePatterns.IsStrictDerivedType(tgtT, enclosingTd)) continue;
            mr.Target = new ParenthesizedExpression(new CastExpression(
                astBuilder.ConvertType(enclosingTd),
                new CastExpression(new PrimitiveType("object"), mr.Target.Detach())));
        }
    }

    public static void RepairStaticFieldInitializers(List<VariableDeclarationStatement> staticVarDecls)
    {
        foreach (var vds in staticVarDecls)
        {
            if (vds.Parent is null) continue;
            vds.Type = new PrimitiveType("object");
            foreach (var v in vds.Variables)
                if (v.Initializer is DefaultValueExpression) v.Initializer = new NullReferenceExpression();
        }
    }

    public static void RepairStaticDefaults(List<DefaultValueExpression> staticDefaults)
    {
        foreach (var dve in staticDefaults)
            if (dve.Parent is not null)
                dve.ReplaceWith(new NullReferenceExpression());
    }

    public static void RepairBitNotPatterns(List<UnaryOperatorExpression> bitNots)
    {
        foreach (var u in bitNots)
        {
            if (u.Parent is null) continue;
            var ut = u.Expression.Annotation<ResolveResult>()?.Type;
            if (ut is { Kind: TypeKind.Struct }
                && ut.GetDefinition()?.KnownTypeCode is null or KnownTypeCode.None
                && !CompilePatterns.HasOnesComplementOperator(ut))
            {
                u.Expression = new InvocationExpression(
                    NativeIntrinsicsAst.ReinterpretReference(new PrimitiveType("long")),
                    u.Expression.Detach());
            }
        }
    }

    public static void RepairBooleanCasts(List<CastExpression> boolCasts)
    {
        foreach (var c in boolCasts)
        {
            if (c.Parent is null) continue;
            var isBoolOrBoolIdx = c.Expression.Annotation<ResolveResult>()?.Type.IsKnownType(KnownTypeCode.Boolean) == true
                || (c.Expression is IndexerExpression ie && CompilePatterns.InferExprType(ie.Target) is { } colT
                    && ((colT as ArrayType)?.ElementType ?? (colT.TypeArguments.Count == 1 ? colT.TypeArguments[0] : null))?.IsKnownType(KnownTypeCode.Boolean) == true);
            if (isBoolOrBoolIdx
                && (c.Type.Annotation<TypeResolveResult>()?.Type ?? c.Annotation<ResolveResult>()?.Type) is { Kind: TypeKind.Class } dst
                && !dst.IsKnownType(KnownTypeCode.Object) && !dst.IsKnownType(KnownTypeCode.ValueType))
            {
                c.ReplaceWith(new InvocationExpression(
                    NativeIntrinsicsAst.ReinterpretReference(c.Type.Clone()),
                    c.Expression.Detach()));
            }
        }
    }

    public static void RepairFunctionPointerDelegates(List<ObjectCreateExpression> functionPointerDelegates)
    {
        foreach (var oce in functionPointerDelegates)
        {
            if (oce.Parent is null || oce.Arguments.Count != 2) continue;
            // An ldftn address is a method-group delegate creation, not a
            // function-pointer marshal: fold it back when the method and target
            // are provable, otherwise leave the creation for the unresolved
            // placeholder handling downstream.
            if (UnwrapLdftn(oce.Arguments.ElementAt(1)) is { } methodGroup)
            {
                var methodSym = (UnwrapParens(methodGroup) as MemberReferenceExpression)?.GetSymbol() as IMethod;
                if (methodSym?.IsStatic == true && methodSym.TypeParameters.Count == 0)
                {
                    oce.ReplaceWith(new ObjectCreateExpression(oce.Type.Clone(), methodGroup.Detach()));
                    continue;
                }
                if (!IsNullOrDefault(oce.Arguments.ElementAt(0))
                    && IsPlausibleDelegateTarget(oce.Arguments.ElementAt(0), methodSym)
                    && UnwrapParens(methodGroup) is MemberReferenceExpression mmr)
                {
                    var folded = new MemberReferenceExpression(oce.Arguments.ElementAt(0).Detach(), mmr.MemberName);
                    oce.ReplaceWith(new ObjectCreateExpression(oce.Type.Clone(), folded));
                    continue;
                }
                continue;
            }
            // A real target instance must never be discarded by the marshal form.
            if (!IsNullOrDefault(oce.Arguments.ElementAt(0))) continue;
            var address = oce.Arguments.ElementAt(1).Detach();
            oce.ReplaceWith(new CastExpression(oce.Type.Clone(), new InvocationExpression(
                new MemberReferenceExpression(
                    new TypeReferenceExpression(new MemberType(
                        new MemberType(new MemberType(new SimpleType("System"), "Runtime"), "InteropServices"), "Marshal")),
                    "GetDelegateForFunctionPointer"),
                address,
                new TypeOfExpression(oce.Type.Clone()))));
        }
    }

    private static bool IsPlausibleDelegateTarget(Expression target, IMethod? method)
    {
        if (method?.DeclaringType is not { } decl) return false;
        var targetType = target.Annotation<ResolveResult>()?.Type
            ?? target.Annotation<LocalResolveResult>()?.Type;
        if (targetType is null) return false;
        return targetType.Equals(decl)
            || targetType.GetAllBaseTypes().Any(bt => bt.Equals(decl) || bt.FullName == decl.FullName);
    }

    [return: NotNullIfNotNull(nameof(e))]
    private static Expression? UnwrapParens(Expression? e) => e is ParenthesizedExpression p ? UnwrapParens(p.Expression) : e;

    private static bool IsNullOrDefault(Expression e) => UnwrapParens(e) switch
    {
        NullReferenceExpression => true,
        DefaultValueExpression => true,
        CastExpression cast => IsNullOrDefault(cast.Expression),
        _ => false,
    };

    private static Expression? UnwrapLdftn(Expression e) => UnwrapParens(e) switch
    {
        InvocationExpression { Target: IdentifierExpression { Identifier: "__ldftn" }, Arguments.Count: 1 } i => i.Arguments.Single(),
        CastExpression cast => UnwrapLdftn(cast.Expression),
        _ => null,
    };
}
