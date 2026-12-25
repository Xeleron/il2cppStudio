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

}
