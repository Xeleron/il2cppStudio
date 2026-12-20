using System.Reflection.Metadata.Ecma335;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>
/// Declarations of members found by <see cref="CrossTypeAccessScanner"/> become <c>internal</c> (from private /
/// protected) with an explanatory comment; protected virtual/override methods across the assembly widen consistently
/// to <c>protected internal</c> so base and overrides match.
/// </summary>
public static class AccessRelaxer
{
    private const Modifiers Access = Modifiers.Private | Modifiers.Protected | Modifiers.Internal | Modifiers.Public;

    public static void Apply(SyntaxTree tree, IReadOnlySet<uint> tokens)
    {
        var flags = AstWalk.ScanFlags(tree);
        Apply(tree, tokens, in flags);
    }

    internal static List<(uint Token, string DeclaringTypeFullName)> Apply(SyntaxTree tree, IReadOnlySet<uint> tokens, in TreeFlags flags)
    {
        // A protected member accessed through a qualifier the C# protected rules reject (a
        // base-typed or sibling-typed receiver inside a derived type) is a per-tree error, so
        // widen those declarations here before the token-driven pass runs.
        var scanned = ScanCrossTypeAccesses(tree);
        if (scanned.Count > 0)
        {
            var merged = new HashSet<uint>(tokens);
            foreach (var (token, _) in scanned) merged.Add(token);
            tokens = merged;
        }
        var indirectWidened = tokens.Count > 0 ? RelaxTokens(tree, tokens) : null;
        WidenAstCrossTypeAccesses(tree);
        if (flags.HasCompilerGeneratedTypes) WidenSurvivingStateMachines(tree);
        WidenReferencedNestedTypes(tree);
        if (indirectWidened is { Count: > 0 })
        {
            if (scanned.Count == 0) return indirectWidened;
            scanned.AddRange(indirectWidened);
        }
        return scanned;
    }

    /// <summary>
    /// Private members accessed from an unrelated type within this tree, and protected members
    /// accessed through a qualifier that the C# protected-access rules reject (base-typed or
    /// sibling-typed receivers inside a derived type, CS1540), as (metadata token, declaring type
    /// full name). Declarations usually live in other types' trees, so the caller accumulates
    /// these across the image and widens the declaring trees with them (see DecompilerService).
    /// </summary>
    internal static List<(uint Token, string DeclaringTypeFullName)> ScanCrossTypeAccesses(SyntaxTree tree)
    {
        var result = new List<(uint Token, string DeclaringTypeFullName)>();
        var seen = new HashSet<uint>();
        foreach (var mr in AstWalk.Collect<MemberReferenceExpression>(tree))
        {
            var member = AccessedMember(mr);
            if (member is not (IField or IProperty or IMethod)) continue;
            if (member.DeclaringType is null || member.MetadataToken.IsNil) continue;
            // Enum members surface as private literal fields but take no access modifier in C#.
            if (member.DeclaringType.Kind == TypeKind.Enum) continue;
            var declaringDef = member.DeclaringType.GetDefinition();
            if (declaringDef is null) continue;
            var enclosing = mr.GetParent<TypeDeclaration>()?.GetSymbol() as IType;
            var enclosingDef = enclosing?.GetDefinition();
            if (enclosingDef is null) continue;
            if (declaringDef.ParentModule != enclosingDef.ParentModule) continue;
            var violated = member.Accessibility switch
            {
                Accessibility.Private => member is (IField or IProperty)
                    && !enclosingDef.Equals(declaringDef)
                    && !IsNestedWithin(enclosingDef, declaringDef)
                    && !IsNestedWithin(declaringDef, enclosingDef),
                Accessibility.Protected => ViolatesProtectedQualifier(mr, member, declaringDef),
                _ => false,
            };
            if (!violated) continue;
            var token = (uint)MetadataTokens.GetToken(member.MetadataToken);
            if (!seen.Add(token)) continue;
            result.Add((token, declaringDef.FullName));
        }
        return result;
    }

    private static IMember? AccessedMember(MemberReferenceExpression mr)
    {
        var invocation = mr.Parent as InvocationExpression;
        var resolution = mr.Annotation<MemberResolveResult>()
            ?? invocation?.Annotation<MemberResolveResult>();
        var resolved = resolution?.Member
            ?? invocation?.Annotation<InvocationResolveResult>()?.Member
            ?? mr.GetSymbol() as IMember;
        if (resolved is not null) return resolved;

        // Synthesized member references (inlined call reconstruction, property restoration) can
        // lose their member annotations while the receiver still carries its type. Resolve the
        // printed name against the receiver hierarchy so cross-type widening still sees them.
        var enclosingDef = mr.GetParent<TypeDeclaration>()?.GetSymbol() is IType enclosing
            ? enclosing.GetDefinition()
            : null;
        if (enclosingDef is null) return null;
        var receiverType = ResolveReceiverType(mr.Target, mr, enclosingDef, resolution);
        if (receiverType is null or { Kind: TypeKind.Unknown or TypeKind.TypeParameter }) return null;
        return ResolveMemberByReceiverType(receiverType, mr);
    }

    private static IMember? ResolveMemberByReceiverType(IType receiverType, MemberReferenceExpression mr)
    {
        var invocation = mr.Parent as InvocationExpression;
        var isInvocation = invocation is not null && invocation.Target == mr;
        foreach (var type in MemberLookupTypes(receiverType))
        {
            var candidates = type.GetMembers(m => m.Name == mr.MemberName)
                .Where(m => m is (IField or IProperty) || m is IMethod { IsConstructor: false })
                .ToList();
            if (candidates.Count == 0) continue;
            if (isInvocation)
            {
                var methods = candidates.OfType<IMethod>().ToList();
                if (methods.Count == 0) return null;
                if (methods.Count == 1) return methods[0];
                var byArity = methods.Where(m => m.Parameters.Count == invocation!.Arguments.Count).ToList();
                return byArity.Count == 1 ? byArity[0] : null;
            }
            var values = candidates.Where(m => m is IField or IProperty).ToList();
            if (values.Count == 1) return values[0];
            if (values.Count > 1) return null;
            return candidates.Count == 1 ? candidates[0] : null;
        }
        return null;
    }

    private static IEnumerable<IType> MemberLookupTypes(IType receiverType)
    {
        var seen = new HashSet<string>(StringComparer.Ordinal);
        var result = new List<IType>();
        string Key(IType t) => t.FullName + "#" + t.TypeArguments.Count;
        for (var cur = receiverType; cur is not null && seen.Add(Key(cur)); )
        {
            result.Add(cur);
            if (cur.Kind == TypeKind.Interface) break;
            cur = cur.DirectBaseTypes.FirstOrDefault(b => b.Kind == TypeKind.Class);
        }
        foreach (var iface in receiverType.GetAllBaseTypes())
            if (iface.Kind == TypeKind.Interface && seen.Add(Key(iface)))
                result.Add(iface);
        return result;
    }

    private static IType? ResolveReceiverType(Expression? target, MemberReferenceExpression mr,
        ITypeDefinition enclosingDef, MemberResolveResult? resolution)
    {
        target = UnwrapParens(target);
        IType? receiverType = null;
        if (target is CastExpression cast)
        {
            // The printed cast may have been retargeted by an earlier pass while the node's
            // resolution annotation still names the original receiver, so resolve the printed
            // type from a fresh node first.
            var printed = CompileFixups.TypeFromPrinted(new SimpleType(cast.Type.ToString()), enclosingDef.ParentModule?.Compilation, enclosingDef.Namespace);
            var annotated = cast.Type.Annotation<TypeResolveResult>()?.Type;
            receiverType = printed is { Kind: not (TypeKind.Unknown or TypeKind.TypeParameter) }
                ? printed
                : annotated;
        }
        receiverType ??= target?.Annotation<ResolveResult>()?.Type
            ?? target?.Annotation<LocalResolveResult>()?.Type
            ?? resolution?.TargetResult?.Type;
        if (receiverType is null or { Kind: TypeKind.Unknown or TypeKind.TypeParameter })
            receiverType = ResolvePrintedQualifierType(target, mr, enclosingDef);
        return receiverType is null or { Kind: TypeKind.Unknown or TypeKind.TypeParameter }
            ? null
            : receiverType;
    }

    /// <summary>C# rejects <c>protected</c> access through a qualifier that is not the accessing
    /// type or derived from it, even inside a derived class (CS1540). Checks that rule for one
    /// member reference: true when the receiver's static type is outside the derived context.</summary>
    private static bool ViolatesProtectedQualifier(MemberReferenceExpression mr, IMember member, ITypeDefinition declaringDef)
    {
        if (member.IsStatic) return false;
        if (member is IMethod { IsConstructor: true }) return false;
        if (UnwrapParens(mr.Target) is BaseReferenceExpression) return false;
        var context = FindProtectedContext(mr, declaringDef);
        var enclosingDef = mr.GetParent<TypeDeclaration>()?.GetSymbol() is IType enclosing ? enclosing.GetDefinition() : null;
        if (enclosingDef is null) return false;
        // No enclosing type derives from the declaring type: protected access is illegal here altogether.
        if (context is null) return true;
        if (context.Equals(declaringDef)) return false;
        var resolution = mr.Annotation<MemberResolveResult>()
            ?? (mr.Parent as InvocationExpression)?.Annotation<MemberResolveResult>();
        // The printed receiver can carry a later-retargeted concrete cast (a shared generic
        // body's cast replaced by the closed derived type); its syntactic type is authoritative.
        var receiverType = ResolveReceiverType(mr.Target, mr, enclosingDef, resolution);
        if (receiverType is null or { Kind: TypeKind.Unknown or TypeKind.TypeParameter }) return false;
        var receiverDef = receiverType.GetDefinition();
        if (receiverDef is null) return false;
        return !(receiverDef.Equals(context) || DerivesFrom(receiverDef, context));
    }

    /// <summary>Fallback for receivers whose resolution annotation was dropped by a
    /// later pass: resolve the printed receiver identifier from the enclosing
    /// method's parameters/variables or the enclosing type's fields/properties.</summary>
    private static IType? ResolvePrintedQualifierType(Expression? target, MemberReferenceExpression mr, ITypeDefinition enclosingDef)
    {
        if (target is not (IdentifierExpression or MemberReferenceExpression)) return null;
        var compilation = enclosingDef.ParentModule?.Compilation;
        var ns = mr.GetParent<NamespaceDeclaration>()?.Name ?? enclosingDef.Namespace;
        IType? ResolveAst(AstType ast)
        {
            if (ast.Annotation<TypeResolveResult>()?.Type is { Kind: not (TypeKind.Unknown or TypeKind.TypeParameter) } annotated)
                return annotated;
            return CompileFixups.TypeFromPrinted(ast, compilation, ns);
        }
        if (target is IdentifierExpression id)
        {
            for (var md = mr.GetParent<MethodDeclaration>(); md is not null; md = md.GetParent<MethodDeclaration>())
            {
                var param = md.Parameters.FirstOrDefault(p => p.Name == id.Identifier);
                if (param is not null) return ResolveAst(param.Type);
                if (md.Body is null) continue;
                foreach (var vds in md.Body.Descendants.OfType<VariableDeclarationStatement>())
                    if (vds.Variables.Any(v => v.Name == id.Identifier))
                        return ResolveAst(vds.Type);
            }
            for (var td = mr.GetParent<TypeDeclaration>(); td is not null; td = td.GetParent<TypeDeclaration>())
            {
                var field = td.Members.OfType<FieldDeclaration>()
                    .FirstOrDefault(f => f.Variables.Any(v => v.Name == id.Identifier));
                if (field is not null) return ResolveAst(field.ReturnType);
                var prop = td.Members.OfType<PropertyDeclaration>().FirstOrDefault(p => p.Name == id.Identifier);
                if (prop is not null) return ResolveAst(prop.ReturnType);
            }
            return null;
        }
        if (target is MemberReferenceExpression mre)
        {
            IMember? member = mre.Annotation<MemberResolveResult>()?.Member ?? mre.GetSymbol() as IMember;
            return member switch
            {
                IField f => f.ReturnType,
                IProperty p => p.ReturnType,
                _ => null,
            };
        }
        return null;
    }

    private static ITypeDefinition? FindProtectedContext(MemberReferenceExpression mr, ITypeDefinition declaringDef)
    {
        for (var td = mr.GetParent<TypeDeclaration>(); td is not null; td = td.GetParent<TypeDeclaration>())
        {
            var def = td.GetSymbol() switch
            {
                ITypeDefinition d => d,
                IType t => t.GetDefinition(),
                _ => null,
            };
            if (def is null) continue;
            if (def.Equals(declaringDef) || DerivesFrom(def, declaringDef)) return def;
        }
        return null;
    }

    private static bool DerivesFrom(ITypeDefinition type, ITypeDefinition target)
    {
        for (var cur = type; cur is not null; )
        {
            if (cur.Equals(target)) return true;
            var next = cur.DirectBaseTypes.FirstOrDefault(b => b.Kind == TypeKind.Class)?.GetDefinition();
            if (next is null || next.Equals(cur)) break;
            cur = next;
        }
        return false;
    }

    private static Expression? UnwrapParens(Expression? expression)
    {
        while (expression is ParenthesizedExpression paren) expression = paren.Expression;
        return expression;
    }

    private static bool IsNestedWithin(ITypeDefinition inner, ITypeDefinition outer)
    {
        for (var d = inner.DeclaringTypeDefinition; d is not null; d = d.DeclaringTypeDefinition)
            if (d.Equals(outer)) return true;
        return false;
    }

    // Scanner complement: a private field/property whose printed accesses come from
    // an unrelated type (typically through a cast receiver the native scanner could
    // not follow) does not bind (CS0122) unless the declaration widens like the
    // token-driven path above. Nested types keep their legal access either way.
    private static void WidenAstCrossTypeAccesses(SyntaxTree tree)
    {
        var declsByToken = new Dictionary<uint, EntityDeclaration>();
        foreach (var decl in AstWalk.Collect<EntityDeclaration>(tree))
        {
            if (decl.GetSymbol() is IEntity ent)
                declsByToken[(uint)MetadataTokens.GetToken(ent.MetadataToken)] = decl;
        }
        if (declsByToken.Count == 0) return;

        var widened = new HashSet<uint>();
        foreach (var mr in AstWalk.Collect<MemberReferenceExpression>(tree))
        {
            var member = AccessedMember(mr);
            if (member is not (IField or IProperty) || member.Accessibility != Accessibility.Private) continue;
            if (member.DeclaringType is null || member.MetadataToken.IsNil) continue;
            if (member.DeclaringType.Kind == TypeKind.Enum) continue;
            var token = (uint)MetadataTokens.GetToken(member.MetadataToken);
            if (!declsByToken.TryGetValue(token, out var decl) || widened.Contains(token)) continue;
            var enclosing = mr.GetParent<TypeDeclaration>()?.GetSymbol() as IType;
            if (enclosing is null) continue;
            var declaringDef = member.DeclaringType.GetDefinition();
            if (declaringDef is null || enclosing.GetDefinition() is not { } enclosingDef) continue;
            if (enclosingDef.Equals(declaringDef)) continue;
            if (IsNestedWithin(enclosingDef, declaringDef) || IsNestedWithin(declaringDef, enclosingDef)) continue;
            if (decl.Modifiers.HasFlag(Modifiers.Public)) continue;
            decl.Modifiers = (decl.Modifiers & ~Access) | Modifiers.Internal;
            widened.Add(token);
            decl.AddLeadingTrivia(new Comment(" Il2CppStudio: declared private; widened because native code inlined into other types accesses it.", CommentType.SingleLine));
        }
    }

    private static List<(uint Token, string DeclaringTypeFullName)>? RelaxTokens(SyntaxTree tree, IReadOnlySet<uint> tokens)
    {
        var decls = AstWalk.Collect<EntityDeclaration>(tree);
        var widenedProtectedMethodNames = new HashSet<string>(StringComparer.Ordinal);
        foreach (var decl in decls)
            if (decl is MethodDeclaration md
                && md.Modifiers.HasFlag(Modifiers.Protected) && !md.Modifiers.HasFlag(Modifiers.Override)
                && md.GetSymbol() is IEntity ent && tokens.Contains((uint)MetadataTokens.GetToken(ent.MetadataToken)))
                widenedProtectedMethodNames.Add(md.Name);

        // The name heuristic widens sibling overloads in the declaring type even when only
        // one overload is in `tokens`. Record those implicitly widened tokens so overrides
        // in other types (base overload widened -> override must widen too) are retried and
        // do not stay protected and fail with CS0507. Precompute them so an override in the
        // same tree sees the widened base regardless of declaration order.
        List<(uint Token, string DeclaringTypeFullName)>? indirect = null;
        HashSet<uint>? indirectTokens = null;
        if (widenedProtectedMethodNames.Count > 0)
        {
            foreach (var decl in decls)
            {
                if (decl is not MethodDeclaration md || !md.Modifiers.HasFlag(Modifiers.Protected)
                    || md.Modifiers.HasFlag(Modifiers.Override)
                    || !widenedProtectedMethodNames.Contains(md.Name)
                    || md.GetSymbol() is not IEntity ent
                    || HasExternalProtectedBase(decl, ent))
                    continue;
                var token = (uint)MetadataTokens.GetToken(ent.MetadataToken);
                if (tokens.Contains(token) || !(indirectTokens ??= new HashSet<uint>()).Add(token)) continue;
                indirect ??= new List<(uint Token, string DeclaringTypeFullName)>();
                indirect.Add((token, ent.DeclaringTypeDefinition?.FullName ?? ""));
            }
        }

        foreach (var decl in decls)
        {
            if (decl is DestructorDeclaration || decl is ConstructorDeclaration cd && cd.Modifiers.HasFlag(Modifiers.Static)) continue;
            // Enum members take no access modifier in C#; widening one is a syntax error.
            if (decl is EnumMemberDeclaration) continue;
            var symbol = decl.GetSymbol();
            if (symbol is not IEntity entity) continue;
            // Explicit interface implementations take no access modifier at all (CS0106).
            if (entity is IMember { IsExplicitInterfaceImplementation: true } || HasExplicitInterface(decl)) continue;
            var token = (uint)MetadataTokens.GetToken(entity.MetadataToken);
            var inTokens = tokens.Contains(token);

            if (decl is Accessor acc)
            {
                if (acc.Parent is not PropertyDeclaration parentProp || !inTokens) continue;
                if (parentProp.Modifiers.HasFlag(Modifiers.Public))
                {
                    if (parentProp.Getter is {} && parentProp.Setter is {}
                        && (acc.Modifiers & Access) != Modifiers.None)
                        acc.Modifiers = Modifiers.Internal;
                    continue;
                }
                if (parentProp.Modifiers.HasFlag(Modifiers.Override)) continue;
                acc.Modifiers = Modifiers.None;
                var propWasProtected = parentProp.Modifiers.HasFlag(Modifiers.Protected);
                parentProp.Modifiers = (parentProp.Modifiers & ~Access) | (propWasProtected ? Modifiers.Protected | Modifiers.Internal : Modifiers.Internal);
                continue;
            }

            if (decl.Modifiers.HasFlag(Modifiers.Public)) continue;

            // An expression-bodied property (`protected virtual T P => v;`) has no accessor declaration in the tree,
            // so the Accessor branch above never sees its getter token. Treat an inlined accessor as a direct hit on
            // the property, otherwise the base stays `protected` while every override widens to `protected internal`
            // (CS0507) because the override side already matches through bmPropTokens.
            var accessorUsed = entity is IProperty accessorProp && bmPropTokens(accessorProp, tokens);

            var isOverride = decl.Modifiers.HasFlag(Modifiers.Override);
            var baseProtectedWidened = false;
            if (isOverride)
            {
                if (decl is MethodDeclaration md2 && md2.Modifiers.HasFlag(Modifiers.Protected) && entity is IMethod m)
                    baseProtectedWidened = InheritanceHelper.GetBaseMembers(m, includeImplementedInterfaces: false)
                        .Any(bm => !bm.IsOverride && bm.ParentModule == m.ParentModule
                            && (tokens.Contains((uint)MetadataTokens.GetToken(bm.MetadataToken))
                                || (indirectTokens?.Contains((uint)MetadataTokens.GetToken(bm.MetadataToken)) ?? false)));
                else if (decl is PropertyDeclaration pd2 && pd2.Modifiers.HasFlag(Modifiers.Protected) && entity is IProperty prop)
                    baseProtectedWidened = InheritanceHelper.GetBaseMembers(prop, includeImplementedInterfaces: false)
                        .Any(bp => !bp.IsOverride && bp.ParentModule == prop.ParentModule
                            && bmPropTokens(bp, tokens));
                if (!baseProtectedWidened) continue;
            }
            else if (!inTokens && !accessorUsed && !(decl is MethodDeclaration md3 && md3.Modifiers.HasFlag(Modifiers.Protected)
                && widenedProtectedMethodNames.Contains(md3.Name)))
            {
                continue;
            }

            if (!isOverride && HasExternalProtectedBase(decl, entity))
                continue;

            // Only a virtual/abstract member has to keep `protected` (an override elsewhere must match it). For the rest
            // `internal` already reaches every user in the assembly and cannot outrank an internal signature type (CS0051).
            var declaredProtected = decl.Modifiers.HasFlag(Modifiers.Protected);
            var keepProtected = declaredProtected
                && (decl.Modifiers.HasFlag(Modifiers.Virtual) || decl.Modifiers.HasFlag(Modifiers.Abstract)
                    || decl.Modifiers.HasFlag(Modifiers.Override));
            decl.Modifiers = (decl.Modifiers & ~Access) | (keepProtected ? Modifiers.Protected | Modifiers.Internal : Modifiers.Internal);
            if (!isOverride && inTokens)
            {
                decl.AddLeadingTrivia(new Comment($" Il2CppStudio: declared {(declaredProtected ? "protected" : "private")}; widened because native code inlined into other types accesses it.", CommentType.SingleLine));
            }
        }
        return indirect;
    }

    private static bool HasExternalProtectedBase(EntityDeclaration decl, IEntity entity) =>
        decl is MethodDeclaration or PropertyDeclaration
        && decl.Modifiers.HasFlag(Modifiers.Protected)
        && (decl.Modifiers.HasFlag(Modifiers.Virtual) || decl.Modifiers.HasFlag(Modifiers.Abstract))
        && entity is IMember em
        && InheritanceHelper.GetBaseMembers(em, includeImplementedInterfaces: false).Any(bm => bm.ParentModule != em.ParentModule);

    private static bool HasExplicitInterface(EntityDeclaration decl) => decl switch
    {
        MethodDeclaration m => m.PrivateImplementationType is not null,
        PropertyDeclaration p => p.PrivateImplementationType is not null,
        IndexerDeclaration i => i.PrivateImplementationType is not null,
        Accessor a => a.Parent is EntityDeclaration parent && HasExplicitInterface(parent),
        _ => false,
    };

    /// <summary>Tokens of protected base members that a protected override in this tree would widen with,
    /// when those tokens are not yet in <paramref name="tokens"/>. They let the caller retry this tree once
    /// another tree discovers the base access, since widening only the base would make the pair CS0507.</summary>
    internal static List<uint> UnmetOverrideBaseTokens(SyntaxTree tree, IReadOnlySet<uint> tokens)
    {
        var result = new List<uint>();
        var seen = new HashSet<uint>();
        void Add(IMember member)
        {
            if (member is IProperty p)
            {
                if (!p.MetadataToken.IsNil) TryAdd((uint)MetadataTokens.GetToken(p.MetadataToken));
                if (p.Getter is { } g) TryAdd((uint)MetadataTokens.GetToken(g.MetadataToken));
                if (p.Setter is { } s) TryAdd((uint)MetadataTokens.GetToken(s.MetadataToken));
            }
            else if (!member.MetadataToken.IsNil)
                TryAdd((uint)MetadataTokens.GetToken(member.MetadataToken));

            void TryAdd(uint token) { if (seen.Add(token)) result.Add(token); }
        }

        foreach (var decl in AstWalk.Collect<EntityDeclaration>(tree))
        {
            if (!decl.Modifiers.HasFlag(Modifiers.Override) || !decl.Modifiers.HasFlag(Modifiers.Protected)) continue;
            if (decl is not (MethodDeclaration or PropertyDeclaration)) continue;
            if (decl.GetSymbol() is not IMember entity) continue;
            if (entity.IsExplicitInterfaceImplementation) continue;
            foreach (var bm in InheritanceHelper.GetBaseMembers(entity, includeImplementedInterfaces: false))
            {
                if (bm.IsOverride || bm.ParentModule != entity.ParentModule) continue;
                if (bm.Accessibility != Accessibility.Protected) continue;
                var widened = bm is IProperty prop
                    ? bmPropTokens(prop, tokens)
                    : tokens.Contains((uint)MetadataTokens.GetToken(bm.MetadataToken));
                if (widened) continue;
                Add(bm);
            }
        }
        return result;
    }

    private static bool bmPropTokens(IMember bp, IReadOnlySet<uint> tokens) =>
        bp is IProperty p && (!p.MetadataToken.IsNil && tokens.Contains((uint)MetadataTokens.GetToken(p.MetadataToken))
            || (p.Getter is { } g && tokens.Contains((uint)MetadataTokens.GetToken(g.MetadataToken)))
            || (p.Setter is { } s && tokens.Contains((uint)MetadataTokens.GetToken(s.MetadataToken))));

    private static void WidenSurvivingStateMachines(SyntaxTree tree)
    {
        AstWalk.Visit<TypeDeclaration>(tree, static td =>
        {
            if (td.Parent is not TypeDeclaration) return;
            if (!td.Name.Contains(">d", StringComparison.Ordinal) && !td.Name.Contains("_d__", StringComparison.Ordinal)) return;
            for (var cur = td; cur is not null && cur.Parent is TypeDeclaration; cur = cur.Parent as TypeDeclaration)
            {
                var acc = cur.Modifiers & Access;
                if (acc is Modifiers.Private or Modifiers.None)
                    cur.Modifiers = (cur.Modifiers & ~Access) | Modifiers.Internal;
                else if (acc == Modifiers.Protected)
                    cur.Modifiers = (cur.Modifiers & ~Access) | Modifiers.Protected | Modifiers.Internal;
            }
            foreach (var fd in td.Members.OfType<FieldDeclaration>())
            {
                var acc = fd.Modifiers & Access;
                if (acc is Modifiers.Private or Modifiers.None)
                    fd.Modifiers = (fd.Modifiers & ~Access) | Modifiers.Internal;
                else if (acc == Modifiers.Protected)
                    fd.Modifiers = (fd.Modifiers & ~Access) | Modifiers.Protected | Modifiers.Internal;
            }
        });
    }

    private static void WidenReferencedNestedTypes(SyntaxTree tree)
    {
        var nestedPrivateDecls = new List<EntityDeclaration>();
        var members = new List<EntityDeclaration>();
        AstWalk.Visit<EntityDeclaration>(tree, ed =>
        {
            members.Add(ed);
            // Protected nested types matter too: widening a field/member to internal exposes them (CS0052).
            if (ed is TypeDeclaration or DelegateDeclaration && ed.Parent is TypeDeclaration
                && (ed.Modifiers & Access) is Modifiers.Private or Modifiers.None or Modifiers.Protected)
                nestedPrivateDecls.Add(ed);
        });
        if (nestedPrivateDecls.Count == 0) return;

        bool changed;
        do
        {
            changed = false;
            var needsInternal = new HashSet<string>(StringComparer.Ordinal);
            var needsProtected = new HashSet<string>(StringComparer.Ordinal);

            void CollectTypes(AstNode? root, bool isInternalOrPublic, bool isProtected)
            {
                if (root is null) return;
                var stack = new Stack<AstNode>(8);
                stack.Push(root);
                while (stack.Count > 0)
                {
                    var cur = stack.Pop();
                    if (cur is SimpleType st)
                    {
                        if (isInternalOrPublic) needsInternal.Add(st.Identifier);
                        if (isProtected) needsProtected.Add(st.Identifier);
                    }
                    else if (cur is MemberType mt)
                    {
                        if (isInternalOrPublic) needsInternal.Add(mt.MemberName);
                        if (isProtected) needsProtected.Add(mt.MemberName);
                    }
                    var ch = cur.LastChild;
                    while (ch is not null) { stack.Push(ch); ch = ch.PrevSibling; }
                }
            }

            foreach (var member in members)
            {
                var underPrivateNested = false;
                for (AstNode? a = member.Parent; a is not null; a = a.Parent)
                {
                    if (a is TypeDeclaration anc && anc.Parent is TypeDeclaration
                        && (anc.Modifiers & Access) is Modifiers.Private or Modifiers.None)
                    {
                        underPrivateNested = true;
                        break;
                    }
                }
                if (underPrivateNested) continue;

                var acc = member.Modifiers & Access;
                var isInternalOrPublic = acc.HasFlag(Modifiers.Public) || acc.HasFlag(Modifiers.Internal);
                var isProtected = acc.HasFlag(Modifiers.Protected);
                if (!isInternalOrPublic && !isProtected) continue;

                switch (member)
                {
                    case FieldDeclaration fd:
                        CollectTypes(fd.ReturnType, isInternalOrPublic, isProtected);
                        break;
                    case PropertyDeclaration pd:
                        CollectTypes(pd.ReturnType, isInternalOrPublic, isProtected);
                        break;
                    case IndexerDeclaration id:
                        CollectTypes(id.ReturnType, isInternalOrPublic, isProtected);
                        foreach (var p in id.Parameters) CollectTypes(p.Type, isInternalOrPublic, isProtected);
                        break;
                    case MethodDeclaration md:
                        CollectTypes(md.ReturnType, isInternalOrPublic, isProtected);
                        foreach (var p in md.Parameters) CollectTypes(p.Type, isInternalOrPublic, isProtected);
                        break;
                    case ConstructorDeclaration cd:
                        foreach (var p in cd.Parameters) CollectTypes(p.Type, isInternalOrPublic, isProtected);
                        break;
                    case DelegateDeclaration dd:
                        CollectTypes(dd.ReturnType, isInternalOrPublic, isProtected);
                        foreach (var p in dd.Parameters) CollectTypes(p.Type, isInternalOrPublic, isProtected);
                        break;
                    case EventDeclaration ed:
                        CollectTypes(ed.ReturnType, isInternalOrPublic, isProtected);
                        break;
                    case TypeDeclaration td:
                        foreach (var bt in td.BaseTypes) CollectTypes(bt, isInternalOrPublic, isProtected);
                        break;
                }
            }

            foreach (var nested in nestedPrivateDecls)
            {
                if (!needsInternal.Contains(nested.Name)) continue;
                var acc = nested.Modifiers & Access;
                if (acc is Modifiers.Private or Modifiers.None)
                {
                    var targetAcc = needsProtected.Contains(nested.Name) ? Modifiers.Protected | Modifiers.Internal : Modifiers.Internal;
                    nested.Modifiers = (nested.Modifiers & ~Access) | targetAcc;
                    changed = true;
                }
                else if (acc == Modifiers.Protected)
                {
                    nested.Modifiers = (nested.Modifiers & ~Access) | Modifiers.Protected | Modifiers.Internal;
                    changed = true;
                }
            }
        }
        while (changed);
    }
}
