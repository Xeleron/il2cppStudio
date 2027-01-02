using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>
/// Flattens a dotted metadata name when the type lists that interface and the name is unique.
/// A MethodImpl identifies a specific dispatch and must stay explicit. Concrete reads of such
/// a property can use its interface when the mapped getter and receiver are unambiguous.
/// </summary>
public static class ExplicitInterfaceFlattening
{
    public static void Apply(AstNode root)
    {
        List<IMethod>? explicitMethods = null;
        foreach (var type in AstWalk.Collect<TypeDeclaration>(root))
        {
            // In an interface, explicit form is how a default implementation provides a base
            // interface's member; flattening it would hide the member instead of implementing it.
            if (type.ClassType == ClassType.Interface) continue;
            var implicitNames = new HashSet<string>(StringComparer.Ordinal);
            foreach (var member in type.Members)
            {
                // A field's name lives on its variables. Flattening onto that name
                // would duplicate the field and could make the getter call itself.
                if (member is FieldDeclaration field)
                    foreach (var variable in field.Variables) implicitNames.Add(variable.Name);
                if (ExplicitImplementation(member) is null && member is not ConstructorDeclaration)
                    implicitNames.Add(member.Name);
            }

            var byName = new Dictionary<string, List<EntityDeclaration>>(StringComparer.Ordinal);
            foreach (var member in type.Members)
                if (ExplicitImplementation(member) is not null)
                {
                    if (!byName.TryGetValue(member.Name, out var list)) byName[member.Name] = list = [];
                    list.Add(member);
                }

            Dictionary<string, IProperty>? explicitReads = null;
            foreach (var (name, implementations) in byName)
            {
                if (implementations.Count != 1 || implicitNames.Contains(name)) continue;
                var member = implementations[0];
                // A MethodImpl identifies a specific interface dispatch. Flattening
                // can silently make another interface bind to the same body.
                if (member.GetSymbol() is IMember { IsExplicitInterfaceImplementation: true } symbol)
                {
                    // A struct receiver cannot be cast to the interface without
                    // boxing a copy, so a concrete-local call has no sound
                    // call-site repair. When exactly one implemented interface
                    // declares this exact signature, flattening the declaration
                    // to an implicit implementation keeps dispatch identical
                    // and lets the concrete local bind directly.
                    if (TryFlattenStructExplicit(type, member, symbol)
                        || TryFlattenStructExplicitProperty(type, member, symbol))
                    {
                        Diagnostics.ShapeCounters.Hit("explicit-interface:flattened-struct");
                        implicitNames.Add(name);
                        continue;
                    }
                    Diagnostics.ShapeCounters.Hit("explicit-interface:kept-methodimpl");
                    if (member is PropertyDeclaration && symbol is IProperty
                        { Getter.Accessibility: Accessibility.Private, IsStatic: false, IsIndexer: false } property)
                        (explicitReads ??= new(StringComparer.Ordinal)).Add(name, property);
                    if (member is MethodDeclaration && symbol is IMethod
                        { IsStatic: false, Accessibility: Accessibility.Private } method
                        && !implicitNames.Contains(name))
                        (explicitMethods ??= []).Add(method);
                    continue;
                }
                var declared = type.BaseTypes.Any(b => SameType(b, ExplicitImplementation(member)!));
                if (!declared) continue;    // an interface this type does not list: leave the qualified form alone
                if (member is IndexerDeclaration indexer && HidesInheritedIndexer(indexer)) continue;
                SetExplicitImplementation(member, null);
                member.Modifiers |= Modifiers.Public;
                implicitNames.Add(name);
            }
            if (explicitReads is not null) QualifyExplicitReads(type, explicitReads);
        }
        if (explicitMethods is not null) QualifyExplicitCalls(root, explicitMethods);
    }

    private static bool TryFlattenStructExplicit(TypeDeclaration type, EntityDeclaration member, IMember symbol)
    {
        if (type.ClassType != ClassType.Struct
            || member is not MethodDeclaration declaration
            || symbol is not IMethod { IsStatic: false, Accessibility: Accessibility.Private } method
            || declaration.Modifiers.HasFlag(Modifiers.Virtual)
            || declaration.Modifiers.HasFlag(Modifiers.Abstract)
            || declaration.Modifiers.HasFlag(Modifiers.Override)
            || declaration.Modifiers.HasFlag(Modifiers.Static)
            // A generic explicit implementation carries no constraints in
            // source; an implicit one must repeat them exactly. Decline
            // rather than reconstruct constraint clauses here.
            || declaration.TypeParameters.Any()
            || method.ExplicitlyImplementedInterfaceMembers.ToArray() is not
                [IMethod { DeclaringType.Kind: TypeKind.Interface } target]
            || target.Name != declaration.Name
            || !SameSignature(method, target)
            || !type.BaseTypes.Any(b => SameType(b, ExplicitImplementation(member)!))
            || type.GetSymbol() is not ITypeDefinition owner)
            return false;
        // Flattening must not make a second implemented interface bind to
        // this body: exactly one interface member in the whole implemented
        // set may carry this name and signature, and it must be the target.
        var matches = AllInterfaces(owner)
            .SelectMany(iface => iface.GetMembers(m => m is IMethod candidate
                && candidate.Name == target.Name && SameSignature(candidate, target)))
            .Cast<IMethod>()
            .ToList();
        // Inherited interface members surface once per deriving interface;
        // collapse exact duplicates, keep distinct declarations distinct.
        matches = matches.Where((m, i) => matches.FindIndex(x => x.Equals(m)) == i).ToList();
        if (matches.Count != 1 || !matches[0].Equals(target))
        {
            Diagnostics.ShapeCounters.Hit("explicit-interface:declined:struct-flatten-ambiguous");
            return false;
        }
        SetExplicitImplementation(member, null);
        declaration.Modifiers = (declaration.Modifiers & ~Modifiers.Private) | Modifiers.Public;
        return true;
    }

    // Same proof as the method case, for a property: a concrete struct
    // local cannot read an explicit property without boxing, and exactly
    // one implemented interface declaring this name and type makes the
    // implicit form dispatch-identical. Indexers decline: their parameter
    // list is part of the signature this check does not compare.
    private static bool TryFlattenStructExplicitProperty(TypeDeclaration type, EntityDeclaration member, IMember symbol)
    {
        if (type.ClassType != ClassType.Struct
            || member is not PropertyDeclaration declaration
            || symbol is not IProperty { IsStatic: false, IsIndexer: false } property
            || property.ExplicitlyImplementedInterfaceMembers.ToArray() is not
                [IProperty { DeclaringType.Kind: TypeKind.Interface } target]
            || target.Name != declaration.Name
            || !property.ReturnType.Equals(target.ReturnType)
            || (property.Getter is null) != (target.Getter is null)
            || (property.Setter is null) != (target.Setter is null)
            || property.Getter is { Accessibility: not Accessibility.Private }
            || property.Setter is { Accessibility: not Accessibility.Private }
            || !type.BaseTypes.Any(b => SameType(b, ExplicitImplementation(member)!))
            || type.GetSymbol() is not ITypeDefinition owner)
            return false;
        var matches = AllInterfaces(owner)
            .SelectMany(iface => iface.GetMembers(m => m is IProperty candidate
                && candidate.Name == target.Name && !candidate.IsIndexer
                && candidate.ReturnType.Equals(target.ReturnType)))
            .Cast<IProperty>()
            .ToList();
        matches = matches.Where((m, i) => matches.FindIndex(x => x.Equals(m)) == i).ToList();
        if (matches.Count != 1 || !matches[0].Equals(target))
        {
            Diagnostics.ShapeCounters.Hit("explicit-interface:declined:struct-flatten-ambiguous");
            return false;
        }
        SetExplicitImplementation(member, null);
        declaration.Modifiers = (declaration.Modifiers & ~Modifiers.Private) | Modifiers.Public;
        return true;
    }

    private static bool SameSignature(IMethod a, IMethod b) =>
        a.TypeParameters.Count == b.TypeParameters.Count
        && a.Parameters.Count == b.Parameters.Count
        && a.Parameters.Zip(b.Parameters).All(pair =>
            pair.First.ReferenceKind == pair.Second.ReferenceKind
            && pair.First.Type.Equals(pair.Second.Type))
        && a.ReturnType.Equals(b.ReturnType);

    private static IEnumerable<IType> AllInterfaces(IType type)
    {
        var seen = new HashSet<IType>();
        var stack = new Stack<IType>(type.DirectBaseTypes.Where(t => t.Kind == TypeKind.Interface));
        while (stack.Count > 0)
        {
            var iface = stack.Pop();
            if (!seen.Add(iface)) continue;
            yield return iface;
            foreach (var parent in iface.DirectBaseTypes.Where(t => t.Kind == TypeKind.Interface))
                stack.Push(parent);
        }
    }

    // A call through a concrete local to a MethodImpl-backed explicit method
    // (the inlined builder driving a state machine is the common shape) has
    // no implicit member to bind to. Cast only the receiver, and only for a
    // class receiver: casting a struct local to the interface would box a
    // copy and silently lose the call's mutations, which is worse than the
    // visible compile error.
    private static void QualifyExplicitCalls(AstNode root, List<IMethod> methods)
    {
        foreach (var call in AstWalk.Collect<InvocationExpression>(root))
        {
            if (call.Target is not MemberReferenceExpression access
                || access.TypeArguments.Any()
                || call.Annotation<InvocationResolveResult>()?.Member is IMethod { IsExtensionMethod: true })
                continue;
            var candidates = methods.Where(m => (m.Name == access.MemberName
                    || m.Name.EndsWith("." + access.MemberName, StringComparison.Ordinal))
                && m.Parameters.Count == call.Arguments.Count).ToList();
            if (candidates.Count == 0) continue;
            var receiver = access.Target;
            var receiverType = receiver switch
            {
                ThisReferenceExpression => access.GetParent<TypeDeclaration>()?.GetSymbol() as IType,
                IdentifierExpression or MemberReferenceExpression => receiver.Annotation<ResolveResult>()?.Type,
                _ => null,
            };
            var matches = candidates.Where(m => receiverType is not null
                && receiverType.Equals(m.DeclaringType)).ToList();
            if (matches.Count != 1)
            {
                Diagnostics.ShapeCounters.Hit("explicit-interface:declined:call-receiver");
                continue;
            }
            var method = matches[0];
            if (receiverType!.Kind != TypeKind.Class)
            {
                Diagnostics.ShapeCounters.Hit("explicit-interface:declined:call-struct-receiver");
                continue;
            }
            if (method.ExplicitlyImplementedInterfaceMembers.ToArray() is not
                    [IMethod { DeclaringType.Kind: TypeKind.Interface } target]
                || target.Name != access.MemberName
                || target.Parameters.Count != method.Parameters.Count
                || !target.Parameters.Select(p => p.Type)
                    .SequenceEqual(method.Parameters.Select(p => p.Type))
                || !target.ReturnType.Equals(method.ReturnType)
                || receiverType.GetMembers(m => m.Name == target.Name
                    && !m.IsExplicitInterfaceImplementation).Any())
            {
                Diagnostics.ShapeCounters.Hit("explicit-interface:declined:call-target");
                continue;
            }
            var iface = new TypeSystemAstBuilder { AlwaysUseGlobal = true }.ConvertType(target.DeclaringType);
            access.Target = new ParenthesizedExpression(new CastExpression(iface, receiver.Detach()));
            Diagnostics.ShapeCounters.Hit("explicit-interface:qualified-call");
        }
    }

    // A reconstructed getter read can lose the interface cast, including on a
    // captured receiver. Keep the private dispatch and cast only the receiver.
    private static void QualifyExplicitReads(TypeDeclaration type, Dictionary<string, IProperty> properties)
    {
        foreach (var access in AstWalk.Collect<MemberReferenceExpression>(type))
        {
            if (!properties.TryGetValue(access.MemberName, out var property)) continue;
            var receiver = access.Target;
            var receiverType = receiver switch
            {
                ThisReferenceExpression => access.GetParent<TypeDeclaration>()?.GetSymbol() as IType,
                IdentifierExpression or MemberReferenceExpression => receiver.Annotation<ResolveResult>()?.Type,
                _ => null,
            };
            if (receiverType is not { Kind: TypeKind.Class } || !receiverType.Equals(property.DeclaringType)
                || access.Parent is AssignmentExpression assignment && assignment.Left == access
                || access.Parent is DirectionExpression or UnaryOperatorExpression
                    { Operator: UnaryOperatorType.Increment or UnaryOperatorType.Decrement
                        or UnaryOperatorType.PostIncrement or UnaryOperatorType.PostDecrement }
                || access.Parent is InvocationExpression call && call.Target == access
                    && call.Annotation<InvocationResolveResult>()?.Member is IMethod { IsExtensionMethod: true })
            {
                Diagnostics.ShapeCounters.Hit("explicit-interface:declined:receiver");
                continue;
            }
            if (property.Getter!.ExplicitlyImplementedInterfaceMembers.ToArray() is not
                    [IMethod { DeclaringType.Kind: TypeKind.Interface, AccessorOwner: IProperty target } getter]
                || target.Name != access.MemberName || !getter.ReturnType.Equals(property.ReturnType)
                || receiverType.GetMembers(m => m.Name == target.Name && !m.IsExplicitInterfaceImplementation).Any())
            {
                Diagnostics.ShapeCounters.Hit("explicit-interface:declined:getter");
                continue;
            }
            var iface = new TypeSystemAstBuilder { AlwaysUseGlobal = true }.ConvertType(getter.DeclaringType);
            access.Target = new ParenthesizedExpression(new CastExpression(iface, receiver.Detach()));
            Diagnostics.ShapeCounters.Hit("explicit-interface:qualified-read");
        }
    }

    private static bool HidesInheritedIndexer(IndexerDeclaration indexer)
    {
        var implementation = indexer.Annotation<IProperty>() ?? indexer.GetSymbol() as IProperty;
        if (implementation?.DeclaringType is not { } owner)
            return false;
        var indexTypes = implementation.Parameters.Select(parameter => parameter.Type).ToArray();
        for (var baseType = owner.DirectBaseTypes.FirstOrDefault(type => type.Kind == TypeKind.Class); baseType is not null;
             baseType = baseType.DirectBaseTypes.FirstOrDefault(type => type.Kind == TypeKind.Class))
        {
            if (baseType.GetProperties(property => property.IsIndexer && property.Accessibility == Accessibility.Public,
                    GetMemberOptions.IgnoreInheritedMembers)
                .Any(property => property.Parameters.Select(parameter => parameter.Type).SequenceEqual(indexTypes))) return true;
        }
        return false;
    }

    private static AstType? ExplicitImplementation(EntityDeclaration member) => member switch
    {
        PropertyDeclaration p => p.PrivateImplementationType,
        MethodDeclaration m => m.PrivateImplementationType,
        IndexerDeclaration i => i.PrivateImplementationType,
        CustomEventDeclaration c => c.PrivateImplementationType,
        _ => null,
    };

    private static void SetExplicitImplementation(EntityDeclaration member, AstType? type)
    {
        switch (member)
        {
            case PropertyDeclaration p: p.PrivateImplementationType = type; break;
            case MethodDeclaration m: m.PrivateImplementationType = type; break;
            case IndexerDeclaration i: i.PrivateImplementationType = type; break;
            case CustomEventDeclaration c: c.PrivateImplementationType = type; break;
        }
    }

    /// <summary>
    /// The two spellings differ only in qualification: the specifier is a <see cref="SimpleType"/> carrying
    /// <c>global::A.B.IWidget</c> while the base list may hold the same interface as a <see cref="MemberType"/>.
    /// </summary>
    private static bool SameType(AstType a, AstType b) => LastIdentifier(a) is { Length: > 2 } x && x == LastIdentifier(b);

    private static string? LastIdentifier(AstType? type) => Unqualified(type switch
    {
        SimpleType s => s.Identifier,
        MemberType m => m.MemberName,
        ComposedType c => LastIdentifier(c.BaseType),
        _ => type?.ToString(),
    });

    /// <summary>
    /// A <see cref="SimpleType"/> holds an unresolved name whole — <c>global::A.B.IWidget</c> is its
    /// <c>Identifier</c> — while the base list may spell the same interface short.
    /// </summary>
    private static string? Unqualified(string? name)
    {
        if (name is null) return null;
        var dot = name.LastIndexOf('.');
        if (dot >= 0) name = name[(dot + 1)..];
        var generic = name.IndexOf('<');
        return generic < 0 ? name : name[..generic];
    }
}
