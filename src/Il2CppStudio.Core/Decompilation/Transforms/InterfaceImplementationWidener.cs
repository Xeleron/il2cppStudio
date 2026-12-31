using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.TypeSystem;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>
/// Makes non-public implicit interface implementations public.
///
/// C# requires an <em>implicit</em> interface implementation to be <c>public</c>; an explicit one
/// (<c>void IFoo.Bar()</c>) may be private. IL2CPP metadata carries no <c>MethodImpl</c> table, so an explicit
/// implementation in the original C# is indistinguishable from a plain method that happens to match an
/// interface member - ILSpy then prints it as an implicit <c>protected</c>/<c>internal</c>/<c>private</c>
/// implementation, and the compiler rejects it with CS0737. Because CS0737 is a declaration-phase error,
/// Roslyn stops before binding any method body, so the emitted project reports far fewer errors than it has.
///
/// The fix keeps every call site working (unlike rewriting to an explicit implementation, which would hide
/// the member), matches by signature rather than by name only, and touches nothing that is already public.
/// </summary>
public static class InterfaceImplementationWidener
{
    private const Modifiers Access = Modifiers.Private | Modifiers.Protected | Modifiers.Internal | Modifiers.Public;

    public static void Apply(SyntaxTree tree, LanguageVersion languageVersion = LanguageVersion.Latest)
    {
        var types = AstWalk.Collect<TypeDeclaration>(tree);
        if (types.Count == 0) return;

        // Non-public interface members are C# 10 (CS8704 below it). Widening
        // the declaration keeps the public implementations callable.
        if (CSharpLanguageVersions.Normalize(languageVersion) < LanguageVersion.CSharp10_0)
        {
            foreach (var td in types.Where(t => t.ClassType == ClassType.Interface))
            foreach (var decl in td.Members)
            {
                if (decl is not (MethodDeclaration or PropertyDeclaration or IndexerDeclaration or EventDeclaration)) continue;
                // Explicit interface implementations take no access modifier,
                // and an unmodified interface member is already public.
                if ((decl.Modifiers & (Modifiers.Private | Modifiers.Protected | Modifiers.Internal)) == 0) continue;
                if (decl is MethodDeclaration { PrivateImplementationType: not null }
                    or PropertyDeclaration { PrivateImplementationType: not null }
                    or IndexerDeclaration { PrivateImplementationType: not null }) continue;
                decl.Modifiers = (decl.Modifiers & ~Access) | Modifiers.Public;
                if (decl is PropertyDeclaration or IndexerDeclaration or EventDeclaration)
                    foreach (var acc in decl.Children.OfType<Accessor>())
                        acc.Modifiers &= ~Access;
                Diagnostics.ShapeCounters.Hit("langversion-emission:interface-member-widen");
            }
        }

        var widened = new List<IMember>();
        foreach (var td in types)
        {
            if (td.GetSymbol() is not ITypeDefinition typeDef || typeDef.Kind == TypeKind.Interface) continue;
            if (td.Members.Count == 0) continue;

            List<ITypeDefinition>? interfaces = null;
            foreach (var bt in typeDef.DirectBaseTypes)
            {
                if (bt.Kind != TypeKind.Interface || bt.GetDefinition() is not { } idef) continue;
                (interfaces ??= []).Add(idef);
            }
            if (interfaces is null) continue;

            foreach (var decl in td.Members)
            {
                // Accessors inherit their property's modifier; constructors/destructors/operators are never
                // interface implementations.
                if (decl is not (MethodDeclaration or PropertyDeclaration or IndexerDeclaration or EventDeclaration)) continue;
                if (HasExplicitInterface(decl)) continue;
                if (decl.Modifiers.HasFlag(Modifiers.Public)) continue;
                if (decl.GetSymbol() is not IMember member || !ImplementsSome(interfaces, member)) continue;

                decl.Modifiers = (decl.Modifiers & ~Access) | Modifiers.Public;
                widened.Add(member);
                // A public property still fails when its accessor is narrower (`public int X { get; private set; }`
                // cannot implement `int X { get; }`), so drop explicit accessor modifiers as well.
                if (decl is PropertyDeclaration or IndexerDeclaration or EventDeclaration)
                    foreach (var acc in decl.Children.OfType<Accessor>())
                        acc.Modifiers &= ~Access;
            }
        }

        // An override of a widened member must widen with it: C# requires the override's
        // access to match the base declaration exactly (CS0507 otherwise). Each type
        // decompiles in its own tree, so the widened base declaration is usually absent
        // here; widen when the base member itself would widen (it implements an
        // interface and is not already public) or already did in this tree.
        foreach (var td in types)
        foreach (var decl in td.Members)
        {
            if (!decl.Modifiers.HasFlag(Modifiers.Override) || decl.Modifiers.HasFlag(Modifiers.Public)) continue;
            if (HasExplicitInterface(decl)) continue;
            if (decl.GetSymbol() is not IMember member) continue;
            if (!InheritanceHelper.GetBaseMembers(member, includeImplementedInterfaces: false)
                    .Any(bm => BaseMemberWillWiden(bm, widened))) continue;
            decl.Modifiers = (decl.Modifiers & ~Access) | Modifiers.Public;
            if (decl is PropertyDeclaration or IndexerDeclaration or EventDeclaration)
                foreach (var acc in decl.Children.OfType<Accessor>())
                    acc.Modifiers &= ~Access;
        }
    }

    private static bool BaseMemberWillWiden(IMember bm, List<IMember> widened)
    {
        if (widened.Any(w => w.Equals(bm))) return true;
        if (bm.Accessibility == Accessibility.Public) return false;
        if (bm.DeclaringType is not ITypeDefinition def) return false;
        var ifaces = def.DirectBaseTypes
            .Where(bt => bt.Kind == TypeKind.Interface)
            .Select(bt => bt.GetDefinition())
            .OfType<ITypeDefinition>()
            .ToList();
        return ifaces.Count > 0 && ImplementsSome(ifaces, bm);
    }

    private static bool ImplementsSome(List<ITypeDefinition> interfaces, IMember member)
    {
        foreach (var idef in interfaces)
            foreach (var candidate in idef.Members)
                if (Matches(member, candidate))
                    return true;
        return false;
    }

    /// <summary>
    /// The same shape the compiler uses to accept an implicit implementation: name, static-ness and a
    /// parameter/return-type match, with type parameters compared by position (the interface's <c>T</c> is a
    /// different symbol than the implementation's <c>T</c>).
    /// </summary>
    private static bool Matches(IMember impl, IMember iface)
    {
        if (impl.IsStatic != iface.IsStatic || impl.Name != iface.Name) return false;
        return (impl, iface) switch
        {
            (IMethod a, IMethod b) => a.TypeParameters.Count == b.TypeParameters.Count
                && SameParameters(a.Parameters, b.Parameters)
                && SameType(a.ReturnType, b.ReturnType),
            (IProperty a, IProperty b) => a.Parameters.Count == b.Parameters.Count
                && SameParameters(a.Parameters, b.Parameters)
                && a.CanGet == b.CanGet && a.CanSet == b.CanSet
                && SameType(a.ReturnType, b.ReturnType),
            (IEvent a, IEvent b) => SameType(a.ReturnType, b.ReturnType),
            _ => false,
        };
    }

    private static bool SameParameters(IReadOnlyList<IParameter> a, IReadOnlyList<IParameter> b)
    {
        if (a.Count != b.Count) return false;
        for (var i = 0; i < a.Count; i++)
            if (a[i].ReferenceKind != b[i].ReferenceKind || !SameType(a[i].Type, b[i].Type))
                return false;
        return true;
    }

    private static bool SameType(IType a, IType b)
    {
        if (a.Kind == TypeKind.TypeParameter || b.Kind == TypeKind.TypeParameter)
            return a.Kind == b.Kind && a is ITypeParameter pa && b is ITypeParameter pb && pa.Index == pb.Index;
        return string.Equals(a.FullName, b.FullName, StringComparison.Ordinal);
    }

    private static bool HasExplicitInterface(EntityDeclaration decl) => decl switch
    {
        MethodDeclaration m => m.PrivateImplementationType is not null,
        PropertyDeclaration p => p.PrivateImplementationType is not null,
        IndexerDeclaration i => i.PrivateImplementationType is not null,
        _ => false,
    };
}
