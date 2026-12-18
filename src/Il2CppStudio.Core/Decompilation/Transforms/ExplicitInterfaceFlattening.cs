using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.TypeSystem;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>
/// Prints an explicit interface implementation as the plain member it backs when nothing can collide with it:
/// <c>Action global::A.B.IWidget.ClickAction { get; set; }</c> → <c>public Action ClickAction { … }</c>.
///
/// IL2CPP keeps the metadata name <c>IWidget.get_ClickAction</c> for the methods that implement a property, so ILSpy
/// prints them as explicit implementations. The type then has no member called <c>ClickAction</c>, and any code that
/// reaches it through the concrete type — a compiler-generated display class holding <c>__4__this</c>, most often —
/// does not compile. Naming the member after the interface member makes it an implicit implementation instead: the
/// same methods, the same interface wiring, and one name that both spellings can read.
///
/// Only a name this type declares exactly once, and only through one explicit implementation of an interface the type
/// lists as a base, is flattened; anything the type already declares implicitly keeps its explicit form, so no member
/// is ever emitted twice and no interface member can lose its implementation.
/// </summary>
public static class ExplicitInterfaceFlattening
{
    public static void Apply(AstNode root)
    {
        foreach (var type in AstWalk.Collect<TypeDeclaration>(root))
        {
            // In an interface, explicit form is how a default implementation provides a base
            // interface's member; flattening it would hide the member instead of implementing it.
            if (type.ClassType == ClassType.Interface) continue;
            var implicitNames = new HashSet<string>(StringComparer.Ordinal);
            foreach (var member in type.Members)
            {
                // A field's name lives on its variables, and `Name` is empty for one; `MenuButton` really does have a
                // `ButtonAction` field beside the interface property, and flattening that property onto the field's
                // name would both duplicate it and make the getter return itself.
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

            foreach (var (name, implementations) in byName)
            {
                if (implementations.Count != 1 || implicitNames.Contains(name)) continue;
                var member = implementations[0];
                var declared = type.BaseTypes.Any(b => SameType(b, ExplicitImplementation(member)!));
                if (!declared) continue;    // an interface this type does not list: leave the qualified form alone
                if (member is IndexerDeclaration indexer && HidesInheritedIndexer(indexer)) continue;
                SetExplicitImplementation(member, null);
                member.Modifiers |= Modifiers.Public;
                implicitNames.Add(name);
            }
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

    private static string LastIdentifier(AstType type) => Unqualified(type switch
    {
        SimpleType s => s.Identifier,
        MemberType m => m.MemberName,
        ComposedType c => LastIdentifier(c.BaseType),
        _ => type.ToString(),
    });

    /// <summary>
    /// A <see cref="SimpleType"/> holds an unresolved name whole — <c>global::A.B.IWidget</c> is its
    /// <c>Identifier</c> — while the base list may spell the same interface short.
    /// </summary>
    private static string Unqualified(string name)
    {
        var dot = name.LastIndexOf('.');
        if (dot >= 0) name = name[(dot + 1)..];
        var generic = name.IndexOf('<');
        return generic < 0 ? name : name[..generic];
    }
}
