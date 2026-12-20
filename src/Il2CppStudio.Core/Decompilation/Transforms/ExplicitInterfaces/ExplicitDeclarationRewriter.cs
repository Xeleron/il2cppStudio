using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Decompilation.Transforms;

namespace Il2CppStudio.Core.Decompilation.Transforms.ExplicitInterfaces;

/// <summary>Turns metadata-named members into C# explicit interface implementations.</summary>
internal static class ExplicitDeclarationRewriter
{
    public static void Apply(List<(EntityDeclaration Member, string Interface, string Name)> declarations, ICompilation? compilation)
    {
        foreach (var (member, rawIface, name) in declarations)
        {
            var iface = ExplicitMemberNames.StripExternAlias(rawIface);
            if (member is MethodDeclaration { PrivateImplementationType: not null } or PropertyDeclaration { PrivateImplementationType: not null }) continue;
            // An explicit indexer has no C# property form in the reference stub (a parameterised property cannot be
            // declared), so the decompiler drops its parameters and `T IList<T>.Item` names a member the interface does
            // not have (CS0539). Restore the real member from metadata, parameters included.
            if (member is PropertyDeclaration indexerProperty && compilation is not null
                && ExplicitIndexerRestorer.Apply(indexerProperty, iface, name, compilation))
                continue;
            if (member is IndexerDeclaration bareIndexer && compilation is not null
                && ExplicitIndexerRestorer.Apply(bareIndexer, iface, name, compilation))
                continue;
            if (member is MethodDeclaration m && (name.StartsWith("get_", StringComparison.Ordinal)
                || name.StartsWith("set_", StringComparison.Ordinal)))
            {
                var isGetter = name.StartsWith("get_", StringComparison.Ordinal);
                var propName = name[4..];
                // Indexer accessors carry their index parameters (a setter's trailing parameter is the value); the
                // synthesized member must keep them, otherwise it names a non-indexer member the interface does not
                // have (CS0539). Non-indexer accessors have no parameters at all.
                ParameterDeclaration[] indexParams = isGetter || m.Parameters.Count < 2
                    ? m.Parameters.Select(p => (ParameterDeclaration)p.Clone()).ToArray()
                    : m.Parameters.Take(m.Parameters.Count - 1).Select(p => (ParameterDeclaration)p.Clone()).ToArray();
                var acc = new Accessor { Body = m.Body.Detach() };
                if (indexParams.Length == 0 && ((isGetter && m.Parameters.Count != 0) || (!isGetter && m.Parameters.Count != 1)))
                {
                    // Not an accessor after all: unqualified parameters mean a plain method with a get_/set_ name.
                    member.Modifiers = Modifiers.None;
                    member.Name = name;
                    if (member is MethodDeclaration plain) plain.PrivateImplementationType = ExplicitMemberNames.QualifiedType(iface);
                    continue;
                }
                var qualified = ExplicitMemberNames.QualifiedType(iface);
                var parentMembers = (m.Parent as TypeDeclaration)?.Members;
                var existing = parentMembers?.FirstOrDefault(p => p switch
                {
                    PropertyDeclaration pd => pd.Name == propName && pd.PrivateImplementationType is not null && ExplicitMemberNames.SameType(pd.PrivateImplementationType, iface),
                    IndexerDeclaration id => id.Name == propName && id.PrivateImplementationType is not null && ExplicitMemberNames.SameType(id.PrivateImplementationType, iface),
                    _ => false,
                });
                if (indexParams.Length > 0)
                {
                    if (existing is IndexerDeclaration idx)
                    {
                        if (isGetter && idx.Getter is null) idx.Getter = acc;
                        else if (!isGetter && idx.Setter is null) idx.Setter = acc;
                        m.Remove();
                        continue;
                    }
                    var indexer = new IndexerDeclaration
                    {
                        ReturnType = (isGetter ? m.ReturnType : m.Parameters.Last().Type).Clone(),
                        PrivateImplementationType = qualified,
                    };
                    foreach (var p in indexParams) indexer.Parameters.Add(p);
                    if (isGetter) indexer.Getter = acc; else indexer.Setter = acc;
                    m.ReplaceWith(indexer);
                    continue;
                }
                if (existing is PropertyDeclaration prop)
                {
                    if (isGetter && prop.Getter is null) prop.Getter = acc;
                    else if (!isGetter && prop.Setter is null) prop.Setter = acc;
                    m.Remove();
                    continue;
                }
                m.ReplaceWith(new PropertyDeclaration
                {
                    ReturnType = (isGetter ? m.ReturnType : m.Parameters.Single().Type).Clone(),
                    PrivateImplementationType = qualified,
                    Name = propName,
                    Getter = isGetter ? acc : default,
                    Setter = isGetter ? default : acc,
                });
                continue;
            }
            member.Modifiers = Modifiers.None;
            member.Name = name;
            switch (member)
            {
                case MethodDeclaration md: md.PrivateImplementationType = ExplicitMemberNames.QualifiedType(iface); break;
                case PropertyDeclaration p: p.PrivateImplementationType = ExplicitMemberNames.QualifiedType(iface); break;
                case CustomEventDeclaration e: e.PrivateImplementationType = ExplicitMemberNames.QualifiedType(iface); break;
            }
        }
    }
}
