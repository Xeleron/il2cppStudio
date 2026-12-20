using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Decompilation.Transforms;

namespace Il2CppStudio.Core.Decompilation.Transforms.ExplicitInterfaces;

/// <summary>Rebuilds an explicit interface indexer from metadata, parameters included.</summary>
internal static class ExplicitIndexerRestorer
{
    /// <summary>Rebuilds a dotted explicit indexer as a real C# indexer using the metadata property's parameters.</summary>
    public static bool Apply(PropertyDeclaration property, string iface, string name, ICompilation compilation)
    {
        if (property.Getter is null && property.Setter is null && property.ExpressionBody is null) return false;
        var metadata = FindMetadataProperty(property, $"{iface}.{name}", compilation);
        if (metadata is null || metadata.Parameters.Count == 0) return false;

        var builder = new TypeSystemAstBuilder();
        var indexer = new IndexerDeclaration
        {
            ReturnType = builder.ConvertType(metadata.ReturnType),
            PrivateImplementationType = ExplicitMemberNames.QualifiedType(iface),
        };
        indexer.AddAnnotation(metadata);
        foreach (var parameter in metadata.Parameters)
            indexer.Parameters.Add(new ParameterDeclaration { Type = builder.ConvertType(parameter.Type), Name = parameter.Name });
        var getter = property.Getter;
        var setter = property.Setter;
        var expressionBody = property.ExpressionBody;
        property.ReplaceWith(indexer);
        if (getter is not null) { getter.Remove(); indexer.Getter = getter; }
        if (setter is not null) { setter.Remove(); indexer.Setter = setter; }
        if (expressionBody is not null) indexer.ExpressionBody = expressionBody.Detach();
        return true;
    }

    /// <summary>Fills the parameters of an explicit indexer the decompiler emitted without them.</summary>
    public static bool Apply(IndexerDeclaration indexer, string iface, string name, ICompilation compilation)
    {
        if (indexer.Parameters.Count != 0) return false;
        var definition = FindDeclaringDefinition(indexer, compilation);
        if (definition is null) return false;
        // The printed interface spelling (keywords, spacing) need not match the metadata
        // name byte-for-byte, so fall back to the interface's simple name.
        var simpleIface = iface[(iface.LastIndexOf('.') + 1)..];
        var tick = simpleIface.IndexOf('<');
        if (tick >= 0) simpleIface = simpleIface[..tick];
        var metadata = definition.GetProperties(p => p.Name == $"{iface}.{name}").FirstOrDefault()
            ?? definition.GetProperties(p => p.Name.EndsWith("." + name) && p.Name.Contains(simpleIface)).FirstOrDefault()
            ?? definition.GetProperties(p => p.Name == name).FirstOrDefault();
        if (metadata is null || metadata.Parameters.Count == 0) return false;

        var builder = new TypeSystemAstBuilder();
        indexer.AddAnnotation(metadata);
        foreach (var parameter in metadata.Parameters)
            indexer.Parameters.Add(new ParameterDeclaration { Type = builder.ConvertType(parameter.Type), Name = parameter.Name });
        return true;
    }

    private static IProperty? FindMetadataProperty(AstNode property, string metadataName, ICompilation compilation)
    {
        var definition = FindDeclaringDefinition(property, compilation);
        if (definition is null) return null;
        var exact = definition.GetProperties(p => p.Name == metadataName).FirstOrDefault();
        if (exact is not null) return exact;
        var leaf = metadataName[(metadataName.LastIndexOf('.') + 1)..];
        var lt = metadataName.IndexOf('<');
        var simpleIface = lt >= 0 ? metadataName[(metadataName.LastIndexOf('.', lt) + 1)..lt] : metadataName;
        return definition.GetProperties(p => p.Name.EndsWith("." + leaf) && p.Name.Contains(simpleIface)).FirstOrDefault()
            ?? definition.GetProperties(p => p.Name == leaf).FirstOrDefault();
    }

    private static ITypeDefinition? FindDeclaringDefinition(AstNode node, ICompilation compilation)
    {
        var ns = string.Empty;
        var types = new List<string>();
        for (var n = node.Parent; n is not null; n = n.Parent)
        {
            if (n is TypeDeclaration td) types.Insert(0, td.Name);
            else if (n is NamespaceDeclaration nd) ns = string.IsNullOrEmpty(ns) ? nd.Name : $"{nd.Name}.{ns}";
        }
        if (types.Count == 0) return null;

        ITypeDefinition? definition = compilation.MainModule.TopLevelTypeDefinitions
            .FirstOrDefault(t => ExplicitMemberNames.DisplayName(t.Name) == types[0] && t.Namespace == ns);
        for (var i = 1; i < types.Count && definition is not null; i++)
            definition = definition.NestedTypes.FirstOrDefault(t => ExplicitMemberNames.DisplayName(t.Name) == types[i]);
        return definition;
    }
}
