using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Decompilation.Transforms.ExplicitInterfaces;
using Attribute = ICSharpCode.Decompiler.CSharp.Syntax.Attribute;

namespace Il2CppStudio.Core.Decompilation.Transforms;

public static partial class CompileFixups
{
    // Rebuilt signatures and attributes may be introduced after using directives
    // are collected. A bare identifier alone cannot decide which type to import.
    internal static void QualifyDeclarationTypes(SyntaxTree tree)
    {
        var imports = AstWalk.Collect<UsingDeclaration>(tree).Select(u => u.Namespace).ToHashSet(StringComparer.Ordinal);
        foreach (var simple in AstWalk.Collect<SimpleType>(tree))
        {
            if (simple.Parent is null or TypeReferenceExpression or UsingDeclaration
                || simple.Parent is MemberType member && member.Target == simple
                || simple.Ancestors.Any(a => a is Statement or Expression or UsingAliasDeclaration)) continue;
            var attribute = simple.Parent as Attribute;
            var definition = simple.Annotation<TypeResolveResult>()?.Type.GetDefinition()
                ?? (attribute?.GetSymbol() as IMethod)?.DeclaringTypeDefinition;
            if (definition is null)
            {
                if (attribute is not null) ShapeCounters.Hit("declaration-type:declined:unresolved-attribute");
                continue;
            }
            var parent = definition.DeclaringTypeDefinition;
            var ns = definition.Namespace;
            if (parent is null)
            {
                if (ns.Length == 0 || imports.Contains(ns) || simple.Ancestors.OfType<NamespaceDeclaration>()
                    .Any(n => n.Name == ns || n.Name.StartsWith(ns + ".", StringComparison.Ordinal))) continue;
            }
            else if (simple.Ancestors.OfType<TypeDeclaration>().Any(t => parent.Equals(t.GetSymbol()))) continue;

            if ((definition.Name != simple.Identifier && (attribute is null || definition.Name != simple.Identifier + "Attribute"))
                || parent is { TypeParameterCount: > 0 } || definition.TypeParameterCount != simple.TypeArguments.Count)
            {
                ShapeCounters.Hit("declaration-type:declined:identity");
                continue;
            }

            if (ExplicitMemberNames.QualifiedType(definition.FullName) is not MemberType type)
            {
                ShapeCounters.Hit("declaration-type:declined:spelling");
                continue;
            }
            foreach (var argument in simple.TypeArguments.ToList()) type.TypeArguments.Add(argument.Detach());
            foreach (var annotation in simple.Annotations) type.AddAnnotation(annotation);
            simple.ReplaceWith(type);
            ShapeCounters.Hit(attribute is not null ? "declaration-type:attribute"
                : parent is null ? "declaration-type:missing-using" : "declaration-type:nested");
        }
    }
}
