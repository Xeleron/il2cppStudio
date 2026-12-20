using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Decompilation.Transforms;

namespace Il2CppStudio.Core.Decompilation.Transforms.Hygiene;

/// <summary>Small node helpers shared by the hygiene passes.</summary>
internal static class HygieneNodes
{
    // Parameter modifiers are part of the signature: overloads differing only by ref/out/in on a
    // parameter are distinct legal C# members, so a key without them drops one as a duplicate.
    internal static string JoinTypes(AstNodeCollection<ParameterDeclaration> parameters) =>
        string.Join(",", parameters.Select(p => p.ParameterModifier == ReferenceKind.None
            ? p.Type?.ToString() ?? ""
            : p.ParameterModifier + " " + p.Type));
}
