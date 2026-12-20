using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Decompilation.Transforms;

namespace Il2CppStudio.Core.Decompilation.Transforms.ExplicitInterfaces;

/// <summary>
/// IL2CPP metadata names explicit interface implementations <c>System.Collections.IEnumerator.Current</c> but the stub
/// modules carry no MethodImpl records, so they print as members with dotted names. This restores C#:
/// declarations become <c>object IEnumerator.Current =&gt; …</c> (no modifiers), and accesses
/// <c>x.System.Collections.ICollection.Count</c> become <c>((System.Collections.ICollection)x).Count</c>.
/// </summary>
public static class ExplicitImplementationFixer
{
    public static void Apply(SyntaxTree tree) => Apply(tree, AstWalk.ScanFlags(tree));

    internal static void Apply(SyntaxTree tree, in TreeFlags flags, ICompilation? compilation = null)
    {
        var explicitDecls = new List<(EntityDeclaration Member, string Iface, string Name)>();
        var explicitAccesses = new List<(MemberReferenceExpression Access, string Iface, string Name)>();
        var stateMachines = flags.HasCompilerGeneratedTypes || AstWalk.HasAny<TypeDeclaration>(tree)
            ? new List<(TypeDeclaration Type, string Iface)>()
            : null;

        AstWalk.ForEachNode(tree, n =>
        {
            switch (n)
            {
                case SimpleType st:
                    var strippedSt = ExplicitMemberNames.StripExternAlias(st.Identifier);
                    if (!ReferenceEquals(strippedSt, st.Identifier)) st.Identifier = strippedSt;
                    break;
                case MemberType mt:
                    var strippedMt = ExplicitMemberNames.StripExternAlias(mt.MemberName);
                    if (!ReferenceEquals(strippedMt, mt.MemberName)) mt.MemberName = strippedMt;
                    break;
                case MethodDeclaration or PropertyDeclaration or EventDeclaration when ExplicitMemberNames.Split(((EntityDeclaration)n).Name) is var (iface, name):
                    explicitDecls.Add(((EntityDeclaration)n, iface, name));
                    break;
                case IndexerDeclaration dottedIndexer when ExplicitMemberNames.Split(dottedIndexer.Name) is var (dottedIface, dottedName):
                    explicitDecls.Add((dottedIndexer, dottedIface, dottedName));
                    break;
                case IndexerDeclaration bareIndexer when bareIndexer.Parameters.Count == 0 && bareIndexer.PrivateImplementationType is not null:
                    explicitDecls.Add((bareIndexer, bareIndexer.PrivateImplementationType.ToString(), "Item"));
                    break;
                case PropertyDeclaration bareProperty when bareProperty.Name == "Item" && bareProperty.PrivateImplementationType is not null:
                    explicitDecls.Add((bareProperty, bareProperty.PrivateImplementationType.ToString(), "Item"));
                    break;
                case MemberReferenceExpression mr when ExplicitMemberNames.Split(mr.MemberName) is var (iface, name):
                    explicitAccesses.Add((mr, iface, name));
                    break;
                case TypeDeclaration td when stateMachines is not null && td.BaseTypes.Count > 0:
                    string? smIface = null;
                    foreach (var bt in td.BaseTypes)
                    {
                        var candidate = ExplicitMemberNames.StateMachineInterfaceName(bt);
                        if (candidate is not null)
                        {
                            smIface = candidate;
                            if (candidate == "System.Runtime.CompilerServices.IAsyncStateMachine") break;
                        }
                    }
                    if (smIface is not null)
                        stateMachines.Add((td, smIface));
                    break;
            }
        });

        ExplicitDeclarationRewriter.Apply(explicitDecls, compilation);
        ExplicitAccessRewriter.Apply(explicitAccesses);
        if (stateMachines is not null)
            StateMachineImplementationFixer.Apply(stateMachines);
    }
}
