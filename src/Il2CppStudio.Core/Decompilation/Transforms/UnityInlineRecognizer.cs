using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.CSharp.Syntax.PatternMatching;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>
/// Unity call shapes the C++ compiler inlined, restored to their source form:
/// <list type="bullet">
/// <item><c>Quaternion.Internal_FromEulerRad(new Vector3(a * k, b * k, c * k))</c> with <c>k = π/180</c> → <c>Quaternion.Euler(a, b, c)</c>
/// (Quaternion.Euler(x, y, z) is exactly <c>Internal_FromEulerRad(new Vector3(x, y, z) * Mathf.Deg2Rad)</c>).</item>
/// <item>A float temp <c>float z = V.z;</c> (pure static vector property, single later use) is inlined, so
/// <c>new Vector3(V.x, V.y, z)</c> can collapse to <c>V</c>.</item>
/// <item><c>T x = default(T); x = default(T);</c> → the first declaration only.</item>
/// </list>
/// </summary>
public static partial class UnityInlineRecognizer
{
    public static void Apply(SyntaxTree tree) => Apply(tree, AstWalk.ScanFlags(tree));

    internal static void Apply(SyntaxTree tree, in TreeFlags flags)
    {
        if (flags.HasVectorOps)
        {
            InlinePureComponentTemps(tree);
            InlineScalarComponentTemps(tree);
            CollapseIdentityVectorCreate(tree);
            CollapseLocalCopyChains(tree);
        }
        if (flags.HasTruncate)
            CollapseBankersRound(tree);
        else if (flags.HasRound)
            CollapseSimpleMathRound(tree);
        RemoveRepeatedDefault(tree);
        if (flags.HasVectorOps)
        {
            SimplifyDegRadRoundtrips(tree);
            foreach (var inv in AstWalk.Collect<InvocationExpression>(tree, static i =>
                i.Arguments.Count == 1 && i.Target is MemberReferenceExpression { MemberName: "Internal_FromEulerRad" or "Internal_ToEulerRad" or "Internal_MakePositive" or "Euler" }))
                TryQuaternionInternal(inv);
            FoldQuaternionMultiply(tree);
        }
    }

}
