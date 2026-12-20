using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Decompilation.Transforms;

namespace Il2CppStudio.Core.Decompilation.Transforms.ExplicitInterfaces;

/// <summary>
/// Keeps a state machine's members reachable on the machine itself. MoveNext is called directly by the inlined
/// builder's Start&lt;TStateMachine&gt;, so a public implicit implementation is what the original compiler output had;
/// SetStateMachine stays an explicit implementation of the async interface.
/// </summary>
internal static class StateMachineImplementationFixer
{
    public static void Apply(List<(TypeDeclaration Type, string Interface)> stateMachines)
    {
        foreach (var (type, iface) in stateMachines)
        {
            var isAsync = iface.EndsWith("IAsyncStateMachine", StringComparison.Ordinal);
            foreach (var m in type.Members.OfType<MethodDeclaration>())
            {
                if (m.Name == "MoveNext" && m.Parameters.Count == 0 && m.PrivateImplementationType is null)
                {
                    m.Modifiers = Modifiers.Public;
                    continue;
                }
                if (!(isAsync && m.Name == "SetStateMachine") || m.PrivateImplementationType is not null
                    || (m.Modifiers & Modifiers.Public) != 0) continue;
                m.Modifiers = Modifiers.None;
                m.PrivateImplementationType = ExplicitMemberNames.QualifiedType(iface);
            }
        }
    }
}
