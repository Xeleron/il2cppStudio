using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Decompilation.Transforms;

namespace Il2CppStudio.Core.Decompilation.Transforms.ExplicitInterfaces;

/// <summary>Naming and matching of the interface a member belongs to.</summary>
internal static class ExplicitMemberNames
{
    internal static string StripExternAlias(string? name)
    {
        if (string.IsNullOrEmpty(name)) return name ?? "";
        return name.IndexOf("::", StringComparison.Ordinal) is > 0 and var c
            && !name.StartsWith("global::", StringComparison.Ordinal)
                ? name[(c + 2)..]
                : name;
    }

    /// <summary>Metadata name without the generic arity suffix (`FastStack`1` → `FastStack`).</summary>
    internal static string DisplayName(string name) => name.IndexOf('`') is var tick and > 0 ? name[..tick] : name;

    internal static bool SameType(AstType? type, string iface)
    {
        var text = type?.ToString();
        if (text is null) return false;
        var bare = iface.StartsWith("global::", StringComparison.Ordinal) ? iface[8..] : iface;
        return text == iface || text == Qualified(iface) || text == "global::" + bare;
    }

    /// <summary>
    /// The `global::` qualification as a real member-type chain. A <see cref="SimpleType"/> whose single
    /// identifier contains `::` prints correctly only when the name also contains a dot; a global-namespace
    /// interface (`global::IFoo`) gets its colons escaped to underscores (`global__IFoo`), which names no
    /// type. Generic names keep the legacy text form, which prints correctly for dotted names.
    /// </summary>
    internal static AstType QualifiedType(string iface)
    {
        var name = iface.StartsWith("global::", StringComparison.Ordinal) ? iface[8..] : iface;
        if (name.Contains('<')) return new SimpleType(Qualified(iface));
        var segments = name.Split('.');
        AstType result = new MemberType { Target = new SimpleType("global"), IsDoubleColon = true, MemberName = segments[0] };
        for (var i = 1; i < segments.Length; i++)
            result = new MemberType { Target = result, MemberName = segments[i] };
        return result;
    }

    /// <summary>
    /// Fully qualified, so a type declared with a namespace-like name cannot capture the interface — a <c>class System</c>
    /// otherwise makes <c>System.Runtime.CompilerServices.IAsyncStateMachine</c> resolve through it (CS0426) and breaks
    /// the implicit implementation (CS0535/CS0538).
    /// </summary>
    internal static string Qualified(string iface) =>
        iface.StartsWith("global::", StringComparison.Ordinal) ? iface : "global::" + iface;

    internal static string? StateMachineInterfaceName(AstType bt) => bt switch
    {
        SimpleType { TypeArguments.Count: 0, Identifier: "IAsyncStateMachine" } => "System.Runtime.CompilerServices.IAsyncStateMachine",
        SimpleType { TypeArguments.Count: 0, Identifier: "IEnumerator" } => "System.Collections.IEnumerator",
        MemberType { TypeArguments.Count: 0, MemberName: "IAsyncStateMachine" } => "System.Runtime.CompilerServices.IAsyncStateMachine",
        MemberType { TypeArguments.Count: 0, MemberName: "IEnumerator", Target: MemberType { MemberName: "Collections", Target: SimpleType { Identifier: "System" or "global::System" } or MemberType { MemberName: "System" } } } => "System.Collections.IEnumerator",
        _ => null,
    };

    internal static bool ContainsOpenTypeParam(string iface) =>
        iface.Contains("<TKey", StringComparison.Ordinal) || iface.Contains("TValue>", StringComparison.Ordinal)
        || iface.Contains("<T>", StringComparison.Ordinal);

    /// <summary>"System.Collections.Generic.IEnumerator&lt;System.Object&gt;.Current" → (interface, "Current"); null for plain names.</summary>
    internal static (string Interface, string Name)? Split(string member)
    {
        var depth = 0;
        for (var i = member.Length - 1; i > 0; i--)
        {
            var c = member[i];
            if (c == '>') depth++;
            else if (c == '<') depth--;
            else if (c == '.' && depth == 0) return (member[..i], member[(i + 1)..]);
        }
        return null;
    }
}
