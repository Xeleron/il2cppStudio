using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Decompilation.Transforms.ExplicitInterfaces;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>
/// Late binding repairs for shapes minted after the hygiene stage, where the
/// printed form names no member or converts between types C# cannot convert.
/// Each repair is driven by the resolution annotation on the node, never by
/// name shape alone, and residue stays visible where a repair would have to
/// invent semantics.
/// </summary>
internal static class BindingRepair
{
    public static void Apply(SyntaxTree tree, ICompilation? compilation = null)
    {
        RepairExplicitInterfaceAccesses(tree, compilation);
        RepairTypeParameterPointerCasts(tree);
    }

    /// <summary>
    /// An explicit-interface access minted by inlined-call reconstruction can
    /// print with the metadata name flattened to underscores
    /// (<c>receiver.Ns_Iface_member</c>), which binds to nothing. When the
    /// resolved member is an explicit implementation whose dotted metadata
    /// name flattens to exactly the printed name, restore the interface cast:
    /// <c>((Ns.Iface)receiver).member</c>.
    /// </summary>
    private static void RepairExplicitInterfaceAccesses(SyntaxTree tree, ICompilation? compilation)
    {
        var accesses = new List<(MemberReferenceExpression Access, string Iface, string Name)>();
        foreach (var mr in AstWalk.Collect<MemberReferenceExpression>(tree))
        {
            var member = mr.Annotation<MemberResolveResult>()?.Member
                ?? (mr.Parent as InvocationExpression)?.Annotation<InvocationResolveResult>()?.Member
                ?? mr.GetSymbol() as IMember;
            if (member is not null)
            {
                if (FlattenedExplicitName(member.Name, mr.MemberName) is { } parts)
                    accesses.Add((mr, parts.Interface, parts.Name));
                continue;
            }
            // No annotation: the flattened name alone is not proof. It becomes
            // proof only when exactly one interface in the compilation (main
            // module or references) matches a split of the name and declares
            // the member; ambiguity or absence declines.
            if (compilation is not null && UniqueFlattenedInterface(compilation, mr.MemberName) is { } proven)
                accesses.Add((mr, proven.Interface, proven.Name));
        }
        ExplicitAccessRewriter.Apply(accesses);
    }

    internal static (string Interface, string Name)? UniqueFlattenedInterface(
        ICompilation compilation, string accessName)
    {
        var segments = accessName.Split('_');
        if (segments.Length < 3 || segments.Any(seg => seg.Length == 0)) return null;
        (string Interface, string Name)? found = null;
        for (var k = 2; k < segments.Length; k++)
        {
            var ns = string.Join(".", segments.Take(k - 1));
            var ifaceName = segments[k - 1];
            var memberName = string.Join("_", segments.Skip(k));
            foreach (var module in compilation.Modules)
            {
                var def = module.GetTypeDefinition(new TopLevelTypeName(ns, ifaceName));
                if (def is null || def.Kind != TypeKind.Interface) continue;
                if (!def.Members.Any(m => m.Name == memberName)) continue;
                var candidate = (ns + "." + ifaceName, memberName);
                if (found is { } existing && existing != candidate) return null; // ambiguous
                found = candidate;
            }
        }
        return found;
    }

    /// <summary>
    /// Splits a dotted explicit-implementation metadata name when the printed
    /// access name is that name with dots flattened to underscores (or the
    /// dotted name itself). Null for plain member names and mismatches.
    /// </summary>
    internal static (string Interface, string Name)? FlattenedExplicitName(string memberName, string accessName)
    {
        if (ExplicitMemberNames.Split(memberName) is not { } parts) return null;
        var flattened = memberName.Replace('.', '_');
        return accessName == flattened || accessName == memberName ? parts : null;
    }

    /// <summary>
    /// A cast from an unconstrained type parameter to a pointer type is not a
    /// conversion C# allows, however the native code obtained the address.
    /// Spell it as the visible reinterpret intrinsic (to the address-sized
    /// integer, then cast to the pointer type) instead of emitting source
    /// that cannot bind.
    /// </summary>
    private static void RepairTypeParameterPointerCasts(SyntaxTree tree)
    {
        foreach (var cast in AstWalk.Collect<CastExpression>(tree))
        {
            if (!AstWalk.IsAttachedTo(cast, tree)) continue;
            if (cast.Type is not ComposedType { PointerRank: > 0 }) continue;
            var operand = cast.Expression;
            while (operand is ParenthesizedExpression paren) operand = paren.Expression;
            var operandType = operand.Annotation<ResolveResult>()?.Type
                ?? operand.Annotation<LocalResolveResult>()?.Type;
            if (operandType is not { Kind: TypeKind.TypeParameter }) continue;
            // A pointer type cannot be a generic type argument, so reinterpret
            // to the address-sized integer and cast that to the pointer type.
            var address = NativeIntrinsicsAst.Reinterpret(
                new MemberType(new SimpleType("System"), "IntPtr"), cast.Expression.Detach());
            var replacement = new CastExpression(cast.Type.Clone(), new ParenthesizedExpression(address));
            cast.ReplaceWith(new ParenthesizedExpression(replacement));
        }
    }
}
