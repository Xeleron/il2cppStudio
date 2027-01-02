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
        RepairDowncastAssignments(tree);
        RepairDowncastArgumentsAndReturns(tree);
        StripWrongDirectionArgumentCasts(tree);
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
                else if (member.Name == mr.MemberName
                    && member.DeclaringType is { Kind: TypeKind.Interface } declaring
                    && ExpressionType(mr.Target) is { } receiver
                    && NeedsInterfaceReceiverCast(receiver, declaring))
                    // The member lives on a sibling interface the receiver's
                    // static type does not inherit (public element interface
                    // vs its internal companion): the call cannot bind
                    // (CS1061) without casting the receiver to the declaring
                    // interface, which is where dispatch resolved it.
                    accesses.Add((mr, declaring.FullName, member.Name));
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
    /// A local declared with a derived class type is initialized from an
    /// expression whose static type is a base class or an interface the
    /// derived type implements: <c>Derived x = GetElement(0);</c> where
    /// <c>GetElement</c> returns the interface. No implicit conversion
    /// exists (CS0266); the original source necessarily carried the
    /// explicit cast the lift dropped, because the declared type is
    /// already the cast target. Restore it only when both types are
    /// resolved reference types and the target provably derives from or
    /// implements the source type, so the explicit conversion is the one
    /// C# defines for exactly this pair.
    /// </summary>
    private static void RepairDowncastAssignments(SyntaxTree tree)
    {
        foreach (var decl in AstWalk.Collect<VariableDeclarationStatement>(tree))
        {
            if (decl.Type is null) continue;
            var target = decl.Type.Annotation<TypeResolveResult>()?.Type;
            if (target is null) continue;
            foreach (var variable in decl.Variables)
            {
                if (variable.Initializer is not { } initializer) continue;
                if (!NeedsDowncast(initializer, target)) continue;
                variable.Initializer = new CastExpression(
                    (AstType)decl.Type.Clone(), initializer.Detach());
            }
        }
        foreach (var assign in AstWalk.Collect<AssignmentExpression>(tree))
        {
            if (assign.Operator != AssignmentOperatorType.Assign) continue;
            var target = assign.Left.Annotation<ResolveResult>()?.Type
                ?? assign.Left.Annotation<LocalResolveResult>()?.Type
                ?? (assign.Left.Annotation<MemberResolveResult>()?.Member as IField)?.ReturnType
                ?? (assign.Left.Annotation<MemberResolveResult>()?.Member as IProperty)?.ReturnType;
            if (target is null || assign.Right is null) continue;
            if (!NeedsDowncast(assign.Right, target)) continue;
            assign.Right = new CastExpression(
                new TypeSystemAstBuilder().ConvertType(target),
                assign.Right.Detach());
        }
    }

    /// <summary>
    /// The same dropped downcast in argument and return position:
    /// <c>Consume(GetElement(0))</c> where the resolved parameter is the
    /// derived type and the argument's static type is its base/interface,
    /// or <c>return GetElement(0);</c> in a method declared to return the
    /// derived type. The resolved parameter/return type is the cast
    /// target the original source necessarily spelled; restore it under
    /// exactly the assignment proof. By-reference and params parameters
    /// decline: their element conversion is not this shape.
    /// </summary>
    private static void RepairDowncastArgumentsAndReturns(SyntaxTree tree)
    {
        foreach (var invocation in AstWalk.Collect<InvocationExpression>(tree))
        {
            var method = invocation.Annotation<InvocationResolveResult>()?.Member as IMethod
                ?? invocation.Target.GetSymbol() as IMethod;
            if (method is null) continue;
            // An extension call through its receiver omits the first
            // parameter from the argument list; a static spelling includes it.
            var offset = method.IsExtensionMethod
                && invocation.Target is MemberReferenceExpression { Target: not TypeReferenceExpression }
                ? 1 : 0;
            foreach (var (argument, index) in invocation.Arguments
                         .Select((a, i) => (a, i)).ToList())
            {
                var parameter = argument is NamedArgumentExpression namedArg
                    ? method.Parameters.FirstOrDefault(p => p.Name == namedArg.Name)
                    : index + offset < method.Parameters.Count
                        ? method.Parameters[index + offset] : null;
                if (parameter is null || parameter.ReferenceKind != ReferenceKind.None
                    || parameter.IsParams)
                    continue;
                if (argument is NamedArgumentExpression named)
                {
                    if (named.Expression is DirectionExpression) continue;
                    if (NeedsDowncast(named.Expression, parameter.Type))
                        named.Expression = new CastExpression(
                            new TypeSystemAstBuilder().ConvertType(parameter.Type),
                            named.Expression.Detach());
                }
                else
                {
                    if (argument is DirectionExpression) continue;
                    if (NeedsDowncast(argument, parameter.Type))
                    {
                        var cast = new CastExpression(
                            new TypeSystemAstBuilder().ConvertType(parameter.Type),
                            new NullReferenceExpression());
                        invocation.Arguments.InsertBefore(argument, cast);
                        cast.Expression = argument.Detach();
                    }
                }
            }
        }
        foreach (var ret in AstWalk.Collect<ReturnStatement>(tree))
        {
            if (ret.Expression is null) continue;
            // A return inside a lambda or local function targets that
            // callable's return type, not the enclosing method's.
            var crossedCallable = false;
            for (var node = ret.Parent; node is not null and not MethodDeclaration; node = node.Parent)
                if (node is LambdaExpression or AnonymousMethodExpression
                    or LocalFunctionDeclarationStatement)
                    crossedCallable = true;
            if (crossedCallable) continue;
            var target = ret.GetParent<MethodDeclaration>()?.ReturnType
                .Annotation<TypeResolveResult>()?.Type;
            if (target is null) continue;
            if (!NeedsDowncast(ret.Expression, target)) continue;
            ret.Expression = new CastExpression(
                new TypeSystemAstBuilder().ConvertType(target),
                ret.Expression.Detach());
        }
    }

    /// <summary>
    /// An argument whose innermost expression already has exactly the
    /// parameter type, wrapped in a cast chain to an unrelated type
    /// (<c>Fire((Widget)(object)MakeArgs())</c> where the parameter and
    /// <c>MakeArgs()</c> are both the args type): the erased-slot machinery
    /// cast through <c>object</c> to the wrong slot type, and the result
    /// cannot bind to the parameter (CS1503). Strip the chain only when
    /// the outer cast type is disjoint from the parameter type — neither
    /// derives from the other — so no real runtime check is removed: a
    /// cast to a type derived from the parameter could be a genuine
    /// downcast check and stays.
    /// </summary>
    private static void StripWrongDirectionArgumentCasts(SyntaxTree tree)
    {
        foreach (var invocation in AstWalk.Collect<InvocationExpression>(tree))
        {
            var method = invocation.Annotation<InvocationResolveResult>()?.Member as IMethod
                ?? invocation.Target.GetSymbol() as IMethod;
            if (method is null) continue;
            foreach (var (argument, index) in invocation.Arguments.Select((a, i) => (a, i)))
            {
                var value = argument is NamedArgumentExpression named ? named.Expression : argument;
                var parameter = argument is NamedArgumentExpression namedArg
                    ? method.Parameters.FirstOrDefault(p => p.Name == namedArg.Name)
                    : index < method.Parameters.Count ? method.Parameters[index] : null;
                if (parameter is null || parameter.ReferenceKind != ReferenceKind.None) continue;
                var outer = value;
                while (outer is ParenthesizedExpression paren) outer = paren.Expression;
                if (outer is not CastExpression cast) continue;
                var outerType = cast.Type.Annotation<TypeResolveResult>()?.Type
                    ?? cast.Annotation<ResolveResult>()?.Type;
                var inner = cast.Expression;
                while (inner is CastExpression innerCast) inner = innerCast.Expression;
                while (inner is ParenthesizedExpression innerParen) inner = innerParen.Expression;
                var innerType = ExpressionType(inner);
                if (outerType is null || innerType is null) continue;
                if (!IsWrongDirectionCast(innerType, outerType, parameter.Type)) continue;
                value.ReplaceWith(inner.Detach());
            }
        }
    }

    internal static bool NeedsInterfaceReceiverCast(IType receiver, IType declaring)
    {
        if (declaring.Kind != TypeKind.Interface) return false;
        if (receiver.Equals(declaring)) return false;
        // Struct receivers would box a copy and lose mutations; decline.
        if (receiver.Kind is not (TypeKind.Class or TypeKind.Interface)) return false;
        // Already binds through inheritance: no cast needed.
        return !receiver.GetAllBaseTypes().Any(b => b.Equals(declaring));
    }

    internal static bool IsWrongDirectionCast(IType inner, IType outer, IType parameter)
    {
        if (!inner.Equals(parameter)) return false;
        if (outer.Equals(parameter)) return false;
        if (inner.IsReferenceType != true || outer.IsReferenceType != true
            || parameter.IsReferenceType != true)
            return false;
        // Disjoint: neither direction is an implicit reference conversion,
        // so the cast cannot be a genuine check on the value.
        return !outer.GetAllBaseTypes().Any(b => b.Equals(parameter))
            && !parameter.GetAllBaseTypes().Any(b => b.Equals(outer));
    }

    private static IType? ExpressionType(Expression expression) =>
        expression.Annotation<ResolveResult>()?.Type
        ?? expression.Annotation<LocalResolveResult>()?.Type
        ?? (expression.Annotation<MemberResolveResult>()?.Member as IField)?.ReturnType
        ?? (expression.Annotation<MemberResolveResult>()?.Member as IProperty)?.ReturnType
        ?? (expression is InvocationExpression inner
            ? (inner.Annotation<InvocationResolveResult>()?.Member as IMethod)?.ReturnType
                ?? (inner.Target.GetSymbol() as IMethod)?.ReturnType
            : null);

    internal static bool NeedsDowncast(Expression source, IType target)
    {
        var operand = source;
        while (operand is ParenthesizedExpression paren) operand = paren.Expression;
        if (operand is CastExpression or NullReferenceExpression
            or DefaultValueExpression or ObjectCreateExpression
            or ConditionalExpression or AsExpression or IsExpression)
            return false;
        var sourceType = ExpressionType(operand)
            ?? ((operand.Parent as InvocationExpression)
                ?.Annotation<InvocationResolveResult>()?.Member is IMethod method
                ? method.ReturnType : null);
        return sourceType is not null && IsDowncastPair(sourceType, target);
    }

    internal static bool IsDowncastPair(IType source, IType target)
    {
        if (source.IsReferenceType != true || target.IsReferenceType != true)
            return false;
        if (source.Equals(target)) return false;
        if (target.Kind is TypeKind.Interface or TypeKind.TypeParameter
            or TypeKind.Array or TypeKind.Delegate)
            return false;
        // Implicit conversion target -> source exists exactly when source
        // is among target's base types/interfaces; the reverse needs the
        // explicit cast. Anything else is not this shape.
        return target.GetAllBaseTypes().Any(b => b.Equals(source));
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
