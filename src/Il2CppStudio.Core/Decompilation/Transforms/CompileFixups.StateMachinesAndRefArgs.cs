using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Decompilation.Transforms.Casts;
using Il2CppStudio.Core.Decompilation.Transforms.ErasedArguments;
using Il2CppStudio.Core.Decompilation.Transforms.ExplicitInterfaces;
using Il2CppStudio.Core.Decompilation.Transforms.Iterators;
using Il2CppStudio.Core.Decompilation.Transforms.Reinterprets;
using Il2CppStudio.Core.Workspace;
using CallInstruction = ICSharpCode.Decompiler.IL.CallInstruction;
using static Il2CppStudio.Core.Decompilation.Transforms.ErasedArguments.ErasedArgumentWitnesses;

namespace Il2CppStudio.Core.Decompilation.Transforms;

public static partial class CompileFixups
{
    /// <summary>
    /// <c>((Owner._Move_d__12)(object)this).__m__Finally1()</c>: the lifted <c>finally</c> body calls the compiler's cleanup
    /// method through a state-machine type, which is never emitted (CS0426). Those methods only release the enumerator
    /// temporaries the coroutine reconstruction already hoisted, so the leftover call is dropped.
    /// </summary>
    internal static void DropHiddenStateMachineCalls(SyntaxTree tree)
    {
        foreach (var stmt in AstWalk.Collect<ExpressionStatement>(tree))
        {
            if (stmt.Parent is null) continue;
            if (stmt.Expression is not InvocationExpression { Target: MemberReferenceExpression { MemberName: var name } target }) continue;
            if (!name.StartsWith("__m__Finally", StringComparison.Ordinal)) continue;
            if (UnwrapParens(target.Target) is not CastExpression cast) continue;
            var typeName = cast.Type is MemberType mt ? mt.MemberName : cast.Type is SimpleType st ? st.Identifier : null;
            if (typeName is null || !IsStateMachineTypeName(typeName)) continue;
            stmt.Remove();
        }
    }

    /// <summary>A compiler-generated state-machine type name (<c>&lt;Move&gt;d__12</c> as the lift spells it).</summary>
    private static bool IsStateMachineTypeName(string name)
    {
        var marker = name.IndexOf("_d__", StringComparison.Ordinal);
        return marker > 0 && marker + 4 < name.Length && name[(marker + 4)..].All(char.IsAsciiDigit);
    }

    /// <summary>An iterator factory's result type: the enumerator/enumerable interface it returns or the
    /// compiler-generated state-machine type it materialises.</summary>
    private static bool IsIteratorFactoryType(IType? type)
    {
        if (type is null) return false;
        var def = type.GetDefinition() ?? type;
        return def.Name is "IEnumerator" or "IEnumerable"
            || IsStateMachineTypeName(def.Name)
            || def.FullName is "System.Collections.IEnumerator" or "System.Collections.IEnumerable";
    }

    /// <summary>
    /// A reinterpretation written as a pointer only to be dereferenced — <c>ref *(Vector3*)Reinterpret&lt;Vector3&gt;(x)</c> —
    /// dropped the address it started from: the value itself is reinterpreted, and a value cannot be cast to a pointer.
    /// The reference form is the same operation, and is what the dereference wanted.
    /// </summary>
    private static void RetargetValuePointerCasts(SyntaxTree tree)
    {
        foreach (var cast in AstWalk.Collect<CastExpression>(tree))
        {
            if (cast.Parent is null) continue;
            if (cast.Type is not ComposedType { PointerRank: > 0, BaseType: not PrimitiveType { Keyword: "void" } } pointer) continue;
            var operand = UnwrapParens(cast.Expression);
            if (operand is PrimitiveExpression { Value: float or double } fpLit)
            {
                var isZero = fpLit.Value is float fv ? fv == 0f : fpLit.Value is double dv && dv == 0d;
                cast.Expression = isZero
                    ? new PrimitiveExpression(0)
                    : NativeIntrinsicsAst.Reinterpret(new SimpleType("nint"), fpLit.Detach());
                continue;
            }
            var opType = operand.Annotation<ResolveResult>()?.Type ?? operand.Annotation<LocalResolveResult>()?.Type;
            if (opType is not null && (opType.IsKnownType(KnownTypeCode.Single) || opType.IsKnownType(KnownTypeCode.Double)))
            {
                cast.Expression = NativeIntrinsicsAst.Reinterpret(new SimpleType("nint"), operand.Detach());
                continue;
            }
            if (pointer.PointerRank != 1) continue;
            if (operand is UnaryOperatorExpression { Operator: UnaryOperatorType.AddressOf, Expression: var rawAddr })
            {
                var addrInner = UnwrapParens(rawAddr);
                if (addrInner is MemberReferenceExpression or IndexerExpression
                    && (addrInner is MemberReferenceExpression mrAddr ? mrAddr.Target : ((IndexerExpression)addrInner).Target)
                        .Annotation<ResolveResult>()?.Type is not PointerType)
                {
                    AstNode castAnchor = cast;
                    while (castAnchor.Parent is ParenthesizedExpression) castAnchor = castAnchor.Parent;
                    if (castAnchor.Parent is PointerReferenceExpression pre && pre.Target == castAnchor)
                    {
                        var asRef = NativeIntrinsicsAst.AsRef(pointer.BaseType.Clone(), addrInner.Detach());
                        pre.ReplaceWith(new MemberReferenceExpression(asRef, pre.MemberName, pre.TypeArguments.Select(t => (AstType)t.Clone()).ToArray()));
                    }
                    else if (castAnchor.Parent is UnaryOperatorExpression { Operator: UnaryOperatorType.Dereference } deref)
                    {
                        deref.ReplaceWith(NativeIntrinsicsAst.Reinterpret(pointer.BaseType.Clone(), addrInner.Detach()));
                    }
                    else if (castAnchor.Parent is CastExpression { Type: PrimitiveType { Keyword: "object" } } objectCast
                        && (objectCast.Parent is MemberReferenceExpression or CastExpression))
                    {
                        // (T)(object)(&field).Member: the object cast of a managed pointer cannot
                        // bind (CS0030). AsRef<T>(field) supplies the managed reference the outer
                        // cast and member access need; the (object) wrapper is dropped.
                        var asRef = NativeIntrinsicsAst.AsRef(pointer.BaseType.Clone(), addrInner.Detach());
                        objectCast.ReplaceWith(asRef);
                    }
                    else
                    {
                        cast.ReplaceWith(NativeIntrinsicsAst.AsPointer(pointer.BaseType.Clone(), addrInner.Detach()));
                    }
                }
                continue;
            }
            if (operand is not InvocationExpression inv)
            {
                var member = cast.Parent is ParenthesizedExpression paren ? paren.Parent : cast.Parent;
                if (operand is IdentifierExpression or ThisReferenceExpression
                    && operand.Annotation<ResolveResult>()?.Type.IsReferenceType == true
                    && member is PointerReferenceExpression { MemberName: "Dispose", Parent: InvocationExpression { Arguments.Count: 0 } dispose }
                    && dispose.Parent is ExpressionStatement statement
                    && dispose.Annotation<InvocationResolveResult>()?.Member is IMethod method
                    && method.DeclaringType.Name == "Enumerator"
                    && method.DeclaringType.DeclaringType?.FullName == "System.Collections.Generic.List")
                {
                    // The framework's List<T>.Enumerator.Dispose is empty. A folded call can inherit
                    // a stale reference register as this, which cannot address an enumerator.
                    statement.Remove();
                    continue;
                }
                if (operand is ThisReferenceExpression
                    || (operand.Annotation<ResolveResult>()?.Type ?? operand.Annotation<LocalResolveResult>()?.Type)
                        is { IsReferenceType: true, Kind: not (TypeKind.Pointer or TypeKind.ByReference) })
                {
                    AstNode castAnchor = cast;
                    while (castAnchor.Parent is ParenthesizedExpression) castAnchor = castAnchor.Parent;
                    if (castAnchor.Parent is PointerReferenceExpression pre && pre.Target == castAnchor)
                    {
                        var asRef = NativeIntrinsicsAst.AsRef(pointer.BaseType.Clone(), operand.Detach());
                        pre.ReplaceWith(new MemberReferenceExpression(asRef, pre.MemberName, pre.TypeArguments.Select(t => (AstType)t.Clone()).ToArray()));
                    }
                    else if (castAnchor.Parent is UnaryOperatorExpression { Operator: UnaryOperatorType.Dereference } deref)
                    {
                        var isLValue = deref.Parent is DirectionExpression
                            || (deref.Parent is AssignmentExpression ae && ae.Left == deref);
                        deref.ReplaceWith(isLValue
                            ? NativeIntrinsicsAst.AsRef(pointer.BaseType.Clone(), operand.Detach())
                            : NativeIntrinsicsAst.Reinterpret(pointer.BaseType.Clone(), operand.Detach()));
                    }
                    else
                    {
                        cast.ReplaceWith(NativeIntrinsicsAst.AsPointer(pointer.BaseType.Clone(), operand.Detach()));
                    }
                }
                continue;
            }
            if (inv.Target is not MemberReferenceExpression { MemberName: "Reinterpret" } mr) continue;
            // (T*)Reinterpret<U>(x): the address of the reinterpreted value, not a cast of it. The pointer form keeps the
            // dereference that follows valid, including when the result is handed back by reference.
            var repl = new InvocationExpression(
                NativeIntrinsicsAst.AsPointerReference(pointer.BaseType.Clone()),
                inv.Arguments.Select(a => a.Detach()));
            if (inv.Annotation<ResolveResult>() is { } rr) repl.AddAnnotation(rr);
            cast.ReplaceWith(repl);
        }

        // The same folded call, printed as a plain member reference on a stale register's variable
        // instead of through a pointer cast: `(list).Dispose();`. Empty method bodies fold to one
        // address in native code, so the lifter resolves such a call to whichever empty spec shares
        // the address; the receiver variable is typed as the collection, which has no Dispose member,
        // so the printed call cannot bind (CS1061). Drop it only in that guaranteed-unbindable shape:
        // a zero-argument Dispose invocation whose receiver's resolved type declares no Dispose.
        foreach (var stmt in AstWalk.Collect<ExpressionStatement>(tree))
        {
            if (stmt.Expression is not InvocationExpression { Arguments.Count: 0 } dispose) continue;
            if (dispose.Target is not MemberReferenceExpression { MemberName: "Dispose", TypeArguments.Count: 0 } memberRef) continue;
            var receiver = UnwrapParens(memberRef.Target);
            var receiverType = receiver.Annotation<ResolveResult>()?.Type;
            if (receiverType is null || receiverType.Kind is TypeKind.TypeParameter or TypeKind.Pointer or TypeKind.ByReference) continue;
            if (receiverType.GetMembers().Any(m => m.Name == "Dispose" && !m.IsStatic)) continue;
            stmt.Remove();
        }

        // NativeIntrinsics.Reinterpret<T>(x).field = v: the store was made into the reinterpreted object, so the same
        // reference form is what carries it.
        foreach (var assign in AstWalk.Collect<AssignmentExpression>(tree))
        {
            if (assign.Parent is null) continue;
            var root = assign.Left;
            while (root is MemberReferenceExpression mr) root = mr.Target;
            if (root is not InvocationExpression inv) continue;
            if (inv.Target is not MemberReferenceExpression { MemberName: "Reinterpret", TypeArguments.Count: 1 } m) continue;
            if (ReferenceEquals(assign.Left, inv)) continue;
            if (m.Clone() is not MemberReferenceExpression target) continue;
            target.MemberName = "AsRef";
            inv.ReplaceWith(new InvocationExpression(target, inv.Arguments.Select(a => a.Detach())));
        }
    }

    /// <summary>
    /// A <c>ref</c>/<c>in</c> argument whose resolved overload takes the parameter by value (CS1615): the
    /// lifter resolved the call to a by-ref instantiation variant of shared generic code, but the printed
    /// source binds the by-value overload. Passing the variable by value is the source the native code was
    /// compiled from, so the direction wrapper is dropped.
    /// </summary>
    internal static void UnwrapRefArgumentsToValueParameters(SyntaxTree tree, ICompilation? compilation = null)
    {
        var enclosingNs = "";
        var nsSeen = false;
        var usings = new List<UsingDeclaration>();
        var invocations = new List<InvocationExpression>();
        AstWalk.ForEachNode(tree, n =>
        {
            if (!nsSeen && n is NamespaceDeclaration ns)
            {
                nsSeen = true;
                enclosingNs = ns.Name ?? "";
            }
            else if (compilation is not null && n is UsingDeclaration u) usings.Add(u);
            else if (n is InvocationExpression inv) invocations.Add(inv);
        });
        foreach (var inv in invocations)
        {
            if (!inv.Arguments.Any(arg => arg is DirectionExpression { FieldDirection: FieldDirection.Ref or FieldDirection.In }))
                continue;
            var method = (inv.Target.Annotation<MemberResolveResult>()?.Member ?? inv.Target.GetSymbol()) as IMethod
                ?? ResolveMethodFallback(inv, compilation, enclosingNs, usings);
            if (method is null) continue;
            if (method.Parameters.Count != inv.Arguments.Count) continue;
            for (var i = 0; i < inv.Arguments.Count; i++)
            {
                if (inv.Arguments.ElementAt(i) is not DirectionExpression dir) continue;
                if (dir.FieldDirection is not (FieldDirection.Ref or FieldDirection.In)) continue;
                if (method.Parameters[i].Type.Kind != TypeKind.ByReference)
                {
                    dir.ReplaceWith(dir.Expression.Detach());
                    continue;
                }
                // The IL operand resolved to a by-ref instantiation variant of shared generic code whose
                // constraints the actual type arguments violate (e.g. Value: struct instantiated with a
                // class), while a by-value overload of the same shape exists: source-level overload
                // resolution at the printed call binds the by-value overload, so the ref wrapper is
                // CS1615 there. Unwrap only when the resolved variant's own constraints are violated.
                if (!ConstraintsViolated(method, inv)) continue;
                var byValueSibling = method.DeclaringTypeDefinition?.Methods.Any(other =>
                    !ReferenceEquals(other, method) && other.Name == method.Name
                    && other.Parameters.Count == method.Parameters.Count
                    && other.Parameters[i].Type.Kind != TypeKind.ByReference) == true;
                if (!byValueSibling) continue;
                dir.ReplaceWith(dir.Expression.Detach());
            }
        }
    }

    /// <summary>
    /// An argument whose static type the erased shared generic code left as <c>object</c> (or an integral type
    /// the source spelled differently) bound to a typed parameter does not convert (CS1503). The native move
    /// carried the same bits, so cast to the parameter's element type; a <c>default(object)</c> becomes that
    /// type's default. Only the erased-object and integral-to-integral shapes are repaired.
    /// </summary>
    private static List<string> LeafTypes(ITypeDefinition def)
    {
        var leaves = new List<string>();
        void Expand(IType t, HashSet<string> seen)
        {
            var d = t.GetDefinition();
            if (d is null || !seen.Add(d.FullName)) { leaves.Add(t.FullName); return; }
            var fields = d.Fields.Where(f => !f.IsStatic).ToList();
            if (fields.Count == 0) leaves.Add(t.FullName);
            foreach (var f in fields) Expand(f.ReturnType, seen);
            seen.Remove(d.FullName);
        }
        Expand(def, new HashSet<string>(StringComparer.Ordinal));
        return leaves;
    }

}
