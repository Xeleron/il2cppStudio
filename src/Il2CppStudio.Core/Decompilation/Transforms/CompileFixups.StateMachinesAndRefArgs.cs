using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.CSharp.Syntax.PatternMatching;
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
    /// A constructor residue between an allocation and its field stores prevents
    /// folding the sequence into a factory call. If reconstruction removed the
    /// machine, preserve the residue and show each store at its original site.
    /// </summary>
    private static void DeclineHiddenIteratorAllocations(List<VariableDeclarationStatement> candidates,
        Func<ITypeDefinition, bool>? isHiddenIterator)
    {
        foreach (var decl in candidates)
        {
            if (decl.Parent is not BlockStatement block) continue;
            var local = decl.Variables.Single();
            var allocation = local.Initializer;
            if (allocation is CastExpression cast) allocation = cast.Expression;
            if (allocation is not InvocationExpression
                {
                    Target: MemberReferenceExpression { MemberName: "GetUninitializedObject" },
                    Arguments.Count: 1,
                } call
                || call.Arguments.Single() is not TypeOfExpression { Type: MemberType machine }
                || !machine.MemberName.StartsWith('_') || !IsStateMachineTypeName(machine.MemberName)
                || local.Initializer is CastExpression c && !c.Type.IsMatch(machine)
                || !decl.Type.IsMatch(machine) && decl.Type is not (SimpleType { Identifier: "var" } or PrimitiveType { Keyword: "object" }))
                continue;

            // Absence from a caller's tree says nothing about a sibling file.
            var definition = machine.Annotation<TypeResolveResult>()?.Type.GetDefinition()
                ?? decl.Type.Annotation<TypeResolveResult>()?.Type.GetDefinition();
            if (definition is null || isHiddenIterator?.Invoke(definition) != true) continue;

            var uses = AstWalk.Collect<IdentifierExpression>(block, id => id.Identifier == local.Name);
            var stores = new List<AssignmentExpression>();
            var arguments = new List<(IdentifierExpression Use, AstType Type)>();
            foreach (var use in uses)
            {
                if (use.Parent is MemberReferenceExpression member && member.Target == use
                    && member.Parent is AssignmentExpression { Parent: ExpressionStatement } store && store.Left == member)
                    stores.Add(store);
                else if (use.Parent is InvocationExpression consumer
                    && consumer.Arguments.IndexOf(use) is >= 0 and var index
                    && (consumer.Annotation<InvocationResolveResult>()?.Member ?? consumer.Target.GetSymbol()) is IMethod method
                    && index < method.Parameters.Count
                    && method.Parameters[index].Type is { Name: "IEnumerator" or "IEnumerable" } parameter
                    && !HasForeignTypeParameter(parameter, consumer))
                    arguments.Add((use, new TypeSystemAstBuilder { AlwaysUseGlobal = true }.ConvertType(parameter)));
            }
            // Avoid a partial rewrite that strands other typed uses on object.
            if (uses.Count != stores.Count + arguments.Count) continue;

            decl.Type = new PrimitiveType("object");
            local.Initializer = new ObjectCreateExpression(new PrimitiveType("object"));
            block.Statements.InsertAfter(decl, new ExpressionStatement(new InvocationExpression(
                NativeIntrinsicsAst.Member("Stmt"), new PrimitiveExpression($"unresolved allocation of {definition.FullName} as {local.Name}"))));
            Diagnostics.ShapeCounters.Hit("silent:hidden-allocation:allocation");
            foreach (var store in stores)
            {
                var residue = new StatementResidue((ExpressionStatement)store.Parent!);
                var target = store.Left.ToString();
                var op = store.Operator == AssignmentOperatorType.Assign ? "=" : store.Operator.ToString();
                residue.Emit($"{target} {op} {residue.Operand(store.Right)}", "silent:hidden-allocation:store");
            }
            foreach (var (use, type) in arguments)
                use.ReplaceWith(NativeIntrinsicsAst.Reinterpret(type, use.Clone()));
        }
    }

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
                var isNonPointerMember = addrInner is MemberReferenceExpression or IndexerExpression
                    && (addrInner is MemberReferenceExpression mrAddr ? mrAddr.Target : ((IndexerExpression)addrInner).Target)
                        ?.Annotation<ResolveResult>()?.Type is not PointerType;
                var isNonAddressable = addrInner is CastExpression or PrimitiveExpression or InvocationExpression
                    or BinaryOperatorExpression or ObjectCreateExpression or DefaultValueExpression
                    or NullReferenceExpression or ConditionalExpression or ThisReferenceExpression;
                if (isNonPointerMember || isNonAddressable)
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
                // A by-ref argument whose storage type derives from the parameter's
                // element type does not bind (CS1503): ref identity is exact in C#,
                // even though the IL local was declared with the base type and the
                // native address is the same slot. Unsafe.As<Derived, Base>(ref slot)
                // spells that same managed reference with the parameter's type;
                // writes through it still land in the original storage.
                if (dir.FieldDirection is FieldDirection.Ref or FieldDirection.In
                    && method.Parameters[i].Type is ByReferenceType paramByRef
                    && paramByRef.ElementType is { IsReferenceType: true } paramElement
                    && paramElement.Kind is not (TypeKind.Unknown or TypeKind.TypeParameter)
                    && RefArgumentSourceType(dir.Expression, compilation, enclosingNs, usings) is { IsReferenceType: true } sourceType
                    && sourceType.FullName != paramElement.FullName
                    && sourceType.GetAllBaseTypes().Any(b => b.Equals(paramElement) || b.FullName == paramElement.FullName)
                    && (compilation is null || CanCallRuntimeUnsafeAs(compilation)))
                {
                    var unsafeType = new MemberType(
                        new MemberType(
                            new MemberType(
                                new MemberType(new SimpleType("global"), "System") { IsDoubleColon = true },
                                "Runtime"),
                            "CompilerServices"),
                        "Unsafe");
                    var asTarget = new MemberReferenceExpression(
                        new TypeReferenceExpression(unsafeType), "As");
                    asTarget.TypeArguments.Add(new TypeSystemAstBuilder { AlwaysUseGlobal = true }.ConvertType(sourceType));
                    asTarget.TypeArguments.Add(new TypeSystemAstBuilder { AlwaysUseGlobal = true }.ConvertType(paramElement));
                    var asCall = new InvocationExpression(asTarget,
                        new DirectionExpression(FieldDirection.Ref, dir.Expression.Detach()));
                    dir.Expression = asCall;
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

    private static IType? RefArgumentSourceType(Expression expression, ICompilation? compilation, string enclosingNs, IReadOnlyList<UsingDeclaration> usings)
    {
        expression = UnwrapParens(expression);
        var type = expression.Annotation<ResolveResult>()?.Type
            ?? expression.Annotation<LocalResolveResult>()?.Type;
        if (type is ByReferenceType byRef) type = byRef.ElementType;
        if (type is { Kind: not (TypeKind.Unknown or TypeKind.TypeParameter) }) return type;
        var memberType = expression switch
        {
            InvocationExpression inv => (inv.Annotation<InvocationResolveResult>()?.Member as IMethod)?.ReturnType
                ?? (inv.Target.Annotation<MemberResolveResult>()?.Member as IMethod)?.ReturnType
                ?? (inv.Target.GetSymbol() as IMethod)?.ReturnType
                ?? InstanceMethodReturnType(inv, compilation, enclosingNs, usings),
            MemberReferenceExpression mr => (mr.Annotation<MemberResolveResult>()?.Member as IField)?.ReturnType
                ?? (mr.Annotation<MemberResolveResult>()?.Member as IProperty)?.ReturnType,
            _ => null,
        };
        return memberType is ByReferenceType memberByRef ? memberByRef.ElementType : memberType;
    }

    /// <summary>
    /// The return type of an instance call whose annotations were stripped,
    /// resolved from the receiver's declared type when exactly one overload
    /// of that name and arity exists on it. Anything ambiguous declines.
    /// </summary>
    private static IType? InstanceMethodReturnType(InvocationExpression inv, ICompilation? compilation, string enclosingNs, IReadOnlyList<UsingDeclaration> usings)
    {
        if (compilation is null
            || inv.Target is not MemberReferenceExpression member
            || UnwrapParens(member.Target) is not IdentifierExpression receiver)
            return null;
        var declared = DeclaredTypeTextFor(inv, receiver.Identifier);
        if (declared is null) return null;
        var receiverType = TypeFromPrintedText(declared, compilation, enclosingNs);
        if (receiverType is null || receiverType.Kind == TypeKind.Unknown)
        {
            foreach (var usingDecl in usings)
            {
                if (usingDecl.Namespace is null) continue;
                receiverType = TypeFromPrintedText(declared, compilation, usingDecl.Namespace);
                if (receiverType is not null && receiverType.Kind != TypeKind.Unknown) break;
            }
        }
        if (receiverType is null || receiverType.Kind == TypeKind.Unknown) return null;
        var returns = receiverType.GetMethods(m => m.Name == member.MemberName
                && m.Parameters.Count == inv.Arguments.Count)
            .Select(m => m.ReturnType)
            .GroupBy(t => t.FullName)
            .ToList();
        return returns.Count == 1 ? returns[0].First() : null;
    }

    private static bool CanCallRuntimeUnsafeAs(ICompilation compilation) =>
        compilation.FindType(new FullTypeName("System.Runtime.CompilerServices.Unsafe"))
            .GetMethods(m => m is { Name: "As", IsStatic: true, TypeParameters.Count: 2, Parameters.Count: 1 }
                && m.Parameters[0].ReferenceKind is ReferenceKind.Ref or ReferenceKind.RefReadOnly
                && m.ReturnType.Kind == TypeKind.ByReference)
            .Any();

    /// <summary>
    /// A <c>null</c> argument whose resolved overload has a sibling overload that
    /// <c>null</c> also converts to, with neither parameter type converting to the
    /// other, is ambiguous at source level (CS0121) even though the IL call target
    /// is exact. This happens when an internal sibling (for example a task-builder
    /// <c>SetResult(Task&lt;T&gt;)</c> beside <c>SetResult(T)</c>) is publicized in the
    /// exported reference set. Casting the <c>null</c> to the resolved parameter
    /// type spells the exact target the native code called; no semantics change.
    /// Only the shape where every other parameter is identical between the two
    /// overloads is repaired, so no other argument could already disambiguate.
    /// </summary>
    internal static void CastAmbiguousNullArguments(SyntaxTree tree)
    {
        var hosts = new List<(AstNodeCollection<Expression> Arguments, IMethod? Method)>();
        foreach (var inv in AstWalk.Collect<InvocationExpression>(tree))
        {
            if (!inv.Arguments.Any(a => (a as NamedArgumentExpression)?.Expression is NullReferenceExpression
                    || a is NullReferenceExpression))
                continue;
            var method = (inv.Annotation<InvocationResolveResult>()?.Member
                ?? inv.Target.Annotation<MemberResolveResult>()?.Member
                ?? inv.Target.GetSymbol()) as IMethod;
            hosts.Add((inv.Arguments, method));
        }
        foreach (var oce in AstWalk.Collect<ObjectCreateExpression>(tree))
        {
            if (!oce.Arguments.Any(a => (a as NamedArgumentExpression)?.Expression is NullReferenceExpression
                    || a is NullReferenceExpression))
                continue;
            var method = (oce.Annotation<InvocationResolveResult>()?.Member
                ?? oce.GetSymbol()) as IMethod;
            hosts.Add((oce.Arguments, method));
        }
        foreach (var (arguments, method) in hosts)
        {
            if (method is null || method.Parameters.Count != arguments.Count) continue;
            var definition = method.MemberDefinition as IMethod ?? method;
            var declaring = definition.DeclaringTypeDefinition;
            if (declaring is null) continue;
            for (var i = 0; i < arguments.Count; i++)
            {
                var arg = arguments.ElementAt(i);
                var named = arg as NamedArgumentExpression;
                if ((named?.Expression ?? arg) is not NullReferenceExpression) continue;
                // Named arguments may be reordered against the parameter
                // list; resolve the parameter by its label, not position.
                var parameterIndex = named is not null
                    ? method.Parameters.ToList().FindIndex(p => p.Name == named.Name)
                    : i;
                if (parameterIndex < 0) continue;
                var paramType = method.Parameters[parameterIndex].Type;
                if (paramType.Kind is TypeKind.Unknown or TypeKind.TypeParameter
                    or TypeKind.Pointer or TypeKind.ByReference
                    || paramType.IsReferenceType != true && !NullableType.IsNullable(paramType))
                    continue;
                bool IsAmbiguousSibling(IMethod other)
                {
                    if (other.Equals(definition) || other.Name != definition.Name
                        || other.IsStatic != definition.IsStatic
                        || other.Parameters.Count != definition.Parameters.Count)
                        return false;
                    var siblingType = other.Parameters[parameterIndex].Type;
                    return siblingType.Kind is not (TypeKind.Unknown or TypeKind.TypeParameter
                            or TypeKind.Pointer or TypeKind.ByReference)
                        && (siblingType.IsReferenceType == true || NullableType.IsNullable(siblingType))
                        && !siblingType.Equals(paramType)
                        && !ConvertsTo(paramType, siblingType)
                        && !ConvertsTo(siblingType, paramType)
                        && other.Parameters.Where((_, j) => j != parameterIndex)
                            .Select(p => p.Type)
                            .SequenceEqual(definition.Parameters.Where((_, j) => j != parameterIndex).Select(p => p.Type));
                }
                var ambiguous = declaring.Methods.Any(IsAmbiguousSibling);
                if (!ambiguous) continue;
                var cast = new CastExpression(
                    new TypeSystemAstBuilder().ConvertType(paramType),
                    new NullReferenceExpression());
                if (named is not null) named.Expression = cast;
                else arg.ReplaceWith(cast);
            }
        }

        static bool ConvertsTo(IType from, IType to) =>
            from.Equals(to)
            || from.GetAllBaseTypes().Any(b => b.Equals(to))
            || to.IsKnownType(KnownTypeCode.Object);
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
