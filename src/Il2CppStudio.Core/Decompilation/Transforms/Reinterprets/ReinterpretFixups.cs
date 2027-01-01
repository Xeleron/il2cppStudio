using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;

using Il2CppStudio.Core.Decompilation.Transforms;
namespace Il2CppStudio.Core.Decompilation.Transforms.Reinterprets;

/// <summary>
/// Restores the value operations that the Reinterpret placeholder stands in for: an address taken only to reach its
/// object parameter, a by-ref-like argument that cannot be a type argument, and an enum converted to its backing
/// integral type.
/// </summary>
internal static class ReinterpretFixups
{
    private const string RuntimeUnsafeType = "System.Runtime.CompilerServices.Unsafe";

    private static bool IsReinterpretCall(Expression e) =>
        e is InvocationExpression { Target: MemberReferenceExpression { MemberName: "Reinterpret" } };

    private static Expression UnwrapParens(Expression e) =>
        e is ParenthesizedExpression p ? UnwrapParens(p.Expression) : e;

    /// <summary>The passes that must run together, in this order, when declarations are still being fixed up.</summary>
    public static void Apply(SyntaxTree tree, bool is64Bit = true)
    {
        if (is64Bit)
        {
            FoldArrayReadCursors(tree);
            FoldArrayDataReinterprets(tree);
        }
        FoldConvertibleDispatch(tree);
        UnaddressReinterpretArguments(tree);
        FixRefLikeReinterprets(tree);
        RebindChunkReinterprets(tree);
        RewriteByRefReinterprets(tree);
    }

    /// <summary>Runs only the by-ref-like type-argument repair after pointer receiver lowering has minted new reinterpret calls.</summary>
    public static void FixByRefLikeTypeArguments(SyntaxTree tree) => FixRefLikeReinterprets(tree);

    public static void FoldEnums(SyntaxTree tree) => FoldReinterpretEnums(tree);

    public static void FoldZeroes(SyntaxTree tree) => FoldZeroReinterpretArguments(tree);

    internal static void RewriteUnsafePointerCall(InvocationExpression call, Expression target, Expression argument,
        ICompilation? compilation, Func<IMember, bool>? visibleInReference)
    {
        Expression anchor = call;
        while (anchor.Parent is ParenthesizedExpression parens) anchor = parens;
        if (argument is DirectionExpression { FieldDirection: FieldDirection.Ref }
            && IsVoidPointerArgument(anchor) && IsRuntimeUnsafe(target)
            && compilation is not null && CanCallRuntimeAsPointer(compilation, visibleInReference))
            return;

        while (anchor.Parent is CastExpression midCast && CompileFixups.IsNintAstType(midCast.Type))
        {
            Expression next = midCast;
            while (next.Parent is ParenthesizedExpression parens) next = parens;
            if (next.Parent is CastExpression outer && outer.Type is not ComposedType { PointerRank: > 0 })
                anchor = next;
            else
                break;
        }
        var raw = argument is DirectionExpression direction ? direction.Expression.Detach() : argument.Detach();
        if (anchor.Parent is CastExpression outerCast && outerCast.Type is not ComposedType { PointerRank: > 0 })
            outerCast.ReplaceWith(NativeIntrinsicsAst.Reinterpret(outerCast.Type.Clone(), raw));
        else
            call.ReplaceWith(NativeIntrinsicsAst.Reinterpret(new SimpleType("nint"), raw));
    }

    private static bool IsVoidPointerArgument(Expression argument)
    {
        if (argument.Parent is NamedArgumentExpression named) argument = named;
        if (argument.Parent is not InvocationExpression consumer || consumer.Target == argument
            || consumer.Annotation<InvocationResolveResult>() is not { Member: IMethod method } binding
            || binding is CSharpInvocationResolveResult { IsExtensionMethodInvocation: true }) return false;
        return CompilePatterns.ArgumentParameter(consumer.Arguments, method.Parameters, argument) is
            { ReferenceKind: ReferenceKind.None, Type: var type } && IsVoidPointer(type);
    }

    private static bool IsVoidPointer(IType type) =>
        type is PointerType pointer && pointer.ElementType.IsKnownType(KnownTypeCode.Void);

    private static bool CanCallRuntimeAsPointer(ICompilation compilation, Func<IMember, bool>? visibleInReference) =>
        compilation.FindType(new FullTypeName(RuntimeUnsafeType))
            .GetMethods(method => method is { Name: "AsPointer", IsStatic: true, TypeParameters.Count: 1, Parameters.Count: 1 }
                && method.Parameters[0].ReferenceKind is ReferenceKind.Ref or ReferenceKind.RefReadOnly
                && IsVoidPointer(method.ReturnType))
            .Any(method => visibleInReference?.Invoke(method) != false);

    private static bool IsRuntimeUnsafe(Expression target) =>
        target.Annotation<TypeResolveResult>() is { } resolved
            ? resolved.Type.FullName == RuntimeUnsafeType
            : target is TypeReferenceExpression { Type: MemberType
                { MemberName: "Unsafe", Target: MemberType
                    { MemberName: "CompilerServices", Target: MemberType
                        { MemberName: "Runtime", Target: SimpleType { Identifier: "System" }
                            or MemberType { MemberName: "System", IsDoubleColon: true, Target: SimpleType { Identifier: "global" } } } } } };

    /// <summary>
    /// <c>NativeIntrinsics.Reinterpret&lt;T&gt;(object)</c> takes the value itself, so an address taken only to satisfy that
    /// parameter — <c>(nint)(&amp;local)</c> — is pure pointer syntax: it forces <c>unsafe</c> and is illegal outright in an
    /// iterator method. Pass the value instead.
    /// </summary>
    /// <summary>
    /// <c>Reinterpret&lt;T[]&gt;(Reinterpret&lt;long&gt;(array) + 32)</c> is the
    /// array-data pointer marshalling supplies for an array parameter; the
    /// managed argument is the array itself. Only the exact 64-bit data
    /// offset folds, and only when the base expression's resolved type is
    /// the reinterpreted array type. A subarray offset or a differently
    /// typed base stays visible residue.
    /// </summary>
    private static void FoldArrayDataReinterprets(SyntaxTree tree)
    {
        foreach (var inv in AstWalk.Collect<InvocationExpression>(tree))
        {
            if (inv.Parent is null || inv.Arguments.Count != 1
                || inv.Target is not MemberReferenceExpression { MemberName: "Reinterpret", TypeArguments.Count: 1 } member
                || !NativeIntrinsicsAst.IsTarget(member.Target))
                continue;
            var targetType = member.TypeArguments.Single();
            if (targetType is not ComposedType { ArraySpecifiers.Count: 1 } composed
                || composed.ArraySpecifiers.Single().Dimensions != 1)
                continue;
            if (UnwrapParens(inv.Arguments.Single()) is not BinaryOperatorExpression
                { Operator: BinaryOperatorType.Add } add)
                continue;
            var (pointerSide, offsetSide) = UnwrapParens(add.Right!) is PrimitiveExpression
                ? (add.Left!, add.Right!)
                : (add.Right!, add.Left!);
            if (UnwrapParens(offsetSide) is not PrimitiveExpression { Value: 32 or 32L })
                continue;
            if (UnwrapParens(pointerSide) is not InvocationExpression inner
                || inner.Arguments.Count != 1
                || inner.Target is not MemberReferenceExpression { MemberName: "Reinterpret", TypeArguments.Count: 1 } innerMember
                || !NativeIntrinsicsAst.IsTarget(innerMember.Target)
                || innerMember.TypeArguments.Single() is not PrimitiveType { Keyword: "long" or "nint" })
                continue;
            var arrayExpr = UnwrapParens(inner.Arguments.Single());
            var arrayType = arrayExpr.Annotation<ResolveResult>()?.Type;
            var wantedType = targetType.Annotation<TypeResolveResult>()?.Type;
            if (arrayType is null || wantedType is null || !arrayType.Equals(wantedType))
                continue;
            inv.ReplaceWith(arrayExpr.Detach());
        }
    }

    /// <summary>
    /// x64 read cursor over array or string data:
    /// <c>long cur = Reinterpret&lt;long&gt;(array) + 32; … *(ushort*)cur … cur += 2; i++</c>
    /// is <c>array[i]</c>, and the same walk seeded at a string's character
    /// data (+20, two-byte stride, unsigned/char dereference) is
    /// <c>text[i]</c> — indexed access also restores the element
    /// signedness the pointer cast may have lost. Folds only with exactly
    /// one dereference, one cursor stride equal to the element size, and
    /// one unit index increment in the method; anything else declines.
    /// </summary>
    private static void FoldArrayReadCursors(SyntaxTree tree)
    {
        foreach (var method in AstWalk.Collect<MethodDeclaration>(tree))
        {
            if (method.Body is null) continue;
            foreach (var decl in AstWalk.Collect<VariableDeclarationStatement>(method.Body))
            {
                if (decl.Variables.Count != 1) continue;
                var variable = decl.Variables.Single();
                if (variable.Initializer is null
                    || UnwrapParens(variable.Initializer) is not BinaryOperatorExpression
                        { Operator: BinaryOperatorType.Add } add)
                    continue;
                var (pointerSide, offsetSide) = UnwrapParens(add.Right!) is PrimitiveExpression
                    ? (add.Left!, add.Right!) : (add.Right!, add.Left!);
                if (UnwrapParens(offsetSide) is not PrimitiveExpression { Value: 32 or 32L or 20 or 20L } offset
                    || UnwrapParens(pointerSide) is not InvocationExpression inner
                    || inner.Arguments.Count != 1
                    || inner.Target is not MemberReferenceExpression { MemberName: "Reinterpret", TypeArguments.Count: 1 } innerMember
                    || !NativeIntrinsicsAst.IsTarget(innerMember.Target)
                    || innerMember.TypeArguments.Single() is not PrimitiveType { Keyword: "long" or "nint" })
                    continue;
                var arrayExpr = UnwrapParens(inner.Arguments.Single());
                if (arrayExpr is not IdentifierExpression arrayId
                    || arrayId.Annotation<ResolveResult>()?.Type is not { } baseType)
                    continue;
                // +32 seeds an array-data walk; +20 seeds a string character
                // walk (header + length). The offset must match the base
                // type exactly — a +20 array walk or +32 string walk is a
                // different place and declines.
                var dataOffset = Convert.ToInt64(offset.Value);
                int elemSize;
                if (baseType is ArrayType { Dimensions: 1 } arrayType && dataOffset == 32)
                    elemSize = ElementSize(arrayType.ElementType);
                else if (baseType.FullName == "System.String" && dataOffset == 20)
                    elemSize = 2;
                else
                    continue;
                if (elemSize <= 0) continue;
                var cursor = variable.Name;
                var derefs = AstWalk.Collect<UnaryOperatorExpression>(method.Body)
                    .Where(u => u.Operator == UnaryOperatorType.Dereference
                        && UnwrapParens(u.Expression) is CastExpression cast
                        && cast.Type is ComposedType { PointerRank: > 0 } pointer
                        // A string walk reads unsigned characters: a signed
                        // 16-bit dereference sign-extends where text[i]
                        // zero-extends, so only char/ushort casts fold.
                        && (dataOffset != 20 || pointer.BaseType is PrimitiveType { Keyword: "char" or "ushort" })
                        && UnwrapParens(cast.Expression) is IdentifierExpression id && id.Identifier == cursor)
                    .ToList();
                var strides = AstWalk.Collect<AssignmentExpression>(method.Body)
                    .Where(a => a.Operator == AssignmentOperatorType.Add
                        && UnwrapParens(a.Left!) is IdentifierExpression id && id.Identifier == cursor
                        && UnwrapParens(a.Right!) is PrimitiveExpression p
                        && Convert.ToInt64(p.Value) == elemSize)
                    .ToList();
                var indexIncrements = AstWalk.Collect<UnaryOperatorExpression>(method.Body)
                    .Where(u => u.Operator is UnaryOperatorType.PostIncrement or UnaryOperatorType.Increment
                        && UnwrapParens(u.Expression) is IdentifierExpression)
                    .Select(u => ((IdentifierExpression)UnwrapParens(u.Expression)).Identifier)
                    .Distinct().ToList();
                var cursorUses = AstWalk.Collect<IdentifierExpression>(method.Body)
                    .Count(id => id.Identifier == cursor);
                if (derefs.Count != 1 || strides.Count != 1 || indexIncrements.Count != 1
                    || cursorUses != 2)
                    continue;
                var indexer = new IndexerExpression
                {
                    Target = new IdentifierExpression(arrayId.Identifier),
                };
                indexer.Arguments.Add(new IdentifierExpression(indexIncrements[0]));
                derefs[0].ReplaceWith(indexer);
            }
        }
    }

    private static int ElementSize(IType type) => type.FullName switch
    {
        "System.SByte" or "System.Byte" or "System.Boolean" => 1,
        "System.Int16" or "System.UInt16" or "System.Char" => 2,
        "System.Int32" or "System.UInt32" or "System.Single" => 4,
        "System.Int64" or "System.UInt64" or "System.Double"
            or "System.IntPtr" or "System.UIntPtr" => 8,
        _ => 0,
    };

    private static readonly HashSet<string> ConvertibleMethods =
    [
        "ToBoolean", "ToChar", "ToSByte", "ToByte", "ToInt16", "ToUInt16",
        "ToInt32", "ToUInt32", "ToInt64", "ToUInt64", "ToSingle", "ToDouble",
        "ToDecimal", "ToDateTime", "ToString",
    ];

    /// <summary>
    /// <c>((IConvertible)value).ToInt32(provider)</c> preceded by the
    /// inlined conversion type-check residue is the source
    /// <c>Convert.ToInt32(value, provider)</c>: the static helper performs
    /// exactly that check and dispatch, including null handling at its
    /// call sites. Only a cast receiver typed as the interface, a known
    /// conversion method, and a single provider argument fold; the
    /// preceding type-check placeholder statements in the same block are
    /// the check the helper now performs, so they go with it.
    /// </summary>
    private static void FoldConvertibleDispatch(SyntaxTree tree)
    {
        foreach (var inv in AstWalk.Collect<InvocationExpression>(tree))
        {
            if (inv.Parent is null || inv.Arguments.Count != 1
                || inv.Target is not MemberReferenceExpression { MemberName: var name } member
                || !ConvertibleMethods.Contains(name)
                || UnwrapParens(member.Target) is not CastExpression cast
                || cast.Type.Annotation<TypeResolveResult>()?.Type.FullName != "System.IConvertible")
                continue;
            var receiver = UnwrapParens(cast.Expression);
            if (receiver.Annotation<ResolveResult>()?.Type is not { } receiverType
                || receiverType.FullName != "System.Object")
                continue;
            var convert = new InvocationExpression(
                new MemberReferenceExpression(
                    new TypeReferenceExpression(
                        new MemberType(new SimpleType("System"), "Convert")), name),
                receiver.Detach(), inv.Arguments.Single().Detach());
            // Drop the inlined type-check residue immediately before the
            // enclosing statement: an Asm placeholder naming the interface
            // type info and an empty if comparing it.
            Statement? statement = inv.Ancestors.OfType<Statement>().FirstOrDefault();
            if (statement?.Parent is BlockStatement block)
            {
                var index = block.Statements.IndexOf(statement);
                for (var i = index - 1; i >= 0 && i >= index - 2; i--)
                {
                    var sibling = block.Statements[i];
                    var isTypeCheckResidue = sibling.Descendants
                        .OfType<PrimitiveExpression>()
                        .Any(p => p.Value is string s
                            && s.Contains("IConvertible_TypeInfo", StringComparison.Ordinal));
                    if (isTypeCheckResidue
                        && (sibling is ExpressionStatement or IfElseStatement))
                        sibling.Remove();
                    else
                        break;
                }
            }
            inv.ReplaceWith(convert);
        }
    }

    private static void UnaddressReinterpretArguments(SyntaxTree tree)
    {
        var addrs = new List<UnaryOperatorExpression>();
        AstWalk.Collect(tree, static (UnaryOperatorExpression u) => u.Operator == UnaryOperatorType.AddressOf, addrs);
        foreach (var addr in addrs)
        {
            if (addr.Parent is null) continue;
            Expression operand = addr;
            for (var p = addr.Parent; p is ParenthesizedExpression or CastExpression; p = p.Parent) operand = (Expression)p;
            if (operand.Parent is not InvocationExpression { Target: MemberReferenceExpression { MemberName: "Reinterpret" } })
                continue;
            operand.ReplaceWith(addr.Expression.Detach());
        }
    }

    private static void FixRefLikeReinterprets(SyntaxTree tree)
    {
        foreach (var inv in AstWalk.Collect<InvocationExpression>(tree))
        {
            if (inv.Parent is null) continue;
            // An ldtoken field renders as the pseudo-call __ldtoken(member), which has
            // no C# spelling outside the reflection calls the decompiler folds.
            // Spell the field handle as the same opaque placeholder the unsupported
            // cast form produces, naming the member, so any surrounding context
            // (reflection call, handle local assignment, phi join) still binds.
            if (inv.Target is IdentifierExpression { Identifier: "__ldtoken" }
                && inv.Arguments.Count == 1)
            {
                inv.ReplaceWith(NativeIntrinsicsAst.Reinterpret(new SimpleType("RuntimeFieldHandle"),
                    new PrimitiveExpression("ldtoken " + inv.Arguments.Single())));
                continue;
            }
            if (inv.Arguments.Count != 1
                || inv.Target is not MemberReferenceExpression { MemberName: "Reinterpret", TypeArguments.Count: 1 } member
                || !NativeIntrinsicsAst.IsTarget(member.Target)) continue;
            // A discarded ref-struct reinterpretation is CS9244 for the type
            // argument alone below C# 13; the value is unused, so spell the
            // same visible intrinsic over the pointer lane instead.
            if (inv.Parent is ExpressionStatement && IsByRefLikeArgument(member.TypeArguments.Single()))
            {
                member.TypeArguments.Single().ReplaceWith(new PrimitiveType("long"));
                continue;
            }
            if (inv.Parent is ExpressionStatement or DirectionExpression) continue;
            var arg = member.TypeArguments.Single();
            var value = UnwrapParens(inv.Arguments.Single());
            if (value is CastExpression { Type: PrimitiveType { Keyword: "object" } } box)
                value = UnwrapParens(box.Expression);
            if (value is not DirectionExpression
                && IsByRefLikeArgument(arg)
                && arg.Annotation<TypeResolveResult>()?.Type is { Kind: TypeKind.Struct } targetType
                && targetType.Equals(value.Annotation<ResolveResult>()?.Type))
            {
                inv.ReplaceWith(value.Detach());
                continue;
            }
            // Initializer-position decomposition: the same carrier construction in a
            // declaration (`ByReference<object> p = Reinterpret<ByReference<object>>(span._pointer._value)`)
            // is CS9244 for the type argument alone. Spell it as a default carrier plus
            // the pointer-lane store, which is exactly the native construction.
            if (IsByRefLikeArgument(arg)
                && inv.Parent is VariableInitializer initializer
                && initializer.Parent is VariableDeclarationStatement { Variables.Count: 1 } declaration
                && declaration.Parent is BlockStatement declarationBlock
                && UnwrapParens(value) is { } initNumeric
                && IsNumericCarrierExpression(initNumeric)
                && CarrierFieldChain(arg, out var initLeafIsIntPtr) is { } initChain)
            {
                Expression initLhs = new IdentifierExpression(initializer.Name);
                foreach (var fieldName in initChain)
                    initLhs = new MemberReferenceExpression(initLhs, fieldName);
                Expression initRhs = initNumeric.Detach();
                if (initLeafIsIntPtr && initRhs is not CastExpression { Type: PrimitiveType { Keyword: "nint" } })
                    initRhs = new CastExpression(new PrimitiveType("nint"), initRhs);
                initializer.Initializer = new DefaultValueExpression(arg.Clone());
                declarationBlock.Statements.InsertAfter(declaration,
                    new ExpressionStatement(new AssignmentExpression(initLhs, initRhs)));
                continue;
            }
            // Assignment-position decomposition: `span = Reinterpret<Span<T>>((nint)span._pointer._value + k)`
            // is not C# (CS9244) and the late cleanup would fabricate `default(Span<T>)`, losing the pointer
            // update. The native code advanced only the pointer lane of the width-16 carrier, so spell the
            // same update as a field store on the live local: `target._pointer._value = <numeric expr>`.
            // (ByReference<T> carriers hold the pointer in the single `_value` field.)
            if (IsByRefLikeArgument(arg)
                && inv.Parent is AssignmentExpression { Operator: AssignmentOperatorType.Assign } assign
                && assign.Right == inv
                && UnwrapParens(value) is { } numeric
                && IsNumericCarrierExpression(numeric)
                && CarrierFieldChain(arg, out var leafIsIntPtr) is { } chain)
            {
                var lhs = assign.Left.Detach();
                foreach (var fieldName in chain)
                    lhs = new MemberReferenceExpression(lhs, fieldName);
                // The leaf pointer field is IntPtr while the lifter's numeric expression is
                // long-typed: without the explicit cast the store is CS0266.
                Expression rhs = numeric.Detach();
                if (leafIsIntPtr && rhs is not CastExpression { Type: PrimitiveType { Keyword: "nint" } })
                    rhs = new CastExpression(new PrimitiveType("nint"), rhs);
                assign.ReplaceWith(new AssignmentExpression(lhs, rhs));
                continue;
            }
            // A byref-like pointer carrier cannot be boxed. A numeric load of a carrier reads its
            // native-pointer leaf through the same field chain the forward decomposition uses
            // (ByReference<T>._value, Span<T>._pointer._value); anything else stays visible.
            if ((arg is PrimitiveType { Keyword: "long" or "ulong" or "nint" or "nuint" }
                    || arg is SimpleType { Identifier: "IntPtr" or "UIntPtr" })
                && IsRefLikeValue(value)
                && value.Annotation<ResolveResult>()?.Type is { } carrierType
                && CarrierFieldChainFromType(carrierType) is { } readChain)
            {
                Expression carrier = value.Detach();
                foreach (var fieldName in readChain)
                    carrier = new MemberReferenceExpression(carrier, fieldName);
                inv.ReplaceWith(new CastExpression(arg.Clone(), carrier));
                continue;
            }
            // A by-ref parameter of a struct already holds the native address (ldarg.1 -> conv.i8
            // in the IL), so its numeric slot is the address itself: spelling it as a reinterpret needs
            // a box of the by-ref value, which C# forbids.
            if ((arg is PrimitiveType { Keyword: "long" or "ulong" or "nint" or "nuint" }
                    || arg is SimpleType { Identifier: "IntPtr" or "UIntPtr" })
                && IsByRefStructValue(value, inv))
            {
                inv.ReplaceWith(new CastExpression(arg.Clone(),
                    new InvocationExpression(NativeIntrinsicsAst.Member("Asm"),
                        new PrimitiveExpression($"&{value.Detach()}"))));
            }
        }
    }

    /// <summary>
    /// The <see cref="CarrierFieldChain"/> logic starting from a resolved value type instead of
    /// a type argument: the inverse (numeric-load) direction of the carrier gate.
    /// </summary>
    private static string[]? CarrierFieldChainFromType(IType carrierType)
    {
        var def = carrierType.GetDefinition();
        if (def is null) return null;
        var fields = def.Fields.Where(f => !f.IsStatic).ToArray();
        // Single native-pointer field (ByReference<T>._value).
        if (fields.Length == 1
            && (fields[0].ReturnType.IsKnownType(KnownTypeCode.IntPtr)
                || fields[0].ReturnType.IsKnownType(KnownTypeCode.UIntPtr)))
            return [fields[0].Name];
        // Struct-typed field whose own single field is the native pointer (Span<T>._pointer._value).
        foreach (var field in fields)
        {
            if (field.ReturnType.Kind != TypeKind.Struct || field.ReturnType.GetDefinition() is not { } innerDef)
                continue;
            var innerFields = innerDef.Fields.Where(f => !f.IsStatic).ToArray();
            if (innerFields.Length == 1
                && (innerFields[0].ReturnType.IsKnownType(KnownTypeCode.IntPtr)
                    || innerFields[0].ReturnType.IsKnownType(KnownTypeCode.UIntPtr)))
                return [field.Name, innerFields[0].Name];
        }
        return null;
    }

    /// <summary>
    /// The field chain from a by-ref-like carrier to its single native-pointer leaf:
    /// <c>Span&lt;T&gt;</c> → <c>_pointer._value</c>, <c>ByReference&lt;T&gt;</c> → <c>_value</c>.
    /// Resolved from the type definition when available so an unfamiliar carrier layout
    /// stays visible instead of being decomposed by guess.
    /// </summary>
    private static string[]? CarrierFieldChain(AstType arg, out bool leafIsIntPtr)
    {
        leafIsIntPtr = false;
        var def = arg.Annotation<TypeResolveResult>()?.Type?.GetDefinition();
        if (def is not null)
        {
            var fields = def.Fields.Where(f => !f.IsStatic).ToArray();
            // Single native-pointer field: the carrier itself holds the pointer (ByReference<T>).
            if (fields.Length == 1
                && (fields[0].ReturnType.IsKnownType(KnownTypeCode.IntPtr) || fields[0].ReturnType.IsKnownType(KnownTypeCode.UIntPtr)))
            {
                leafIsIntPtr = fields[0].ReturnType.IsKnownType(KnownTypeCode.IntPtr);
                return [fields[0].Name];
            }
            // A struct-typed field whose own single field is the native pointer: descend one
            // level. This is Span<T>: fields [_pointer (ByReference<T>), _length (int)] — the
            // pointer lane is the struct field, the length lane is the scalar.
            foreach (var field in fields)
            {
                if (field.ReturnType.Kind != TypeKind.Struct || field.ReturnType.GetDefinition() is not { } innerDef)
                    continue;
                var innerFields = innerDef.Fields.Where(f => !f.IsStatic).ToArray();
                if (innerFields.Length == 1
                    && (innerFields[0].ReturnType.IsKnownType(KnownTypeCode.IntPtr)
                        || innerFields[0].ReturnType.IsKnownType(KnownTypeCode.UIntPtr)))
                {
                    leafIsIntPtr = innerFields[0].ReturnType.IsKnownType(KnownTypeCode.IntPtr);
                    return [field.Name, innerFields[0].Name];
                }
            }
            return null;
        }
        // Unresolved spelling: only the two well-known BCL carrier layouts decompose.
        leafIsIntPtr = true;
        return IsRefLikeType(arg) && arg.ToString().Contains("ByReference", StringComparison.Ordinal)
            ? ["_value"]
            : IsRefLikeType(arg) ? ["_pointer", "_value"] : null;
    }

    /// <summary>
    /// A numeric expression over carrier member accesses — the shape the lifter emits for a
    /// pointer-lane advance (<c>(nint)span._pointer._value + 4L</c>). Anything else (a call, a
    /// fabricated zero, an opaque asm payload) is not decomposed.
    /// </summary>
    private static bool IsNumericCarrierExpression(Expression? e) => e switch
    {
        MemberReferenceExpression or IdentifierExpression or PrimitiveExpression or ThisReferenceExpression => true,
        ParenthesizedExpression p => IsNumericCarrierExpression(p.Expression),
        CastExpression c => IsNumericCarrierExpression(c.Expression),
        UnaryOperatorExpression u => u.Operator is UnaryOperatorType.Minus or UnaryOperatorType.Not
            && IsNumericCarrierExpression(u.Expression),
        BinaryOperatorExpression b => b.Operator is BinaryOperatorType.Add or BinaryOperatorType.Subtract
            or BinaryOperatorType.Multiply or BinaryOperatorType.Divide or BinaryOperatorType.ShiftLeft
            or BinaryOperatorType.ShiftRight
            && IsNumericCarrierExpression(b.Left) && IsNumericCarrierExpression(b.Right),
        _ => false,
    };

    /// <summary>
    /// A 4-byte struct chunk read (<c>local.field</c>, where the field's declaring type is the struct itself) reaches the
    /// tree as <c>Reinterpret&lt;T&gt;(receiver.field)</c>. When the receiver has since been substituted for a local of
    /// another type (<c>m_TopColor.rgba</c> for a <c>Color32</c> local), the field does not exist on that receiver and the
    /// member access cannot compile. The chunk covers the struct's whole value, so the reinterpretation applies to the
    /// receiver itself.
    /// </summary>
    private static void RebindChunkReinterprets(SyntaxTree tree)
    {
        foreach (var inv in AstWalk.Collect<InvocationExpression>(tree))
        {
            if (inv.Parent is null || inv.Arguments.Count != 1) continue;
            if (inv.Target is not MemberReferenceExpression { MemberName: "Reinterpret", TypeArguments.Count: 1 } target) continue;
            var typeArg = target.TypeArguments.ElementAt(0);
            if (typeArg.Annotation<TypeResolveResult>()?.Type is not { Kind: TypeKind.Struct } chunkType) continue;
            if (UnwrapParens(inv.Arguments.Single()) is not MemberReferenceExpression member) continue;
            if (member.Annotation<MemberResolveResult>()?.Member is not IField field) continue;
            if (!string.Equals(field.DeclaringType.FullName, chunkType.FullName, StringComparison.Ordinal)) continue;
            var receiverType = member.Target.Annotation<ResolveResult>()?.Type
                ?? (member.Target as IdentifierExpression)?.Annotation<MemberResolveResult>()?.Type;
            if (receiverType is null || string.Equals(receiverType.FullName, chunkType.FullName, StringComparison.Ordinal)) continue;
            if (IsByRefLikeArgument(typeArg) || IsRefLikeValue(member.Target)) continue;
            var rebuilt = new InvocationExpression(NativeIntrinsicsAst.ReinterpretReferenceOn(
                (Expression)target.Target.Clone(), (AstType)typeArg.Clone()));
            rebuilt.Arguments.Add(member.Target.Detach());
            inv.ReplaceWith(rebuilt);
        }
    }

    /// <summary>
    /// A managed reference (<c>ref byte</c>) can never be a type argument, so <c>Reinterpret&lt;ref byte&gt;</c> is not C#.
    /// <c>AsRef&lt;T&gt;</c> returns the reference such a site wanted.
    /// </summary>
    private static void RewriteByRefReinterprets(SyntaxTree tree)
    {
        foreach (var inv in AstWalk.Collect<InvocationExpression>(tree))
        {
            if (inv.Parent is null) continue;
            if (inv.Target is not MemberReferenceExpression { MemberName: "Reinterpret", TypeArguments.Count: 1 } mr) continue;
            if (mr.TypeArguments.ElementAt(0) is not ComposedType { HasRefSpecifier: true } byRef) continue;
            if (byRef.BaseType is not { } element || element is ComposedType { HasRefSpecifier: true }) continue;
            mr.MemberName = "AsRef";
            byRef.ReplaceWith(element.Detach());
        }
    }

    /// <summary>
    /// <c>Reinterpret&lt;int&gt;(someEnum)</c> is an enum-to-integral conversion, not a reinterpretation: the value is a
    /// boxed enum because the helper takes <c>object</c>. C# spells that as a cast, and the cast is what the original
    /// source had, so the placeholder is redundant for every instantaneous enum value.
    /// </summary>
    private static void FoldReinterpretEnums(SyntaxTree tree)
    {
        foreach (var inv in AstWalk.Collect<InvocationExpression>(tree))
        {
            if (inv.Parent is null || !IsReinterpretCall(inv) || inv.Arguments.Count != 1) continue;
            if (inv.Target is not MemberReferenceExpression { TypeArguments.Count: 1 } target) continue;
            if (target.TypeArguments.First() is not PrimitiveType targetType) continue;
            if (inv.Parent is DirectionExpression or PointerReferenceExpression) continue;
            // Nested same-width fold, piggybacking this existing collect loop (no new scan/pass):
            // Reinterpret<uint>(Reinterpret<int>(x)) — the inner placeholder already produced the
            // same-width integral bits; the outer conversion is a plain modulo-2^n cast (IL conv.u4/
            // conv.i4 never throw), so it needs no second placeholder. Only equal-width integral pairs
            // fold (int/uint, long/ulong, short/ushort, sbyte/byte); pointer-sized and float types are
            // bitcasts, not conversions. The inner call is reused verbatim, so its argument is still
            // evaluated exactly once.
            if (UnwrapParens(inv.Arguments.Single()) is InvocationExpression inner
                && IsReinterpretCall(inner) && inner.Arguments.Count == 1
                && inner.Target is MemberReferenceExpression { TypeArguments.Count: 1 } innerTarget
                && innerTarget.TypeArguments.First() is PrimitiveType innerType
                && SameWidthIntegralPair(targetType.Keyword, innerType.Keyword))
            {
                inv.ReplaceWith(new UncheckedExpression(new CastExpression(targetType.Clone(), inner.Detach())));
                continue;
            }
            if (targetType.Keyword is not ("sbyte" or "byte" or "short" or "ushort" or "int" or "uint" or "long" or "ulong" or "nint" or "nuint")) continue;
            if (EnumTypeOf(inv.Arguments.Single()) is null) continue;
            inv.ReplaceWith(new CastExpression(targetType.Clone(), inv.Arguments.Single().Detach()));
        }
    }

    private static bool SameWidthIntegralPair(string outer, string inner) => (outer, inner) is
        ("uint", "int") or ("int", "uint") or ("ulong", "long") or ("long", "ulong")
        or ("ushort", "short") or ("short", "ushort") or ("byte", "sbyte") or ("sbyte", "byte");

    /// <summary>
    /// <c>Reinterpret&lt;T&gt;(0)</c> is a bitcast of an all-zero value, which is <c>default(T)</c> for every T: null for a
    /// reference, zero for a numeric, an all-zero struct. The lifter emits the <c>ldnull</c> spelling when the zero
    /// arrives as a tracked float constant; what reaches this pass is the same zero after the native-escape
    /// sanitizer folded an unmodelled register read (an <c>xmm0</c> lane) to the literal <c>0</c>, plus the struct
    /// targets the lifter has no <c>initobj</c> temp for. Pointer and by-ref type arguments are left alone: a
    /// <c>default</c> there is not the value a reinterpretation in an address position stands for.
    /// </summary>
    private static void FoldZeroReinterpretArguments(SyntaxTree tree)
    {
        foreach (var inv in AstWalk.Collect<InvocationExpression>(tree))
        {
            if (inv.Parent is null || !IsReinterpretCall(inv) || inv.Arguments.Count != 1) continue;
            if (inv.Target is not MemberReferenceExpression { TypeArguments.Count: 1 } target) continue;
            var typeArg = target.TypeArguments.First();
            if (typeArg is ComposedType { PointerRank: > 0 } or ComposedType { HasRefSpecifier: true }) continue;
            if (inv.Parent is DirectionExpression or PointerReferenceExpression or ExpressionStatement) continue;
            if (!IsZeroLiteral(UnwrapParens(inv.Arguments.Single()))) continue;
            inv.ReplaceWith(new DefaultValueExpression(typeArg.Clone()));
        }
    }

    /// <summary>
    /// True for a literal whose bits are all zero. -0f is not: its sign bit is set. A <c>default(U)</c> argument
    /// counts too: the sanitizer rewrites an unmodelled register read inside a cast to <c>default(int)</c>, and
    /// <c>DefaultValueLiterals</c> only turns that into the printed <c>0</c> after this pass has run.
    /// </summary>
    private static bool IsZeroLiteral(Expression e)
    {
        if (e is DefaultValueExpression) return true;
        // A null argument is the all-zero reference value: its bits are
        // exactly the zero the numeric spellings above stand for, so
        // Reinterpret<T>(null) is default(T) for primitive, struct and
        // reference targets alike. A conditional with a null arm is not:
        // only the literal itself reaches this check.
        if (e is NullReferenceExpression) return true;
        if (e is not PrimitiveExpression p) return false;
        if (p.Value is null) return true;
        return p.Value switch
        {
            int v => v == 0,
            long v => v == 0,
            uint v => v == 0,
            ulong v => v == 0,
            short v => v == 0,
            ushort v => v == 0,
            byte v => v == 0,
            sbyte v => v == 0,
            float v => BitConverter.SingleToInt32Bits(v) == 0,
            double v => BitConverter.DoubleToInt64Bits(v) == 0,
            _ => false,
        };
    }

    /// <summary>The enum type of a value expression, looking through the box that the helper's <c>object</c> parameter adds.</summary>
    private static IType? EnumTypeOf(Expression e)
    {
        // Only the resolved value type counts. A declared-type fallback would also match the element of an enum array
        // (`Reinterpret<long>(someEnumArray)`), which is not a conversion and does not compile as a cast.
        return UnwrapParens(e).Annotation<ResolveResult>()?.Type is { Kind: TypeKind.Enum } enumType ? enumType : null;
    }

    /// <summary>
    /// True when <paramref name="e"/> is a by-ref parameter (or ref local) of a struct: the
    /// value itself is a managed reference, so its numeric slot is the address. A ref-like
    /// struct can never take this slot through a box, but an ordinary struct spelled as a
    /// by-ref parameter reaches the same native address shape and gets the same address
    /// spelling — the alternative is a box-cast of a by-ref variable, which is not C#.
    /// </summary>
    private static bool IsByRefStructValue(Expression e, AstNode context)
    {
        e = UnwrapParens(e);
        if (e is not IdentifierExpression id) return false;
        AstType? declaredType = null;
        var isByRef = false;
        for (var n = context; n is not (null or SyntaxTree); n = n.Parent)
        {
            if (n is BlockStatement block)
            {
                foreach (var stmt in block.Statements.OfType<VariableDeclarationStatement>())
                    foreach (var variable in stmt.Variables)
                        if (variable.Name == id.Identifier)
                        {
                            declaredType = stmt.Type;
                            isByRef = stmt.Type is ComposedType { HasRefSpecifier: true };
                            goto declared;
                        }
            }
            if (n is EntityDeclaration owner)
            {
                var ps = owner switch
                {
                    MethodDeclaration m => m.Parameters,
                    DelegateDeclaration d => d.Parameters,
                    _ => null,
                };
                if (ps is not null)
                    foreach (var p in ps)
                        if (p.Name == id.Identifier)
                        {
                            declaredType = p.Type;
                            isByRef = p.Type is ComposedType { HasRefSpecifier: true }
                                || p.ParameterModifier is ReferenceKind.Ref or ReferenceKind.In or ReferenceKind.Out;
                            goto declared;
                        }
                break;
            }
        }
    declared:
        if (!isByRef) return false;
        var elementType = (declaredType as ComposedType)?.BaseType ?? declaredType;
        if (elementType is not null)
        {
            if (elementType.Annotation<TypeResolveResult>()?.Type is { Kind: TypeKind.Struct } annotated
                && annotated.FullName is not ("System.IntPtr" or "System.UIntPtr"))
                return true;
            if (IsRefLikeAstType(elementType)) return true;
        }
        var valueType = e.Annotation<ResolveResult>()?.Type
            ?? e.Annotation<LocalResolveResult>()?.Type;
        while (valueType is ByReferenceType byRef) valueType = byRef.ElementType;
        return valueType is { Kind: TypeKind.Struct }
            && valueType.FullName is not ("System.IntPtr" or "System.UIntPtr");
    }

    /// <summary>True when the value's static type is a by-ref-like struct (one that can never be boxed).</summary>
    private static bool IsRefLikeValue(Expression e)
    {
        var t = UnwrapParens(e).Annotation<ResolveResult>()?.Type
            ?? (UnwrapParens(e) as MemberReferenceExpression)?.Annotation<ResolveResult>()?.Type
            ?? (UnwrapParens(e) as TypeReferenceExpression)?.Annotation<TypeResolveResult>()?.Type;
        if (DeclaredTypeOf(e) is { } declared && IsRefLikeAstType(declared)) return true;
        if (t is null || t.Kind != TypeKind.Struct) return false;
        if (IsRefLikeDefinition(t.GetDefinition(), 0)) return true;
        // Annotation-less fallback: a `_pointer` member is the Span<T>._pointer lane-0 carrier
        // (a ByReference<T>) the lifter emits; `_pointer` is not a user field name on the
        // surrounding types, and the receiver's declared type does not always resolve here.
        return UnwrapParens(e) is MemberReferenceExpression { MemberName: "_pointer" };
    }

    private static bool IsRefLikeDefinition(ITypeDefinition? def, int depth)
    {
        if (def is null || depth > 8) return false;
        try { if (def.IsByRefLike) return true; }
        catch (InvalidOperationException) { /* unsupported signature shape falls back to the structural check */ }
        // A struct holding a managed reference (a ref field) or a span-shaped member (directly or through
        // a nested ref struct) is by-ref-like: it can never be boxed.
        return def.Fields.Any(f => !f.IsStatic
            && (f.ReturnType.Kind == TypeKind.ByReference
                || f.ReturnType.Name is "ByReference" or "Span" or "ReadOnlySpan"
                || f.ReturnType.Kind == TypeKind.Struct && IsRefLikeDefinition(f.ReturnType.GetDefinition(), depth + 1)));
    }

    private static bool IsRefLikeType(AstType t)
    {
        if (t is ComposedType ct) return IsRefLikeType(ct.BaseType);
        var text = t.ToString();
        var genericStart = text.IndexOf('<');
        if (genericStart >= 0) text = text[..genericStart];
        var dot = text.LastIndexOf('.');
        if (dot >= 0) text = text[(dot + 1)..];
        return text is "ByReference" or "Span" or "ReadOnlySpan";
    }

    /// <summary>True for a type that is a by-ref-like struct in the source itself (<c>System.ByReference&lt;T&gt;</c>).</summary>
    private static bool IsRefLikeAstType(AstType t) => IsRefLikeType(t);

    /// <summary>A type argument the C# compiler refuses to substitute into a generic method: a ref struct.</summary>
    private static bool IsByRefLikeArgument(AstType t)
    {
        if (IsRefLikeAstType(t)) return true;
        try
        {
            return t.Annotation<TypeResolveResult>()?.Type?.GetDefinition()?.IsByRefLike == true;
        }
        catch (InvalidOperationException)
        {
            return false;
        }
    }

    /// <summary>The type a simple identifier or member access was declared with, when its declaration is in the same syntax tree.</summary>
    private static AstType? DeclaredTypeOf(Expression e)
    {
        e = UnwrapParens(e);
        if (e is ThisReferenceExpression)
        {
            var owner = e.GetParent<TypeDeclaration>();
            return owner is null ? null : new SimpleType(owner.Name);
        }
        if (e is IdentifierExpression id)
        {
            for (var n = id.Parent; n is not (null or SyntaxTree); n = n.Parent)
            {
                if (n is BlockStatement block)
                    foreach (var decl in block.Statements.OfType<VariableDeclarationStatement>())
                        if (decl.Variables.Any(v => v.Name == id.Identifier))
                            return (decl.Type as ComposedType)?.BaseType ?? decl.Type;
                if (n is not EntityDeclaration owner) continue;
                var ps = owner switch
                {
                    MethodDeclaration m => m.Parameters,
                    DelegateDeclaration d => d.Parameters,
                    _ => null,
                };
                if (ps is not null)
                    foreach (var p in ps)
                        if (p.Name == id.Identifier) return (p.Type as ComposedType)?.BaseType ?? p.Type;
                break;
            }
            return null;
        }
        if (e is MemberReferenceExpression mr)
        {
            var targetType = DeclaredTypeOf(mr.Target);
            if (targetType is null) return null;
            var typeName = SimpleTypeName(targetType);
            if (typeName is null) return null;
            var tree = mr.GetParent<SyntaxTree>();
            if (tree is null) return null;
            var decl = tree.Descendants.OfType<TypeDeclaration>().FirstOrDefault(t => t.Name == typeName);
            if (decl is null) return null;
            foreach (var member in decl.Members)
            {
                if (member is PropertyDeclaration prop && prop.Name == mr.MemberName)
                    return (prop.ReturnType as ComposedType)?.BaseType ?? prop.ReturnType;
                if (member is FieldDeclaration field && field.Variables.Any(v => v.Name == mr.MemberName))
                    return (field.ReturnType as ComposedType)?.BaseType ?? field.ReturnType;
            }
        }
        return null;
    }

    private static string? SimpleTypeName(AstType type) => type switch
    {
        SimpleType simple => simple.Identifier,
        MemberType member => member.MemberName,
        ComposedType composed => SimpleTypeName(composed.BaseType),
        _ => null,
    };
}
