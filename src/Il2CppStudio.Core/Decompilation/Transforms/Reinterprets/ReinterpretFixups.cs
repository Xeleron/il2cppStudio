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
    private static bool IsReinterpretCall(Expression e) =>
        e is InvocationExpression { Target: MemberReferenceExpression { MemberName: "Reinterpret" } };

    private static Expression UnwrapParens(Expression e) =>
        e is ParenthesizedExpression p ? UnwrapParens(p.Expression) : e;

    /// <summary>The passes that must run together, in this order, when declarations are still being fixed up.</summary>
    public static void Apply(SyntaxTree tree)
    {
        UnaddressReinterpretArguments(tree);
        FixRefLikeReinterprets(tree);
        RebindChunkReinterprets(tree);
        RewriteByRefReinterprets(tree);
    }

    /// <summary>Runs only the by-ref-like type-argument repair after pointer receiver lowering has minted new reinterpret calls.</summary>
    public static void FixByRefLikeTypeArguments(SyntaxTree tree) => FixRefLikeReinterprets(tree);

    public static void FoldEnums(SyntaxTree tree) => FoldReinterpretEnums(tree);

    public static void FoldZeroes(SyntaxTree tree) => FoldZeroReinterpretArguments(tree);

    /// <summary>
    /// <c>NativeIntrinsics.Reinterpret&lt;T&gt;(object)</c> takes the value itself, so an address taken only to satisfy that
    /// parameter — <c>(nint)(&amp;local)</c> — is pure pointer syntax: it forces <c>unsafe</c> and is illegal outright in an
    /// iterator method. Pass the value instead.
    /// </summary>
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

    /// <summary>
    /// A ref struct (<c>ByReference&lt;byte&gt;</c>, <c>Span&lt;T&gt;</c>) can never be the argument of the reinterpretation
    /// helper, whose parameter is <c>object</c>: a ref struct cannot be boxed. The value is unknown anyway.
    /// </summary>
    private static void FixRefLikeReinterprets(SyntaxTree tree)
    {
        var usedNames = new HashSet<string>(StringComparer.Ordinal);
        AstWalk.ForEachNode(tree, n =>
        {
            if (n is IdentifierExpression id) usedNames.Add(id.Identifier);
            else if (n is VariableInitializer vi) usedNames.Add(vi.Name);
        });
        var seq = 0;
        foreach (var inv in AstWalk.Collect<InvocationExpression>(tree))
        {
            if (inv.Parent is null) continue;
            // Unsafe.As<TFrom, TTo>(ref value): C# forbids a ref struct as a generic type argument (CS9244), so a
            // reinterpretation between two of them can never compile. The view is a raw alias of the same bytes that
            // no C# expression can name; every site uses it as a temporary receiver, so the target type's default
            // value keeps that member access well-formed.
            if (inv.Target is MemberReferenceExpression { MemberName: "As", TypeArguments.Count: > 0 } unsafeAs
                && unsafeAs.TypeArguments.Any(IsByRefLikeArgument))
            {
                var view = unsafeAs.TypeArguments.Count >= 2 ? unsafeAs.TypeArguments.ElementAt(1) : unsafeAs.TypeArguments.ElementAt(0);
                if (inv.Parent is MemberReferenceExpression or InvocationExpression or VariableInitializer
                    or AssignmentExpression or ParenthesizedExpression or CastExpression)
                {
                    inv.ReplaceWith(new DefaultValueExpression(view.Clone()));
                    continue;
                }
                // Passed by ref (ParseTag(ref As<…>(ref input), …)): a default cannot be a ref argument, so
                // materialize the view in a temp local before the enclosing statement and pass that instead.
                if (inv.Parent is DirectionExpression dir
                    && HoistDefaultTemp(inv, view, usedNames, ref seq) is { } temp)
                {
                    dir.Expression = temp;
                    continue;
                }
            }
            if (inv.Target is not MemberReferenceExpression { MemberName: "Reinterpret", TypeArguments.Count: 1 } mr) continue;
            var arg = mr.TypeArguments.ElementAt(0);
            // A byref-like pointer carrier cannot be boxed. A numeric load of a
            // carrier with a single native-integer field reads that field directly.
            if (arg is PrimitiveType { Keyword: "long" or "ulong" or "nint" or "nuint" }
                && inv.Arguments.Count == 1 && inv.Arguments.Single() is { } operand
                && operand.Annotation<ResolveResult>()?.Type.GetDefinition() is { } carrier
                && (carrier.IsByRefLike || carrier.FullName == "System.ByReference")
                && carrier.Fields.Where(f => !f.IsStatic).ToArray() is [var field]
                && (field.ReturnType.IsKnownType(KnownTypeCode.IntPtr) || field.ReturnType.IsKnownType(KnownTypeCode.UIntPtr)))
            {
                inv.ReplaceWith(new CastExpression(arg.Clone(), new MemberReferenceExpression(operand.Detach(), field.Name)));
                continue;
            }
            if (!IsRefLikeType(arg))
            {
                // A ref struct cannot be boxed either: Reinterpret<T>(reader) with a reader/Span argument can
                // never compile, and the reinterpreted value is unknown anyway. The same holds for a by-ref parameter
                // holding a struct (ref writer): its value is a managed reference, never an object.
                if (inv.Arguments.Count == 1 && arg is not ComposedType { HasRefSpecifier: true }
                    && (IsRefLikeValue(inv.Arguments.Single()) || IsUnboxableByRefArgument(inv.Arguments.Single())))
                    inv.ReplaceWith(new DefaultValueExpression(arg.Clone()));
                continue;
            }
            inv.ReplaceWith(new DefaultValueExpression(arg.Clone()));
        }
    }

    private static IdentifierExpression? HoistDefaultTemp(InvocationExpression inv, AstType view,
        HashSet<string> usedNames, ref int seq)
    {
        var statement = inv.GetParent<Statement>();
        while (statement is not null && statement.Parent is not (BlockStatement or SwitchSection))
            statement = statement.Parent as Statement;
        if (statement is null) return null;
        string name;
        do { name = "__ref" + ++seq; } while (!usedNames.Add(name));
        var decl = new VariableDeclarationStatement(view.Clone(), name, new DefaultValueExpression(view.Clone()));
        if (statement.Parent is BlockStatement block)
            block.InsertChildBefore(statement, decl, BlockStatement.StatementRole);
        else if (statement.Parent is SwitchSection section)
            section.Statements.InsertBefore(statement, decl);
        else
            return null;
        return new IdentifierExpression(name);
    }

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
            var rebuilt = new InvocationExpression(new MemberReferenceExpression(
                (Expression)target.Target.Clone(), target.MemberName));
            rebuilt.Target.AddChild((AstType)typeArg.Clone(), Roles.TypeArgument);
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
            if (target.TypeArguments.First() is not PrimitiveType { Keyword: "sbyte" or "byte" or "short" or "ushort" or "int" or "uint" or "long" or "ulong" or "nint" or "nuint" } targetType) continue;
            if (inv.Parent is DirectionExpression or PointerReferenceExpression) continue;
            if (EnumTypeOf(inv.Arguments.Single()) is null) continue;
            inv.ReplaceWith(new CastExpression(targetType.Clone(), inv.Arguments.Single().Detach()));
        }
    }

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
        if (e is not PrimitiveExpression p) return false;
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

    /// <summary>True when the value's static type is a by-ref-like struct (one that can never be boxed).</summary>
    private static bool IsRefLikeValue(Expression e)
    {
        var t = UnwrapParens(e).Annotation<ResolveResult>()?.Type
            ?? (UnwrapParens(e) as MemberReferenceExpression)?.Annotation<ResolveResult>()?.Type
            ?? (UnwrapParens(e) as TypeReferenceExpression)?.Annotation<TypeResolveResult>()?.Type;
        if (DeclaredTypeOf(e) is { } declared && IsRefLikeAstType(declared)) return true;
        if (t is null || t.Kind != TypeKind.Struct) return false;
        return IsRefLikeDefinition(t.GetDefinition(), 0);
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

    /// <summary>True for an argument that is a <c>ref</c>/<c>out</c>/<c>in</c> parameter (or a ref local) of struct type.</summary>
    private static bool IsUnboxableByRefArgument(Expression e)
    {
        e = UnwrapParens(e);
        if (e.Parent is DirectionExpression) return true;
        if (e is IdentifierExpression id && id.Parent is not MemberReferenceExpression)
        {
            // Only a parameter of this body can be judged from syntax alone: a ref local's own type is the same.
            for (var n = id.Parent; n is not (null or SyntaxTree); n = n.Parent)
            {
                if (n is not EntityDeclaration owner) continue;
                var ps = owner switch
                {
                    MethodDeclaration m => m.Parameters,
                    DelegateDeclaration d => d.Parameters,
                    _ => null,
                };
                if (ps is null) break;
                foreach (var decl in ps)
                    if (decl.Name == id.Identifier && decl.ParameterModifier is ReferenceKind.Ref or ReferenceKind.Out or ReferenceKind.In)
                        return true;
                break;
            }
        }
        return false;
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
