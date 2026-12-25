using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>
/// Rewrites remaining native escape constructs into visible <c>NativeIntrinsics</c> calls and safe pointer
/// spellings. Unresolved native values stay visible instead of being replaced with fabricated zero/default values.
/// </summary>
internal static class NativeEscapeSanitizer
{
    public static void Apply(SyntaxTree tree) => Apply(tree, AstWalk.ScanFlags(tree));

    internal static void Apply(SyntaxTree tree, in TreeFlags flags)
    {
        if (!flags.HasNativeIntrinsics && !flags.HasPointerSyntax) return;
        if (flags.HasPointerSyntax)
        {
            ReplacePointerDirections(tree);
            SanitizePointerExpressions(tree);
        }
        if (flags.HasNativeIntrinsics)
        {
            DropIdentityReinterprets(tree);
            ReplaceInlineAsmCalls(tree);
        }
    }

    /// <summary>
    /// Drops identity reinterpretations: <c>Reinterpret&lt;T&gt;(x)</c> where the tree already proved
    /// <c>x</c> is a <c>T</c> value — a local/parameter declared with the same primitive keyword, a
    /// resolved type with the same known type code, a cast to <c>T</c>, or a nested
    /// <c>Reinterpret&lt;T&gt;</c>. The wrapper changes neither bits nor the consumers' conversions.
    /// Long/native-int interchange stays identity as before. Anything unproven keeps the marker:
    /// a genuine bit reinterpretation (int bits read as float, say) is residue, not identity.
    /// </summary>
    internal static void DropIdentityReinterprets(SyntaxTree tree)
    {
        var scopes = new Dictionary<AstNode, Dictionary<string, string>>();
        foreach (var inv in tree.Descendants.OfType<InvocationExpression>().ToList())
        {
            if (inv.Parent is null) continue;
            if (inv.Target is not MemberReferenceExpression { MemberName: "Reinterpret" } target
                || target.TypeArguments.Count != 1 || inv.Arguments.Count != 1) continue;
            if (target.TypeArguments.First() is not PrimitiveType { Keyword: var kw }) continue;
            if (IsMemberTarget(inv)) continue;
            var arg = inv.Arguments.Single();
            if (!IsIdentityReinterpret(kw, arg, scopes)) continue;
            inv.ReplaceWith(arg.Detach());
        }
    }

    private static bool IsIdentityReinterpret(
        string kw, Expression arg, Dictionary<AstNode, Dictionary<string, string>> scopes)
    {
        // (T)x and Reinterpret<T>(...) already produce a T, whatever x was.
        var unwrapped = arg;
        while (unwrapped is ParenthesizedExpression paren) unwrapped = paren.Expression;
        if (unwrapped is CastExpression { Type: PrimitiveType { Keyword: var castKw } }
            && (castKw == kw || (kw is "long" or "nint" && castKw is "long" or "nint")))
            return true;
        if (unwrapped is InvocationExpression nested
            && nested.Target is MemberReferenceExpression { MemberName: "Reinterpret" } nestedTarget
            && nestedTarget.TypeArguments.Count == 1
            && nestedTarget.TypeArguments.First() is PrimitiveType { Keyword: var nestedKw }
            && (nestedKw == kw || (kw is "long" or "nint" && nestedKw is "long" or "nint")))
            return true;

        var declared = DeclaredIntegralKeyword(arg, scopes);
        if (declared == kw) return true;
        if (kw is "long" or "nint" && declared is "long" or "nint") return true;

        var known = kw switch
        {
            "bool" => KnownTypeCode.Boolean,
            "char" => KnownTypeCode.Char,
            "sbyte" => KnownTypeCode.SByte,
            "byte" => KnownTypeCode.Byte,
            "short" => KnownTypeCode.Int16,
            "ushort" => KnownTypeCode.UInt16,
            "int" => KnownTypeCode.Int32,
            "uint" => KnownTypeCode.UInt32,
            "long" => KnownTypeCode.Int64,
            "ulong" => KnownTypeCode.UInt64,
            "float" => KnownTypeCode.Single,
            "double" => KnownTypeCode.Double,
            "nint" => KnownTypeCode.IntPtr,
            "nuint" => KnownTypeCode.UIntPtr,
            _ => (KnownTypeCode?)null,
        };
        if (known is null) return false;
        var resolved = arg.Annotation<ResolveResult>()?.Type;
        if (resolved?.IsKnownType(known.Value) == true) return true;
        // long/native-int interchange: same bits, same consumers' conversions.
        return kw is "long" or "nint"
            && (resolved?.IsKnownType(KnownTypeCode.Int64) == true
                || resolved?.IsKnownType(KnownTypeCode.IntPtr) == true);
    }

    /// <summary>The declared primitive keyword of an identifier's local/parameter in its innermost
    /// method scope, when the argument is a plain identifier.</summary>
    private static string? DeclaredIntegralKeyword(Expression arg, Dictionary<AstNode, Dictionary<string, string>> scopes)
    {
        if (arg is not IdentifierExpression id) return null;
        var scope = arg.Ancestors.FirstOrDefault(a => a is MethodDeclaration or Accessor or LambdaExpression or AnonymousMethodExpression);
        if (scope is null) return null;
        if (!scopes.TryGetValue(scope, out var map))
        {
            map = [];
            var conflicts = new HashSet<string>(StringComparer.Ordinal);
            void Record(string name, string keyword)
            {
                if (conflicts.Contains(name)) return;
                if (map.TryGetValue(name, out var existing) && existing != keyword)
                {
                    map.Remove(name);
                    conflicts.Add(name);
                }
                else map[name] = keyword;
            }
            if (scope is MethodDeclaration md)
                foreach (var p in md.Parameters)
                    if (p.Type is PrimitiveType { Keyword: var k }) Record(p.Name, k);
            foreach (var vd in scope.Descendants.OfType<VariableDeclarationStatement>())
                if (vd.Type is PrimitiveType { Keyword: var k })
                    foreach (var v in vd.Variables) Record(v.Name, k);
            scopes[scope] = map;
        }
        return map.TryGetValue(id.Identifier, out var found) ? found : null;
    }

    private static void ReplacePointerDirections(SyntaxTree tree)
    {
        foreach (var dir in tree.Descendants.OfType<DirectionExpression>().ToList())
        {
            if (dir.Parent is null) continue;
            if (Unwrap(dir.Expression) is not UnaryOperatorExpression { Operator: UnaryOperatorType.Dereference } deref) continue;
            if (Unwrap(deref.Expression) is not CastExpression { Type: ComposedType { PointerRank: > 0 } ptrType } cast) continue;
            // `ref *(T*)x` denotes the storage at x. Spelling it as a reference to a
            // reinterpretation of x keeps the callee's writes aimed at that storage;
            // a fresh default slot would silently absorb them.
            dir.Expression = NativeIntrinsicsAst.AsRef(StripOnePointer(ptrType), cast.Expression.Detach());
        }
    }

    private static AstType StripOnePointer(ComposedType ptrType)
    {
        if (ptrType.PointerRank > 1 || ptrType.HasNullableSpecifier || ptrType.ArraySpecifiers.Any())
        {
            var ct = new ComposedType
            {
                BaseType = ptrType.BaseType.Clone(),
                HasNullableSpecifier = ptrType.HasNullableSpecifier,
                PointerRank = Math.Max(0, ptrType.PointerRank - 1),
            };
            foreach (var spec in ptrType.ArraySpecifiers) ct.ArraySpecifiers.Add((ArraySpecifier)spec.Clone());
            return ct;
        }
        return ptrType.BaseType.Clone();
    }

    private static void SanitizePointerExpressions(SyntaxTree tree)
    {
        foreach (var p in tree.Descendants.OfType<PointerReferenceExpression>().ToList())
        {
            if (p.Parent is null || Unwrap(p.Target) is not CastExpression { Type: ComposedType { PointerRank: > 0 } ct } cast) continue;
            if (!IsAsmCall(Unwrap(cast.Expression), out _)) continue;
            if (p.Parent is AssignmentExpression a && a.Left == p)
            {
                // A member store through the pointer must land on the original
                // storage: a reference to the reinterpretation is assignable for
                // both class and struct receivers, unlike a fresh default slot.
                var rep = new MemberReferenceExpression(
                    NativeIntrinsicsAst.AsRef(StripOnePointer(ct), cast.Expression.Detach()), p.MemberName);
                foreach (var ta in p.TypeArguments.ToList()) rep.TypeArguments.Add(ta.Detach());
                p.ReplaceWith(rep);
                continue;
            }
            var rep2 = new MemberReferenceExpression(MakeReinterpret(StripOnePointer(ct), cast.Expression.Detach()), p.MemberName);
            foreach (var ta in p.TypeArguments.ToList()) rep2.TypeArguments.Add(ta.Detach());
            p.ReplaceWith(rep2);
        }

        foreach (var u in tree.Descendants.OfType<UnaryOperatorExpression>().Where(u => u.Operator == UnaryOperatorType.Dereference).ToList())
        {
            if (u.Parent is null || Unwrap(u.Expression) is not CastExpression { Type: ComposedType { PointerRank: > 0 } ct } cast) continue;
            if (!IsAsmCall(Unwrap(cast.Expression), out var derefText)) continue;
            if (u.Parent is AssignmentExpression a && a.Left == u)
            {
                // The store itself is the side effect: keep it aimed at the original
                // storage through a reference to the reinterpretation, whatever the
                // right side is. Dropping the store or the whole statement would
                // hide the write and any nested effects.
                u.ReplaceWith(NativeIntrinsicsAst.AsRef(StripOnePointer(ct), cast.Expression.Detach()));
                continue;
            }
            if (IsPredicateOperand(u) && derefText?.StartsWith("global_", StringComparison.Ordinal) != true
                && DropReinterpretForEqualityComparison(u, cast.Expression, StripOnePointer(ct)))
                continue;
            // Every remaining dereference read keeps its provenance as a visible
            // reinterpretation; a fabricated default would present an invented
            // zero value as recovered code.
            u.ReplaceWith(MakeReinterpret(StripOnePointer(ct), cast.Expression.Detach()));
        }
    }

    private static void ReplaceInlineAsmCalls(SyntaxTree tree)
    {
        var predicateSources = CollapseSpilledAsmReinterprets(tree);
        foreach (var inv in tree.Descendants.OfType<InvocationExpression>().ToList())
        {
            if (inv.Parent is null || !IsAsmCall(inv, out _)) continue;
            if (predicateSources.Contains(inv)) continue;
            AstNode anchor = inv;
            while (anchor.Parent is ParenthesizedExpression paren) anchor = paren;
            // A token passed to CallNative is already a `long`: keeping it costs nothing and keeps the metadata item
            // (TypeInfo / MethodInfo / vtable entry) or the unmodelled instruction visible.
            var reinterp = ReinterpretOf(anchor);
            if (IsCallNativeArgument(anchor) || (reinterp is not null && IsCallNativeArgument(reinterp))) continue;
            if (IsDivisor(anchor)) continue;
            var enclosing = EnclosingReinterpret(inv);
            var isPredicateOperand = IsPredicateOperand(anchor);
            if (enclosing is not null && IsMemberTarget(enclosing)) continue;
            if (enclosing is not null && isPredicateOperand)
            {
                TryDropReinterpretChain(enclosing);
                continue;
            }
            if (anchor.Ancestors.OfType<ReturnStatement>().FirstOrDefault() is { Parent: BlockStatement body } ret)
                ret.AddLeadingTrivia(new Comment(" Il2CppStudio: unrecovered native return value.", CommentType.SingleLine));
            if (anchor.Parent is CastExpression cast)
            {
                if (cast.Type is ComposedType { PointerRank: > 0 }) continue;
                // `(T)Asm("…")`: integral casts are legal conversions from the raw long; every other
                // target type becomes a visible reinterpretation instead of disappearing into default(T).
                if (NativeEscapeSanitizer.IsIntegralPrimitive(cast.Type)) continue;
                if (isPredicateOperand && cast.Type is PrimitiveType { Keyword: "object" or "string" }
                    && DropReinterpretForEqualityComparison(cast, (Expression)anchor, cast.Type))
                    continue;
                cast.ReplaceWith(MakeReinterpret(cast.Type.Clone(), inv.Detach()));
                continue;
            }
            // `Reinterpret<T>(Asm("…"))` and bare `Asm("…")` stay visible in every remaining position.
        }
    }

    /// <summary>The <c>Reinterpret</c> invocation wrapping <paramref name="anchor"/>, when there is one.</summary>
    private static InvocationExpression? ReinterpretOf(AstNode anchor) =>
        anchor.Parent is InvocationExpression { Target: MemberReferenceExpression { MemberName: "Reinterpret" } } outer ? outer : null;

    /// <summary>True when <paramref name="e"/> (through parentheses) is the target of a member access.</summary>
    private static bool IsMemberTarget(Expression e)
    {
        AstNode node = e;
        while (node.Parent is ParenthesizedExpression) node = node.Parent;
        return node.Parent is MemberReferenceExpression;
    }

    private static bool IsPredicateOperand(AstNode node)
    {
        while (node.Parent is Expression expression)
        {
            if (expression is ConditionalExpression conditional && node == conditional.Condition) return true;
            if (expression is BinaryOperatorExpression { Operator: BinaryOperatorType.Equality or BinaryOperatorType.InEquality
                or BinaryOperatorType.LessThan or BinaryOperatorType.LessThanOrEqual
                or BinaryOperatorType.GreaterThan or BinaryOperatorType.GreaterThanOrEqual })
                return true;
            node = expression;
        }
        return node.Parent switch
        {
            IfElseStatement branch => node == branch.Condition,
            WhileStatement loop => node == loop.Condition,
            DoWhileStatement loop => node == loop.Condition,
            ForStatement loop => node == loop.Condition,
            SwitchStatement dispatch => node == dispatch.Expression,
            _ => false,
        };
    }

    /// <summary>
    /// Replaces a kept reinterpretation that is equality-compared against null/zero with its bare operand
    /// (inner casts preserved) and the other side with <c>0L</c>: for integer, pointer-sized and reference
    /// types the bit test and the typed comparison agree. Float-family types are excluded — numeric
    /// equality there is not bit equality (−0.0, alternate decimal zero encodings) — as are order
    /// comparisons and member-target positions, where the reinterpretation was kept on purpose.
    /// </summary>
    private static bool DropReinterpretForEqualityComparison(Expression node, Expression replacement, AstType reinterpretType)
    {
        if (IsFloatFamilyType(reinterpretType) || IsBoolType(reinterpretType)
            || !IsIntegralReplacement(replacement)) return false;
        AstNode current = ClimbThroughParensAndIntegralCasts(node);
        if (current.Parent is not BinaryOperatorExpression { Operator: BinaryOperatorType.Equality or BinaryOperatorType.InEquality } comparison)
            return false;
        var other = comparison.Left == current ? comparison.Right : comparison.Left;
        if (other is not (NullReferenceExpression or DefaultValueExpression
            or PrimitiveExpression { Value: 0 or 0L }))
            return false;
        node.ReplaceWith(replacement.Detach());
        other.ReplaceWith(new PrimitiveExpression(0L));
        return true;
    }

    /// <summary>
    /// Drops a whole chain of reinterpretations and casts over a raw operand
    /// (<c>(Object)Reinterpret&lt;object&gt;(Asm(…))</c>, <c>Reinterpret&lt;A&gt;(Reinterpret&lt;B&gt;(Asm(…)))</c>)
    /// when the chain heads an equality comparison against null/zero. Every reinterpretation type
    /// argument and every cast in the chain is checked: float-family layers compare numerically,
    /// not by bits, and keep their spelling.
    /// </summary>
    private static bool TryDropReinterpretChain(InvocationExpression innermost)
    {
        if (!IsReinterpretInvoke(innermost, out var firstType) || IsFloatFamilyType(firstType)
            || IsBoolType(firstType)) return false;
        AstNode top = innermost;
        while (true)
        {
            AstNode node = top;
            while (node.Parent is ParenthesizedExpression) node = node.Parent;
            if (node.Parent is InvocationExpression parent && IsReinterpretInvoke(parent, out var parentType))
            {
                if (IsFloatFamilyType(parentType) || IsBoolType(parentType)) return false;
                top = parent;
                continue;
            }
            if (node.Parent is CastExpression cast)
            {
                if (IsFloatFamilyType(cast.Type) || IsBoolType(cast.Type)) return false;
                top = cast;
                continue;
            }
            break;
        }
        var comparisonNode = ClimbThroughParensAndIntegralCasts(top);
        if (comparisonNode.Parent is not BinaryOperatorExpression { Operator: BinaryOperatorType.Equality or BinaryOperatorType.InEquality } comparison)
            return false;
        var other = comparison.Left == comparisonNode ? comparison.Right : comparison.Left;
        if (other is not (NullReferenceExpression or DefaultValueExpression
            or PrimitiveExpression { Value: 0 or 0L }))
            return false;
        Expression operand = innermost.Arguments.Single();
        while (operand is ParenthesizedExpression paren) operand = paren.Expression;
        if (IsReinterpretInvoke(operand, out _) || !IsIntegralReplacement(operand)) return false;
        top.ReplaceWith(operand.Detach());
        other.ReplaceWith(new PrimitiveExpression(0L));
        return true;
    }

    private static bool IsReinterpretInvoke(Expression e, out AstType typeArg)
    {
        typeArg = null!;
        if (e is InvocationExpression { Arguments.Count: 1 } inv
            && inv.Target is MemberReferenceExpression { MemberName: "Reinterpret" } target
            && target.TypeArguments.Count == 1 && IsNativeIntrinsicsTarget(target.Target))
        {
            typeArg = target.TypeArguments.First();
            return true;
        }
        return false;
    }

    /// <summary>Climbs through parentheses and integral casts only: crossing a cast to a reference
    /// (or float) type would leave the bare long operand typed as that reference.</summary>
    private static AstNode ClimbThroughParensAndIntegralCasts(AstNode node)
    {
        while (node.Parent is ParenthesizedExpression
            || (node.Parent is CastExpression castParent && IsIntegralPrimitive(castParent.Type)))
            node = node.Parent;
        return node;
    }

    private static bool IsDivisor(AstNode node)
    {
        while (true)
        {
            node = ClimbThroughParensAndIntegralCasts(node);
            if (node.Parent is InvocationExpression invocation && IsReinterpretInvoke(invocation, out var type)
                && invocation.Arguments.Single() == node && IsIntegralPrimitive(type))
            {
                node = invocation;
                continue;
            }
            return node.Parent is BinaryOperatorExpression
                { Operator: BinaryOperatorType.Divide or BinaryOperatorType.Modulus } operation
                && operation.Right == node;
        }
    }

    /// <summary>True when <paramref name="e"/> already denotes the raw <c>long</c>/<c>int</c> bits: an
    /// <c>Asm</c>/<c>CallNative</c> call, an integral cast of one, or a local whose declared
    /// or resolved type is proven integral. A bare identifier of unknown or non-integral
    /// type is never assumed integral: comparing it against <c>0L</c> could be wrong or
    /// uncompilable, so the reinterpretation stays.</summary>
    private static bool IsIntegralReplacement(Expression e) => e switch
    {
        InvocationExpression { Target: MemberReferenceExpression { MemberName: "Asm" or "CallNative" } target }
            => IsNativeIntrinsicsTarget(target.Target),
        CastExpression cast => IsIntegralPrimitive(cast.Type) && IsIntegralReplacement(cast.Expression),
        ParenthesizedExpression paren => IsIntegralReplacement(paren.Expression),
        IdentifierExpression id => IsProvenIntegralIdentifier(id),
        _ => false,
    };

    private static bool IsProvenIntegralIdentifier(IdentifierExpression id)
    {
        var resolved = id.Annotation<ResolveResult>()?.Type
            ?? id.Annotation<LocalResolveResult>()?.Type;
        if (resolved is not null)
            return resolved.IsKnownType(KnownTypeCode.SByte) || resolved.IsKnownType(KnownTypeCode.Byte)
                || resolved.IsKnownType(KnownTypeCode.Int16) || resolved.IsKnownType(KnownTypeCode.UInt16)
                || resolved.IsKnownType(KnownTypeCode.Int32) || resolved.IsKnownType(KnownTypeCode.UInt32)
                || resolved.IsKnownType(KnownTypeCode.Int64) || resolved.IsKnownType(KnownTypeCode.UInt64)
                || resolved.IsKnownType(KnownTypeCode.IntPtr) || resolved.IsKnownType(KnownTypeCode.UIntPtr)
                || resolved.IsKnownType(KnownTypeCode.Char);
        var keyword = DeclaredIntegralKeyword(id, []);
        return keyword is "byte" or "sbyte" or "short" or "ushort" or "int" or "uint"
            or "long" or "ulong" or "nint" or "nuint" or "char";
    }

    private static bool IsBoolType(AstType type) => type switch
    {
        PrimitiveType primitive => primitive.Keyword == "bool",
        SimpleType simple => simple.Identifier == "Boolean",
        MemberType member => member.MemberName == "Boolean",
        ComposedType composed => IsBoolType(composed.BaseType),
        _ => false,
    };

    internal static bool IsIntegralPrimitive(AstType type) => type is PrimitiveType primitive
        && primitive.Keyword is "byte" or "sbyte" or "short" or "ushort" or "int" or "uint"
            or "long" or "ulong" or "nint" or "nuint" or "char";

    private static bool IsFloatFamilyType(AstType type) => type switch
    {
        PrimitiveType primitive => primitive.Keyword is "float" or "double" or "decimal",
        SimpleType simple => simple.Identifier is "Single" or "Double" or "Decimal",
        MemberType member => member.MemberName is "Single" or "Double" or "Decimal",
        ComposedType composed => IsFloatFamilyType(composed.BaseType),
        _ => false,
    };

    /// <summary>
    /// The <c>Reinterpret</c> invocation whose argument contains <paramref name="e"/> through casts and
    /// parentheses (a register read reaches the helper as <c>Reinterpret&lt;T&gt;((int)Asm(…))</c>), when there is one.
    /// </summary>
    private static InvocationExpression? EnclosingReinterpret(Expression e)
    {
        AstNode node = e;
        while (node.Parent is ParenthesizedExpression or CastExpression) node = node.Parent;
        return node.Parent is InvocationExpression { Target: MemberReferenceExpression { MemberName: "Reinterpret" } } outer
            ? outer : null;
    }

    /// <summary><c>NativeIntrinsics.Reinterpret&lt;T&gt;(arg)</c> spelled the way the delegate repair builds it.</summary>
    private static InvocationExpression MakeReinterpret(AstType type, Expression arg) =>
        NativeIntrinsicsAst.Reinterpret(type, arg);

    /// <summary>True when the node is an argument of a <c>NativeIntrinsics.CallNative</c> call.</summary>
    private static bool IsCallNativeArgument(AstNode anchor) =>
        anchor.Parent is InvocationExpression call && call.Target is MemberReferenceExpression { MemberName: "CallNative" };

    private static HashSet<InvocationExpression> CollapseSpilledAsmReinterprets(SyntaxTree tree)
    {
        var candidates = new Dictionary<(BlockStatement Body, string VarName), List<InvocationExpression>>();
        foreach (var inv in tree.Descendants.OfType<InvocationExpression>())
        {
            if (inv.Parent is null || !IsAsmCall(inv, out _)) continue;
            AstNode anchor = inv;
            while (anchor.Parent is ParenthesizedExpression paren) anchor = paren;
            string? varName = anchor.Parent switch
            {
                VariableInitializer vi when vi.Initializer == anchor => vi.Name,
                AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: IdentifierExpression id } ae when ae.Right == anchor => id.Identifier,
                _ => null,
            };
            if (varName is null) continue;
            var body = anchor.Ancestors.OfType<EntityDeclaration>().Select(GetBody).FirstOrDefault(b => b is not null);
            if (body is not null)
            {
                var key = (body, varName);
                if (!candidates.TryGetValue(key, out var sources)) candidates[key] = sources = [];
                sources.Add(inv);
            }
        }

        var predicateSources = new HashSet<InvocationExpression>();
        foreach (var ((body, varName), sources) in candidates)
        {
            var decls = body.Descendants.OfType<VariableDeclarationStatement>()
                .Where(v => v.Variables.Any(vi => vi.Name == varName))
                .ToList();
            if (decls.Count == 0) continue;

            var uses = body.Descendants.OfType<IdentifierExpression>()
                .Where(id => id.Identifier == varName && id.TypeArguments.Count == 0).ToList();
            if (uses.Any(id => (id.Parent is not AssignmentExpression assignment || assignment.Left != id)
                    && IsPredicateOperand(id)))
            {
                predicateSources.UnionWith(sources);
                foreach (var id in uses)
                {
                    AstNode p = id;
                    while (p.Parent is ParenthesizedExpression) p = p.Parent;
                    if (p.Parent is InvocationExpression { Arguments.Count: 1 } outerCall
                        && outerCall.Arguments.Single() == p
                        && IsReinterpretInvoke(outerCall, out _)
                        && IsPredicateOperand(outerCall))
                        TryDropReinterpretChain(outerCall);
                }
            }
        }
        return predicateSources;
    }

    private static BlockStatement? GetBody(EntityDeclaration decl) => decl switch
    {
        MethodDeclaration m => m.Body is null ? null : m.Body,
        ConstructorDeclaration c => c.Body is null ? null : c.Body,
        Accessor a => a.Body is null ? null : a.Body,
        _ => null,
    };

    internal static bool IsAsmCall(Expression e, out string? argText)
    {
        argText = null;
        if (e is not InvocationExpression { Target: MemberReferenceExpression { MemberName: "Asm" or "Stmt" } mre } inv) return false;
        if (!IsNativeIntrinsicsTarget(mre.Target)) return false;
        argText = inv.Arguments.FirstOrDefault() is PrimitiveExpression p ? p.Value?.ToString() : inv.Arguments.FirstOrDefault()?.ToString();
        return true;
    }

    private static bool IsNativeIntrinsicsTarget(Expression t) => t switch
    {
        IdentifierExpression { Identifier: "NativeIntrinsics" } => true,
        TypeReferenceExpression { Type: SimpleType { Identifier: "NativeIntrinsics" } } => true,
        TypeReferenceExpression { Type: MemberType { MemberName: "NativeIntrinsics" } } => true,
        MemberReferenceExpression { MemberName: "NativeIntrinsics" } => true,
        _ => false,
    };

    private static Expression Unwrap(Expression e) => e is ParenthesizedExpression p ? Unwrap(p.Expression) : e;
}
