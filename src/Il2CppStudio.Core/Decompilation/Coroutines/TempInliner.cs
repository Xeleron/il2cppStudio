using ICSharpCode.Decompiler.CSharp.Syntax;
using Il2CppStudio.Core.Decompilation.Transforms;

namespace Il2CppStudio.Core.Decompilation.Coroutines;

/// <summary>
/// Inlines single-use temporary locals into their sole use site. A side-effect-free initializer may move
/// across intervening pure declarations (e.g. <c>Vector3 p = player.position; if (Vector3.Distance(p, …) &lt; 10f)</c>).
/// An initializer with effects may move only into the immediately following statement, and only when
/// everything that statement evaluates before the use is a plain local/parameter/literal read, so the
/// initializer still runs at the same program point, exactly once, in the same order. The declared type
/// is preserved with a cast when the declaration is not <c>var</c>, so overload resolution and implicit
/// conversions at the use site see the same type the local had. Uses under a short-circuit operator,
/// conditional, lambda, loop, or nested block decline: there the initializer would become conditional,
/// deferred, or repeated.
/// </summary>
public static class TempInliner
{
    public static bool Run(BlockStatement body)
    {
        var everChanged = false;
        bool changed;
        do
        {
            changed = false;
            List<VariableDeclarationStatement>? decls = null;
            Dictionary<string, List<IdentifierExpression>>? usesByName = null;
            AstWalk.ForEachNode(body, n =>
            {
                if (n is VariableDeclarationStatement { Variables.Count: 1 } d && d.Parent is BlockStatement)
                {
                    var v = d.Variables.Single();
                    if (v.Initializer is not null)
                        (decls ??= []).Add(d);
                }
                else if (n is IdentifierExpression id)
                {
                    usesByName ??= new Dictionary<string, List<IdentifierExpression>>(StringComparer.Ordinal);
                    if (!usesByName.TryGetValue(id.Identifier, out var list))
                        usesByName[id.Identifier] = list = [];
                    list.Add(id);
                }
            });
            if (decls is null || usesByName is null) break;

            var enclosing = body.Ancestors.FirstOrDefault(static a => a is MethodDeclaration or ConstructorDeclaration or Accessor or OperatorDeclaration);
            var localAndParamNames = CollectLocalAndParamNames(enclosing);

            foreach (var decl in decls)
            {
                if (decl.Parent is not BlockStatement || !AstWalk.IsAttachedTo(decl, body)) continue;
                var v = decl.Variables.Single();
                var attachedUses = usesByName.TryGetValue(v.Name, out var rawUses)
                    ? rawUses.Where(u => AstWalk.IsAttachedTo(u, body)).ToList()
                    : null;
                if (attachedUses is null || attachedUses.Count != 1) continue;
                var use = attachedUses[0];
                if (IsWriteTarget(use)) continue;

                var directAssign = decl.NextSibling is ExpressionStatement { Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign } da }
                    && da.Right == use && (da.Left is IdentifierExpression || da.Left is MemberReferenceExpression { Target: ThisReferenceExpression or IdentifierExpression });
                var directIf = decl.NextSibling is IfElseStatement ifs
                    && (ifs.Condition == use || ifs.Condition is UnaryOperatorExpression { Operator: UnaryOperatorType.Not } u && u.Expression == use);
                var adjacent = !directAssign && !directIf && IsAdjacentUse(decl, use, v.Initializer);
                if (!directAssign && !directIf && !adjacent && !IsPure(v.Initializer)) continue;

                var names = Names(v.Initializer);
                var readsMemory = ReadsNonLocalMemory(v.Initializer, localAndParamNames);
                Statement? cursor = decl.NextSibling as Statement;
                while (cursor is not null && !IsAncestor(use, cursor))
                {
                    if (!IsPureDecl(cursor) || Writes(cursor, names, readsMemory)) { cursor = null; break; }
                    cursor = cursor.NextSibling as Statement;
                }
                if (cursor is null || WritesBefore(ScopeOfUse(cursor, use), use, names, readsMemory)) continue;
                var replacement = v.Initializer.Detach();
                var alreadyTyped = replacement is CastExpression existingCast
                    && existingCast.Type.ToString() == decl.Type.ToString();
                if (adjacent && !alreadyTyped && decl.Type is not SimpleType { Identifier: "var" })
                    replacement = new CastExpression(decl.Type.Clone(), replacement);
                if (replacement is BinaryOperatorExpression or CastExpression or ConditionalExpression
                    && (use.Parent is BinaryOperatorExpression or UnaryOperatorExpression or MemberReferenceExpression
                        or IndexerExpression
                        || use.Parent is InvocationExpression invocation && invocation.Target == use))
                    replacement = new ParenthesizedExpression(replacement);
                use.ReplaceWith(replacement);
                decl.Remove();
                changed = true;
                everChanged = true;
            }
        } while (changed);
        return everChanged;
    }

    /// <summary>
    /// Whether the sole use sits in the statement immediately after the declaration, in a position
    /// evaluated exactly once and unconditionally, with only plain local/parameter/literal reads
    /// evaluated before it. Then moving even an effectful initializer to the use site preserves
    /// program order: nothing observable ran between the declaration and the use, and nothing
    /// observable runs before the use inside its statement either.
    /// </summary>
    private static bool IsAdjacentUse(VariableDeclarationStatement decl, IdentifierExpression use, Expression initializer)
    {
        if (decl.Type is ComposedType { HasRefSpecifier: true }) return false;
        if (decl.NextSibling is not Statement next || !IsAncestor(use, next)) return false;
        // The use must be in the statement's own expression, not a nested statement or branch.
        var scope = next switch
        {
            ExpressionStatement es => (AstNode)es.Expression,
            ReturnStatement rs => rs.Expression,
            ThrowStatement ts => ts.Expression,
            VariableDeclarationStatement { Variables.Count: 1 } vd => vd.Variables.Single().Initializer,
            IfElseStatement ifs => ifs.Condition,
            SwitchStatement sw => sw.Expression,
            _ => null,
        };
        if (scope is null || !IsAncestor(use, scope)) return false;
        if (!InitializerMayMove(initializer)) return false;

        // Ancestors of the use inside the scope must not make evaluation conditional, deferred,
        // or repeated.
        for (AstNode? a = use.Parent; a is not null && a != scope.Parent; a = a.Parent)
        {
            switch (a)
            {
                case ConditionalExpression:
                case LambdaExpression:
                case AnonymousMethodExpression:
                case QueryExpression:
                // A compound assignment reads its target before the right-hand side, and an
                // object/collection initializer runs after the constructor: in both, moving
                // the initializer to the use would cross an observable read or call.
                case AssignmentExpression { Operator: not AssignmentOperatorType.Assign }:
                case ArrayInitializerExpression:
                case BinaryOperatorExpression { Operator: BinaryOperatorType.ConditionalAnd
                    or BinaryOperatorType.ConditionalOr or BinaryOperatorType.NullCoalescing }:
                    return false;
            }
            if (a == scope) break;
        }

        // Pre-order walk of the scope up to the use: every node evaluated before the use that is
        // not an ancestor of it must be a plain read with no observable effect. A member or
        // indexer read, a call, or an allocation before the use could observe (or be observed
        // by) the initializer, so those decline.
        var stack = new Stack<AstNode>(16);
        stack.Push(scope);
        while (stack.Count > 0)
        {
            var n = stack.Pop();
            if (n == use) return true;
            if (!IsAncestor(use, n) && !IsPlainRead(n)) return false;
            var ch = n.LastChild;
            while (ch is not null) { stack.Push(ch); ch = ch.PrevSibling; }
        }
        return false;
    }

    private static bool IsPlainRead(AstNode n) => n switch
    {
        IdentifierExpression or ThisReferenceExpression or BaseReferenceExpression
            or PrimitiveExpression or NullReferenceExpression or TypeReferenceExpression
            or ParenthesizedExpression => true,
        CastExpression c => IsPlainRead(c.Expression),
        UnaryOperatorExpression { Operator: UnaryOperatorType.Not or UnaryOperatorType.Minus
            or UnaryOperatorType.Plus or UnaryOperatorType.BitNot } => true,
        BinaryOperatorExpression { Operator: not (BinaryOperatorType.ConditionalAnd
            or BinaryOperatorType.ConditionalOr or BinaryOperatorType.NullCoalescing) } => true,
        // Type and identifier-token nodes are not evaluated.
        AstType or Identifier => true,
        _ => false,
    };

    /// <summary>Initializers that must stay where they are even for an adjacent use.</summary>
    private static bool InitializerMayMove(Expression initializer)
    {
        var stack = new Stack<AstNode>(16);
        stack.Push(initializer);
        while (stack.Count > 0)
        {
            var n = stack.Pop();
            switch (n)
            {
                case DirectionExpression:
                case AssignmentExpression:
                case LambdaExpression:
                case AnonymousMethodExpression:
                case QueryExpression:
                case UnaryOperatorExpression { Operator: UnaryOperatorType.Increment
                    or UnaryOperatorType.Decrement or UnaryOperatorType.PostIncrement
                    or UnaryOperatorType.PostDecrement or UnaryOperatorType.Await }:
                    return false;
            }
            var ch = n.LastChild;
            while (ch is not null) { stack.Push(ch); ch = ch.PrevSibling; }
        }
        return true;
    }

    private static bool IsAncestor(AstNode node, AstNode potentialAncestor)
    {
        for (AstNode? a = node; a is not null; a = a.Parent)
            if (a == potentialAncestor) return true;
        return false;
    }

    private static bool IsPureDecl(Statement s) =>
        s is VariableDeclarationStatement { Variables.Count: 1 } d && d.Variables.Single().Initializer is not null && IsPure(d.Variables.Single().Initializer);

    private static AstNode ScopeOfUse(Statement s, AstNode use) =>
        s is IfElseStatement ifs && IsAncestor(use, ifs.Condition) ? ifs.Condition : s;

    // A member read is not pure without proof it is a field: a property getter can
    // throw, mutate, or observe a changed receiver, so delaying it to the use site
    // (possibly inside a branch) changes what runs. Only the immutable static
    // members recognized below qualify. Adjacent direct assignment/condition uses
    // bypass this check because the read stays at the same program point.
    private static bool IsPure(Expression e) => e switch
    {
        PrimitiveExpression or NullReferenceExpression or ThisReferenceExpression or IdentifierExpression or TypeReferenceExpression => true,
        MemberReferenceExpression m => IsImmutableStaticMember(m),
        ParenthesizedExpression p => IsPure(p.Expression),
        UnaryOperatorExpression { Operator: UnaryOperatorType.Not or UnaryOperatorType.Minus or UnaryOperatorType.Plus } u => IsPure(u.Expression),
        BinaryOperatorExpression b => IsPure(b.Left) && IsPure(b.Right),
        CastExpression c => IsPure(c.Expression),
        _ => false,
    };

    private static HashSet<string> Names(Expression e)
    {
        var names = new HashSet<string>(StringComparer.Ordinal);
        AddNames(e, names);
        return names;
    }

    private static void AddNames(AstNode root, HashSet<string> names)
    {
        var stack = new Stack<AstNode>(8);
        stack.Push(root);
        while (stack.Count > 0)
        {
            var n = stack.Pop();
            if (n is IdentifierExpression i) names.Add(i.Identifier);
            else if (n is MemberReferenceExpression m) names.Add(m.MemberName);
            var ch = n.LastChild;
            while (ch is not null) { stack.Push(ch); ch = ch.PrevSibling; }
        }
    }

    private static bool OverlapsNames(AstNode root, HashSet<string> names)
    {
        if (names.Count == 0) return false;
        var stack = new Stack<AstNode>(8);
        stack.Push(root);
        while (stack.Count > 0)
        {
            var n = stack.Pop();
            if (n is IdentifierExpression i && names.Contains(i.Identifier)) return true;
            if (n is MemberReferenceExpression m && names.Contains(m.MemberName)) return true;
            var ch = n.LastChild;
            while (ch is not null) { stack.Push(ch); ch = ch.PrevSibling; }
        }
        return false;
    }

    private static HashSet<string> CollectLocalAndParamNames(AstNode? entity)
    {
        var set = new HashSet<string>(StringComparer.Ordinal);
        if (entity is null) return set;
        AstWalk.Visit<VariableInitializer>(entity, vi => set.Add(vi.Name));
        if (entity is MethodDeclaration md)
            foreach (var p in md.Parameters) set.Add(p.Name);
        else if (entity is ConstructorDeclaration cd)
            foreach (var p in cd.Parameters) set.Add(p.Name);
        else if (entity is Accessor)
            set.Add("value");
        return set;
    }

    private static bool ReadsNonLocalMemory(Expression e, HashSet<string> localAndParamNames)
    {
        var stack = new Stack<AstNode>(8);
        stack.Push(e);
        while (stack.Count > 0)
        {
            var n = stack.Pop();
            if (n is MemberReferenceExpression mr)
            {
                if (IsImmutableStaticMember(mr))
                    continue;
                return true;
            }
            if (n is IndexerExpression) return true;
            if (n is IdentifierExpression id && !localAndParamNames.Contains(id.Identifier)) return true;
            var ch = n.LastChild;
            while (ch is not null) { stack.Push(ch); ch = ch.PrevSibling; }
        }
        return false;
    }

    private static bool IsImmutableStaticMember(MemberReferenceExpression mr)
    {
        if (mr.MemberName == "Reinterpret" && mr.Target is TypeReferenceExpression or IdentifierExpression { Identifier: "NativeIntrinsics" })
            return true;
        if (mr.MemberName is not ("MinValue" or "MaxValue" or "Empty" or "PositiveInfinity" or "NegativeInfinity" or "NaN"
            or "PI" or "zero" or "one" or "up" or "down" or "left" or "right" or "forward" or "back" or "identity"
            or "red" or "green" or "blue" or "white" or "black" or "clear"))
            return false;
        return mr.Target is TypeReferenceExpression
            or IdentifierExpression { Identifier: "int" or "Int32" or "uint" or "UInt32" or "long" or "Int64" or "ulong" or "UInt64"
                or "float" or "Single" or "double" or "Double" or "string" or "String" or "Math" or "MathF" or "Mathf"
                or "Vector2" or "Vector3" or "Vector4" or "Quaternion" or "Color" or "Color32" };
    }

    private static bool Writes(AstNode node, HashSet<string> names, bool readsMemory)
    {
        var stack = new Stack<AstNode>(8);
        stack.Push(node);
        while (stack.Count > 0)
        {
            var n = stack.Pop();
            if (readsMemory && n is InvocationExpression or ObjectCreateExpression) return true;
            if (n is DirectionExpression) return true;
            if (n is AssignmentExpression a && OverlapsNames(a.Left, names)) return true;
            if (n is UnaryOperatorExpression { Operator: UnaryOperatorType.Increment or UnaryOperatorType.Decrement
                    or UnaryOperatorType.PostIncrement or UnaryOperatorType.PostDecrement } u && OverlapsNames(u.Expression, names)) return true;
            var ch = n.LastChild;
            while (ch is not null) { stack.Push(ch); ch = ch.PrevSibling; }
        }
        return false;
    }

    private static bool WritesBefore(AstNode scope, AstNode use, HashSet<string> names, bool readsMemory)
    {
        var stack = new Stack<AstNode>(16);
        stack.Push(scope);
        while (stack.Count > 0)
        {
            var n = stack.Pop();
            if (n == use) break;
            if (readsMemory && n is InvocationExpression or ObjectCreateExpression && !IsAncestor(use, n)) return true;
            if (n is DirectionExpression) return true;
            if (n is AssignmentExpression a && OverlapsNames(a.Left, names)) return true;
            if (n is UnaryOperatorExpression { Operator: UnaryOperatorType.Increment or UnaryOperatorType.Decrement
                    or UnaryOperatorType.PostIncrement or UnaryOperatorType.PostDecrement } u && OverlapsNames(u.Expression, names)) return true;
            var ch = n.LastChild;
            while (ch is not null) { stack.Push(ch); ch = ch.PrevSibling; }
        }
        return false;
    }

    private static bool IsWriteTarget(IdentifierExpression id) =>
        id.Parent is AssignmentExpression a && a.Left == id
        || id.Parent is UnaryOperatorExpression { Operator: UnaryOperatorType.Increment or UnaryOperatorType.Decrement
                                                   or UnaryOperatorType.PostIncrement or UnaryOperatorType.PostDecrement }
        || id.Parent is DirectionExpression;
}
