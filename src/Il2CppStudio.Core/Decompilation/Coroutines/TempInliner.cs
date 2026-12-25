using ICSharpCode.Decompiler.CSharp.Syntax;
using Il2CppStudio.Core.Decompilation.Transforms;

namespace Il2CppStudio.Core.Decompilation.Coroutines;

/// <summary>
/// Inlines single-use temporary locals with side-effect-free initializers across intervening pure declarations
/// into their sole use site (e.g. <c>Vector3 p = player.position; if (Vector3.Distance(p, …) &lt; 10f)</c>).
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
                if (!directAssign && !directIf && !IsPure(v.Initializer)) continue;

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
                if (replacement is BinaryOperatorExpression && use.Parent is BinaryOperatorExpression or UnaryOperatorExpression or MemberReferenceExpression)
                    replacement = new ParenthesizedExpression(replacement);
                use.ReplaceWith(replacement);
                decl.Remove();
                changed = true;
                everChanged = true;
            }
        } while (changed);
        return everChanged;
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
