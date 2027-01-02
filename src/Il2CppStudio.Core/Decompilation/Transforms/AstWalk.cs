using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;

namespace Il2CppStudio.Core.Decompilation.Transforms;

internal readonly record struct TreeFlags(
    bool HasNativeIntrinsics,
    bool HasCallNative,
    bool HasSqrt,
    bool HasYield,
    bool HasPointerSyntax,
    bool HasPointerField,
    bool HasGetEnumerator,
    bool HasUsingDeclarations,
    bool HasCompilerGeneratedTypes,
    bool HasBodies,
    bool HasStringEquals,
    bool HasVectorOps,
    bool HasTruncate = false,
    bool HasRound = false);

/// <summary>
/// Low-allocation pre-order AST traversal helpers walking <see cref="AstNode.FirstChild"/> and
/// <see cref="AstNode.NextSibling"/> directly without LINQ iterator or ToList overhead.
/// </summary>
internal static class AstWalk
{
    [ThreadStatic] private static Stack<AstNode>? t_walkStack;

    internal static T? FirstOrNull<T>(this AstNodeCollection<T> collection) where T : AstNode =>
        collection.Count > 0 ? collection[0] : null;

    internal static T? LastOrNull<T>(this AstNodeCollection<T> collection) where T : AstNode =>
        collection.Count > 0 ? collection[collection.Count - 1] : null;

    internal static T SingleNode<T>(this AstNodeCollection<T> collection) where T : AstNode =>
        collection[0];

    public static TreeFlags ScanFlags(SyntaxTree tree)
    {
        bool hasNativeIntrinsics = false, hasCallNative = false, hasSqrt = false, hasYield = false,
             hasPointerSyntax = false, hasPointerField = false, hasGetEnumerator = false,
             hasUsingDeclarations = false, hasCompilerGen = false, hasBodies = false,
             hasStringEquals = false, hasVectorOps = false, hasTruncate = false, hasRound = false;

        AstNode? n = tree;
        while (n is not null)
        {
            switch (n)
            {
                case UsingDeclaration:
                    hasUsingDeclarations = true;
                    break;
                case YieldReturnStatement or YieldBreakStatement:
                    hasYield = true;
                    break;
                case PointerReferenceExpression or FixedStatement:
                    hasPointerSyntax = true;
                    break;
                case ComposedType { PointerRank: > 0 }:
                    hasPointerSyntax = true;
                    break;
                case UnaryOperatorExpression { Operator: UnaryOperatorType.Dereference or UnaryOperatorType.AddressOf }:
                    hasPointerSyntax = true;
                    break;
                case FieldDeclaration { ReturnType: ComposedType { PointerRank: > 0 } }:
                    hasPointerField = true;
                    hasPointerSyntax = true;
                    break;
                case FixedFieldDeclaration:
                    // A fixed-size buffer use needs an unsafe context (CS1666
                    // without one) but carries no pointer syntax of its own.
                    hasPointerField = true;
                    hasPointerSyntax = true;
                    break;
                case IdentifierExpression id:
                    var idName = id.Identifier;
                    if (idName == "NativeIntrinsics") hasNativeIntrinsics = true;
                    else if (idName is "Vector2" or "Vector3" or "Vector4" or "Quaternion" or "Mathf" or "Color" or "Matrix4x4") hasVectorOps = true;
                    break;
                case SimpleType st:
                    if (st.Identifier == "NativeIntrinsics") hasNativeIntrinsics = true;
                    else if (st.Identifier is "Vector2" or "Vector3" or "Vector4" or "Quaternion" or "Mathf" or "Color" or "Matrix4x4") hasVectorOps = true;
                    break;
                case MemberType mt:
                    if (mt.MemberName == "NativeIntrinsics") hasNativeIntrinsics = true;
                    else if (mt.MemberName is "Vector2" or "Vector3" or "Vector4" or "Quaternion" or "Mathf" or "Color" or "Matrix4x4") hasVectorOps = true;
                    break;
                case MemberReferenceExpression mr:
                    switch (mr.MemberName)
                    {
                        case "CallNative":
                            hasCallNative = true;
                            hasNativeIntrinsics = true;
                            break;
                        case "Asm" or "Stmt" or "Reinterpret" or "NativeIntrinsics":
                            hasNativeIntrinsics = true;
                            break;
                        case "Sqrt": hasSqrt = true; break;
                        case "Truncate": hasTruncate = true; break;
                        case "Round": hasRound = true; break;
                        case "GetEnumerator": hasGetEnumerator = true; break;
                        case "Equals": hasStringEquals = true; break;
                        case "x" or "y" or "z" or "w" or "r" or "m00" or "sqrMagnitude" or "magnitude" or "normalized"
                            or "op_Addition" or "op_Subtraction" or "op_Multiply" or "op_Division":
                            hasVectorOps = true;
                            break;
                    }
                    break;
                case TypeDeclaration td:
                    if (td.Name.Contains("d__", StringComparison.Ordinal)
                        || td.Name.Contains(">d", StringComparison.Ordinal)
                        || td.Name.Contains("DisplayClass", StringComparison.Ordinal))
                        hasCompilerGen = true;
                    break;
                case BlockStatement bs when bs is not null && bs.Statements.Count > 0
                    && bs.Parent is MethodDeclaration or ConstructorDeclaration or Accessor or DestructorDeclaration or OperatorDeclaration:
                    if (!hasBodies && !IsStubOnly(bs))
                        hasBodies = true;
                    break;
            }

            if (!hasPointerSyntax && n is Expression ex && ex.Annotation<ResolveResult>()?.Type.Kind == TypeKind.Pointer)
                hasPointerSyntax = true;

            var next = n.FirstChild;
            if (next is not null)
            {
                n = next;
                continue;
            }
            while (!ReferenceEquals(n, tree))
            {
                var sib = n.NextSibling;
                if (sib is not null) { n = sib; goto ContinueScan; }
                n = n.Parent;
                if (n is null) break;
            }
            break;
        ContinueScan: ;
        }

        return new TreeFlags(
            hasNativeIntrinsics, hasCallNative, hasSqrt, hasYield,
            hasPointerSyntax, hasPointerField, hasGetEnumerator,
            hasUsingDeclarations, hasCompilerGen, hasBodies,
            hasStringEquals, hasVectorOps, hasTruncate, hasRound);
    }

    private static bool IsStubOnly(BlockStatement bs)
    {
        var first = bs.Statements.FirstOrNull();
        if (first is null) return true;
        if (!ReferenceEquals(first, bs.Statements.LastOrNull())) return false;
        if (first is ThrowStatement { Expression: NullReferenceExpression }) return true;
        return first is ReturnStatement r && (r.Expression is null || r.Expression is NullReferenceExpression or DefaultValueExpression);
    }

    public static List<T> Collect<T>(AstNode? root) where T : AstNode
    {
        var list = new List<T>();
        if (root is not null) CollectInto(root, list);
        return list;
    }

    public static List<T> Collect<T>(AstNode? root, Func<T, bool> predicate) where T : AstNode
    {
        var list = new List<T>();
        if (root is not null) Collect(root, predicate, list);
        return list;
    }

    public static void CollectInto<T>(AstNode? root, List<T> dest) where T : AstNode
    {
        if (root is null) return;
        var n = root.FirstChild;
        while (n is not null)
        {
            if (n is T match) dest.Add(match);
            var next = n.FirstChild;
            if (next is not null) { n = next; continue; }
            while (true)
            {
                var sib = n.NextSibling;
                if (sib is not null) { n = sib; break; }
                n = n.Parent;
                if (n is null || ReferenceEquals(n, root)) return;
            }
        }
    }

    public static void Collect<T>(AstNode? root, Func<T, bool> predicate, List<T> dest) where T : AstNode
    {
        if (root is null) return;
        var n = root.FirstChild;
        while (n is not null)
        {
            if (n is T match && predicate(match)) dest.Add(match);
            var next = n.FirstChild;
            if (next is not null) { n = next; continue; }
            while (true)
            {
                var sib = n.NextSibling;
                if (sib is not null) { n = sib; break; }
                n = n.Parent;
                if (n is null || ReferenceEquals(n, root)) return;
            }
        }
    }

    public static bool HasAny<T>(AstNode? root) where T : AstNode
    {
        if (root is null) return false;
        var n = root.FirstChild;
        while (n is not null)
        {
            if (n is T) return true;
            var next = n.FirstChild;
            if (next is not null) { n = next; continue; }
            while (true)
            {
                var sib = n.NextSibling;
                if (sib is not null) { n = sib; break; }
                n = n.Parent;
                if (n is null || ReferenceEquals(n, root)) return false;
            }
        }
        return false;
    }

    public static bool HasAny(AstNode? root, Func<AstNode, bool> predicate)
    {
        if (root is null) return false;
        var n = root.FirstChild;
        while (n is not null)
        {
            if (predicate(n)) return true;
            var next = n.FirstChild;
            if (next is not null) { n = next; continue; }
            while (true)
            {
                var sib = n.NextSibling;
                if (sib is not null) { n = sib; break; }
                n = n.Parent;
                if (n is null || ReferenceEquals(n, root)) return false;
            }
        }
        return false;
    }

    public static void Visit<T>(AstNode? root, Action<T> visitor) where T : AstNode
    {
        if (root is null) return;
        var stack = t_walkStack;
        t_walkStack = null;
        stack ??= new Stack<AstNode>(64);
        try
        {
            var c = root.LastChild;
            while (c is not null) { stack.Push(c); c = c.PrevSibling; }
            while (stack.Count > 0)
            {
                var n = stack.Pop();
                // Snapshot children before visitor can mutate/replace n.
                var ch = n.LastChild;
                while (ch is not null) { stack.Push(ch); ch = ch.PrevSibling; }
                if (n is T match) visitor(match);
            }
        }
        finally
        {
            stack.Clear();
            if (t_walkStack is null) t_walkStack = stack;
        }
    }

    public static void ForEachNode(AstNode? root, Action<AstNode> visitor)
    {
        if (root is null) return;
        var stack = t_walkStack;
        t_walkStack = null;
        stack ??= new Stack<AstNode>(64);
        try
        {
            var c = root.LastChild;
            while (c is not null) { stack.Push(c); c = c.PrevSibling; }
            while (stack.Count > 0)
            {
                var n = stack.Pop();
                var ch = n.LastChild;
                while (ch is not null) { stack.Push(ch); ch = ch.PrevSibling; }
                visitor(n);
            }
        }
        finally
        {
            stack.Clear();
            if (t_walkStack is null) t_walkStack = stack;
        }
    }

    public static bool IsAttachedTo(AstNode? node, AstNode? ancestor)
    {
        for (AstNode? a = node?.Parent; a is not null; a = a.Parent)
            if (a == ancestor) return true;
        return false;
    }

    /// <summary>
    /// Namespaces of the using directives in the compilation unit that contains <paramref name="node"/>,
    /// in document order. C# permits using directives only at compilation-unit and namespace level, so
    /// this descends into namespace declarations only instead of scanning every node in the tree.
    /// </summary>
    public static IEnumerable<string> UsingNamespaces(AstNode? node)
    {
        if (node is null) yield break;
        var root = node;
        while (root.Parent is not null) root = root.Parent;
        var stack = new Stack<AstNode>(4);
        PushUsingScopeChildren(root, stack);
        while (stack.Count > 0)
        {
            var next = stack.Pop();
            if (next is UsingDeclaration usingDecl)
            {
                if (usingDecl.Namespace is { Length: > 0 } ns) yield return ns;
            }
            else
            {
                PushUsingScopeChildren(next, stack);
            }
        }

        static void PushUsingScopeChildren(AstNode scope, Stack<AstNode> stack)
        {
            for (var child = scope.LastChild; child is not null; child = child.PrevSibling)
                if (child is UsingDeclaration or NamespaceDeclaration)
                    stack.Push(child);
        }
    }
}
