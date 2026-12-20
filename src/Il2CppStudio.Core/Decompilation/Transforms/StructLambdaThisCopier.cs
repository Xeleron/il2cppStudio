using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>
/// C# forbids a lambda or anonymous method inside a struct from capturing <c>this</c> (CS1673). IL2CPP has no closures,
/// so lifted struct bodies routinely read instance members from inside a lambda body. Each such method gets a
/// <c>var self = this;</c> prologue and the lambda's implicit <c>this</c> accesses are redirected to that copy.
/// </summary>
internal static class StructLambdaThisCopier
{
    private const string CopyName = "self";

    public static void Apply(SyntaxTree tree)
    {
        foreach (var td in AstWalk.Collect<TypeDeclaration>(tree))
        {
            if (td.ClassType != ClassType.Struct) continue;
            foreach (var method in td.Members.OfType<MethodDeclaration>())
            {
                if (method.Body is null || method.Modifiers.HasFlag(Modifiers.Static)) continue;
                CopyThisInto(method.Body);
            }
        }
    }

    private static void CopyThisInto(BlockStatement body)
    {
        var lambdas = new List<AstNode>();
        AstWalk.ForEachNode(body, n =>
        {
            if (n is LambdaExpression or AnonymousMethodExpression) lambdas.Add(n);
        });
        if (lambdas.Count == 0) return;

        var captures = new List<AstNode>();
        foreach (var lambda in lambdas)
        {
            AstWalk.ForEachNode(lambda, n =>
            {
                switch (n)
                {
                    case ThisReferenceExpression:
                        captures.Add(n);
                        break;
                    case IdentifierExpression id when id.Annotation<MemberResolveResult>()?.Member is IMember { IsStatic: false }:
                        captures.Add(id);
                        break;
                }
            });
        }
        if (captures.Count == 0) return;

        var name = CopyName;
        for (var i = 1; UsesName(body, name); i++) name = CopyName + i;

        body.Statements.InsertAfter(null, new VariableDeclarationStatement(
            new SimpleType("var"), name, new ThisReferenceExpression()));

        foreach (var node in captures)
        {
            if (node.Parent is null) continue;
            switch (node)
            {
                case ThisReferenceExpression thisRef:
                    thisRef.ReplaceWith(new IdentifierExpression(name));
                    break;
                case IdentifierExpression id:
                    id.ReplaceWith(new MemberReferenceExpression(new IdentifierExpression(name), id.Identifier));
                    break;
            }
        }
    }

    private static bool UsesName(BlockStatement body, string name)
    {
        var used = false;
        AstWalk.ForEachNode(body, n =>
        {
            if (n is IdentifierExpression id && id.Identifier == name) used = true;
        });
        return used;
    }
}
