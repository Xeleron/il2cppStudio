using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.CSharp.Syntax.PatternMatching;

namespace Il2CppStudio.Core.Decompilation.Coroutines;

/// <summary>
/// Final pass over a reconstructed coroutine body. Rebuilding control flow from the state dispatch can leave a local
/// used where its declaration is not in scope (declared inside one resume arm, read in another), or drop the
/// declaration together with the dispatch prefix. For every local known from the original MoveNext (or the hoisted
/// field set) that has such a use, the declaration is hoisted to the top of the method as <c>T x = default(T);</c>
/// and inner declarations become plain assignments. Uses are only repaired, never invented.
/// </summary>
internal static class ScopeRepair
{
    public static void Run(BlockStatement body, IReadOnlyDictionary<string, AstType> known, IReadOnlySet<string>? parameters = null)
    {
        SeparateConflictingDeclarations(body, known, parameters);
        foreach (var (name, type) in known)
        {
            var uses = body.Descendants.OfType<IdentifierExpression>()
                .Where(i => i.Identifier == name && !IsBoundInsideNestedFunction(i, body, name))
                .ToList();
            if (uses.Count == 0) continue;
            var decls = body.Descendants.OfType<VariableDeclarationStatement>()
                .Where(d => !IsInsideNestedFunction(d, body) && d.Variables.Any(v => v.Name == name))
                .ToList();
            if (decls.Count == 1 && uses.All(u => InScope(u, decls[0]))) continue;

            var declType = decls.FirstOrDefault()?.Type.Clone() ?? type.Clone();
            foreach (var d in decls) Demote(d, name);
            var hoisted = new VariableDeclarationStatement(declType, name, new DefaultValueExpression(declType.Clone()));
            if (body.Statements.FirstOrDefault() is { } first) body.Statements.InsertBefore(first, hoisted);
            else body.Statements.Add(hoisted);
        }
    }

    private static bool IsInsideNestedFunction(AstNode node, BlockStatement body)
    {
        for (var cur = node.Parent; cur is not null && cur != body; cur = cur.Parent)
            if (cur is LambdaExpression or AnonymousMethodExpression or LocalFunctionDeclarationStatement)
                return true;
        return false;
    }

    private static bool IsBoundInsideNestedFunction(IdentifierExpression use, BlockStatement body, string name)
    {
        for (var cur = use.Parent; cur is not null && cur != body; cur = cur.Parent)
        {
            switch (cur)
            {
                case LambdaExpression lambda:
                    if (lambda.Parameters.Any(p => p.Name == name)) return true;
                    if (lambda.Body is BlockStatement lb && IsDeclaredInScope(use, lb, name)) return true;
                    break;
                case AnonymousMethodExpression anon:
                    if (anon.Parameters.Any(p => p.Name == name)) return true;
                    if (IsDeclaredInScope(use, anon.Body, name)) return true;
                    break;
                case LocalFunctionDeclarationStatement localFn:
                    if (localFn.Declaration.Parameters.Any(p => p.Name == name)) return true;
                    if (IsDeclaredInScope(use, localFn.Declaration.Body, name)) return true;
                    break;
            }
        }
        return false;
    }

    private static bool IsDeclaredInScope(AstNode use, BlockStatement scopeRoot, string name) =>
        scopeRoot.Descendants.OfType<VariableDeclarationStatement>()
            .Any(d => d.Variables.Any(v => v.Name == name) && InScope(use, d));

    private static void SeparateConflictingDeclarations(BlockStatement body, IReadOnlyDictionary<string, AstType> known,
        IReadOnlySet<string>? parameters)
    {
        var identifiers = body.Descendants.OfType<IdentifierExpression>().ToLookup(id => id.Identifier);
        var declarations = body.Descendants.OfType<VariableInitializer>()
            .Where(local => (local.Parent is VariableDeclarationStatement { Parent: BlockStatement }
                    || local.Parent is OutVarDeclarationExpression) && !IsInsideNestedFunction(local, body))
            .ToList();
        var taken = identifiers.Select(group => group.Key).Concat(declarations.Select(local => local.Name))
            .Concat(known.Keys).Concat(parameters ?? Enumerable.Empty<string>()).ToHashSet(StringComparer.Ordinal);
        foreach (var local in declarations)
        {
            var name = local.Name;
            var conflict = local.Parent switch
            {
                VariableDeclarationStatement declaration => known.TryGetValue(name, out var type) && !declaration.Type.IsMatch(type),
                OutVarDeclarationExpression => parameters?.Contains(name) == true,
                _ => false,
            };
            if (!conflict || local.Annotation<ILVariableResolveResult>() is not { } binding) continue;

            var suffix = 2;
            string fresh;
            do { fresh = name + suffix++; } while (!taken.Add(fresh));
            local.Name = fresh;
            foreach (var id in identifiers[name])
                if (id.Annotation<ILVariableResolveResult>()?.Variable == binding.Variable)
                    id.Identifier = fresh;
        }
    }

    /// <summary>A use is in scope when it follows the declaration inside the declaration's block (or a nested block).</summary>
    private static bool InScope(AstNode use, VariableDeclarationStatement decl)
    {
        if (decl.Parent is not BlockStatement block || !use.Ancestors.Contains(block)) return false;
        for (var s = decl.NextSibling; s is not null; s = s.NextSibling)
            if (s == use || use.Ancestors.Contains(s)) return true;
        return false;
    }

    /// <summary><c>T x = e;</c> → <c>x = e;</c>; <c>T x;</c> → removed (other variables in a multi-declaration are kept).</summary>
    private static void Demote(VariableDeclarationStatement d, string name)
    {
        var v = d.Variables.First(x => x.Name == name);
        Statement? replacement = v.Initializer is null ? null
            : new ExpressionStatement(new AssignmentExpression(new IdentifierExpression(name), v.Initializer.Detach()));
        if (d.Variables.Count > 1)
        {
            v.Remove();
            if (replacement is not null) ((BlockStatement)d.Parent!).Statements.InsertAfter(d, replacement);
        }
        else if (replacement is not null) d.ReplaceWith(replacement);
        else d.Remove();
    }

    /// <summary>Locals declared anywhere in the original MoveNext, plus hoisted-field locals by their user names.</summary>
    public static Dictionary<string, AstType> KnownLocals(BlockStatement moveNext, IEnumerable<(string Name, AstType Type)> hoisted)
    {
        var map = new Dictionary<string, AstType>(StringComparer.Ordinal);
        foreach (var d in moveNext.Descendants.OfType<VariableDeclarationStatement>())
            foreach (var v in d.Variables)
                if (d.Type is not SimpleType { Identifier: "var" }) map.TryAdd(v.Name, d.Type);
        foreach (var (name, type) in hoisted) map.TryAdd(name, type);
        return map;
    }
}
