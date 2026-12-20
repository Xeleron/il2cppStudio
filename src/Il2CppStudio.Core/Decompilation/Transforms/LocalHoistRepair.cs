using ICSharpCode.Decompiler.CSharp.Syntax;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>
/// A local is declared where the lift first *stores* it, which is not always before its first *read*: the store can
/// sit in one branch while the read is after the merge, and a nested block that precedes the declaration can read it
/// in the same scope. The printer then emits the read above the declaration, which C# rejects ("cannot use local
/// variable 'x' before it is declared"). Hoist the declaration to the block that encloses both, leaving the
/// initializer behind as an assignment. When the name is already used by a parameter or a member of the enclosing
/// type, the earlier reads mean that other symbol, so the local is renamed instead of hoisted.
/// </summary>
public static class LocalHoistRepair
{
    public static int Apply(SyntaxTree tree)
    {
        var repaired = 0;
        foreach (var entity in AstWalk.Collect<EntityDeclaration>(tree))
        {
            var body = GetEntityBody(entity);
            if (body is null || !AstWalk.IsAttachedTo(body, tree)) continue;
            repaired += Repair(entity, body);
        }
        return repaired;
    }

    private static int Repair(EntityDeclaration entity, BlockStatement body)
    {
        var order = new Dictionary<AstNode, int>();
        var index = 0;
        AstWalk.ForEachNode(body, n => order[n] = index++);

        var decls = new List<VariableDeclarationStatement>();
        AstWalk.Visit<VariableDeclarationStatement>(body, d =>
        {
            if (d.Parent is BlockStatement && d.Variables.Count == 1
                && !d.Modifiers.HasFlag(Modifiers.Const)
                && d.Type is not SimpleType { Identifier: "var" }
                && d.Type is not ComposedType { HasRefSpecifier: true }
                && AstWalk.IsAttachedTo(d, body))
                decls.Add(d);
        });
        if (decls.Count == 0) return 0;

        var declCount = new Dictionary<string, int>(StringComparer.Ordinal);
        foreach (var d in decls)
            declCount[d.Variables.Single().Name] = declCount.GetValueOrDefault(d.Variables.Single().Name) + 1;

        var parameters = ParameterNames(entity);
        var repaired = 0;
        foreach (var decl in decls)
        {
            if (!AstWalk.IsAttachedTo(decl, body)) continue;
            var name = decl.Variables.Single().Name;
            if (declCount[name] != 1) continue;

            var before = FirstReadBefore(decl, name, order);
            if (before is null) continue;

            // The name already denotes a parameter or a member of the enclosing type where the read happens; the
            // local is a different symbol that merely reuses it, so rename the local and its own reads.
            if (parameters.Contains(name) || EnclosingTypeHasMember(entity, name))
            {
                if (Rename(decl, name, order)) repaired++;
                continue;
            }

            if (!Hoist(decl, name, before, order)) continue;
            repaired++;
        }
        return repaired;
    }

    private static IdentifierExpression? FirstReadBefore(VariableDeclarationStatement decl, string name, Dictionary<AstNode, int> order)
    {
        var declPos = order[decl];
        IdentifierExpression? first = null;
        AstWalk.Visit<IdentifierExpression>(CheckDeclBody(decl, name), id =>
        {
            if (id.Identifier != name) return;
            if (id.Parent is MemberReferenceExpression mr && mr.MemberName == name && mr.Target != id) return;
            if (order.TryGetValue(id, out var pos) && pos < declPos && (first is null || pos < order[first]))
                first = id;
        });
        return first;
    }

    /// <summary>The declaration itself reads nothing, but a sibling read in the same block is what we are after.</summary>
    private static AstNode CheckDeclBody(VariableDeclarationStatement decl, string name) =>
        decl.Parent is BlockStatement block ? block : decl;

    private static bool Hoist(VariableDeclarationStatement decl, string name, IdentifierExpression read, Dictionary<AstNode, int> order)
    {
        var target = decl.Parent as BlockStatement;
        while (target is not null && !read.Ancestors.Contains(target))
            target = target.Parent as BlockStatement;
        if (target is null) return false;

        var initializer = decl.Variables.Single().Initializer;
        if (initializer is ArrayInitializerExpression) return false;

        var type = decl.Type.Clone();
        if (initializer is not null && initializer is not DefaultValueExpression)
        {
            var init = initializer.Detach();
            decl.ReplaceWith(new ExpressionStatement(new AssignmentExpression(new IdentifierExpression(name), init)));
        }
        else
        {
            decl.Remove();
        }

        target.Statements.InsertBefore(target.Statements.FirstOrDefault(),
            new VariableDeclarationStatement(type, name, new DefaultValueExpression(type.Clone())));
        return true;
    }

    private static bool Rename(VariableDeclarationStatement decl, string name, Dictionary<AstNode, int> order)
    {
        var body = decl.Ancestors.OfType<BlockStatement>().LastOrDefault();
        if (body is null) return false;

        var taken = new HashSet<string>(StringComparer.Ordinal);
        AstWalk.Visit<IdentifierExpression>(body, id => taken.Add(id.Identifier));
        AstWalk.Visit<VariableInitializer>(body, v => taken.Add(v.Name));

        var fresh = name + "2";
        for (var n = 3; taken.Contains(fresh); n++) fresh = name + n;

        var pos = order[decl];
        decl.Variables.Single().Name = fresh;
        AstWalk.Visit<IdentifierExpression>(body, id =>
        {
            if (id.Identifier != name) return;
            if (id.Parent is MemberReferenceExpression mr && mr.MemberName == name && mr.Target != id) return;
            if (order.TryGetValue(id, out var usePos) && usePos < pos) return;
            id.Identifier = fresh;
        });
        return true;
    }

    private static HashSet<string> ParameterNames(EntityDeclaration entity)
    {
        var names = new HashSet<string>(StringComparer.Ordinal);
        switch (entity)
        {
            case MethodDeclaration m:
                foreach (var p in m.Parameters) names.Add(p.Name);
                break;
            case ConstructorDeclaration c:
                foreach (var p in c.Parameters) names.Add(p.Name);
                break;
            case OperatorDeclaration o:
                foreach (var p in o.Parameters) names.Add(p.Name);
                break;
        }
        return names;
    }

    private static bool EnclosingTypeHasMember(EntityDeclaration entity, string name)
    {
        for (var t = entity.Parent as TypeDeclaration; t is not null; t = t.Parent as TypeDeclaration)
        {
            if (t.TypeParameters.Any(tp => tp.Name == name)) return true;
            if (t.Members.OfType<FieldDeclaration>().Any(f => f.Variables.Any(v => v.Name == name))) return true;
            if (t.Members.OfType<PropertyDeclaration>().Any(p => p.Name == name)) return true;
            if (t.Members.OfType<MethodDeclaration>().Any(m => m.Name == name)) return true;
            if (t.Members.OfType<EventDeclaration>().Any(e => e.Name == name)) return true;
        }
        return false;
    }

    private static BlockStatement GetEntityBody(EntityDeclaration entity) => entity switch
    {
        MethodDeclaration m => m.Body,
        ConstructorDeclaration c => c.Body,
        Accessor a => a.Body,
        OperatorDeclaration o => o.Body,
        DestructorDeclaration d => d.Body,
        _ => null,
    };
}
