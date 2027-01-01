using ICSharpCode.Decompiler.CSharp.Syntax;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>
/// A local variable (or parameter) whose name is also a type name used in the same body hides that type for the whole
/// enclosing scope: every earlier <c>eCharacterType.Player</c> then reads as a use of the local (CS0841 "cannot use
/// local variable before it is declared") and every later one binds to the value. The lifter names an otherwise
/// unnamed local after its type, which is exactly how such a collision appears. Renaming the local restores both
/// meanings. Receiver type references are not renamed: they spell genuine type accesses (a nested enum member
/// access stays a type access once the local stops hiding the type).
/// </summary>
public static class LocalNameCollisionRepair
{
    public static int Apply(SyntaxTree tree)
    {
        var renamed = 0;
        foreach (var entity in AstWalk.Collect<EntityDeclaration>(tree))
        {
            var body = GetEntityBody(entity);
            if (body is null || !AstWalk.IsAttachedTo(body, tree)) continue;

            var typeNames = CollectTypeNamesInScope(body);
            if (typeNames.Count == 0) continue;

            var declarations = AstWalk.Collect<VariableInitializer>(body);
            var parameters = entity switch
            {
                MethodDeclaration m => m.Parameters.ToList(),
                ConstructorDeclaration c => c.Parameters.ToList(),
                OperatorDeclaration o => o.Parameters.ToList(),
                _ => [],
            };

            var taken = new HashSet<string>(StringComparer.Ordinal);
            AstWalk.Visit<IdentifierExpression>(body, id => taken.Add(id.Identifier));
            foreach (var vi in declarations) taken.Add(vi.Name);
            foreach (var p in parameters) if (p.Name is { } paramName) taken.Add(paramName);

            foreach (var name in declarations.Select(v => v.Name).Concat(parameters.Select(p => p.Name)).OfType<string>().Distinct().ToList())
            {
                if (!typeNames.Contains(name)) continue;
                // A bare identifier of the same name that is a *member* of the enclosing type would be captured by the
                // rename, so that shape is left for the per-error triage instead.
                if (EnclosingTypeHasMember(entity, name)) continue;

                var fresh = NextFree(name, taken, typeNames);
                taken.Add(fresh);

                foreach (var vi in declarations)
                    if (vi.Name == name) vi.Name = fresh;
                foreach (var p in parameters)
                    if (p.Name == name) p.Name = fresh;
                foreach (var id in AstWalk.Collect<IdentifierExpression>(body, id => id.Identifier == name))
                    id.Identifier = fresh;
                renamed++;
            }
        }
        return renamed;
    }

    /// <summary>
    /// A local that repeats a parameter's name (CS0136). The coroutine reconstruction copies the method signature from
    /// the state machine's kickoff method and then also declares every state-machine field it lifts as a local, so a
    /// field that mirrors a parameter comes back as `<c>Mode mode = default(Mode);</c>` in a method that already takes
    /// `Mode mode` — and any later name use is ambiguous to the compiler. The declaration is pure duplication: the
    /// parameter is the same storage the kickoff method filled, so the declaration is dropped and the parameter is
    /// used directly. A declaration with a meaningful initializer becomes an assignment to the parameter instead, and
    /// a matching `out var` repeat loses its type so it binds to the local that already exists (CS0128).
    /// </summary>
    public static int DropParameterShadowingDeclarations(SyntaxTree tree)
    {
        var repaired = 0;
        foreach (var entity in AstWalk.Collect<EntityDeclaration>(tree))
        {
            var body = GetEntityBody(entity);
            if (body is null || !AstWalk.IsAttachedTo(body, tree)) continue;

            var parameters = entity switch
            {
                MethodDeclaration m => m.Parameters.ToList(),
                ConstructorDeclaration c => c.Parameters.ToList(),
                OperatorDeclaration o => o.Parameters.ToList(),
                _ => [],
            };
            if (parameters.Count > 0)
            {
                var parameterTypes = new Dictionary<string, string>(StringComparer.Ordinal);
                foreach (var p in parameters) if (p.Name is { } parameterName) parameterTypes[parameterName] = p.Type?.ToString() ?? "";

                foreach (var declaration in AstWalk.Collect<VariableDeclarationStatement>(body))
                {
                    if (!AstWalk.IsAttachedTo(declaration, body)) continue;
                    if (declaration.Variables.Count != 1) continue;
                    var variable = declaration.Variables.Single();
                    if (!parameterTypes.TryGetValue(variable.Name, out var parameterType)) continue;
                    if (declaration.Type.ToString() != parameterType) continue;

                    if (variable.Initializer is null || variable.Initializer is DefaultValueExpression)
                    {
                        declaration.Remove();
                    }
                    else
                    {
                        declaration.ReplaceWith(new ExpressionStatement(new AssignmentExpression(
                            new IdentifierExpression(variable.Name), variable.Initializer.Detach())));
                    }
                    repaired++;
                }
            }

            // Also collapse nested block declarations whose name already exists in a covering outer block (CS0136).
            var outerDecls = new Dictionary<string, List<(BlockStatement Block, string Type)>>(StringComparer.Ordinal);
            HashSet<string>? taken = null;
            foreach (var declaration in AstWalk.Collect<VariableDeclarationStatement>(body))
            {
                if (!AstWalk.IsAttachedTo(declaration, body)) continue;
                var block = EnclosingBlock(declaration, body);
                var declType = declaration.Type.ToString();
                if (declaration.Variables.Count == 1)
                {
                    var variable = declaration.Variables.Single();
                    if (outerDecls.TryGetValue(variable.Name, out var prevs)
                        && prevs.FirstOrDefault(p => p.Block != block && Covers(p.Block, block, body)) is { Block: not null } covering)
                    {
                        if (covering.Type == declType)
                        {
                            if (variable.Initializer is null || variable.Initializer is DefaultValueExpression)
                                declaration.Remove();
                            else
                                declaration.ReplaceWith(new ExpressionStatement(new AssignmentExpression(
                                    new IdentifierExpression(variable.Name), variable.Initializer.Detach())));
                            repaired++;
                            continue;
                        }
                    }
                }
                foreach (var variable in declaration.Variables)
                {
                    if (!outerDecls.TryGetValue(variable.Name, out var list)) outerDecls[variable.Name] = list = [];
                    // A typed '_' is a local, even when the initializer is only
                    // present for its effects. Keep each evaluation in place.
                    if (variable.Name == "_" && list.Any(p => p.Block == block))
                    {
                        taken ??= AstWalk.Collect<Identifier>(entity).Select(id => id.Name).ToHashSet(StringComparer.Ordinal);
                        variable.Name = NextFree("_discard", taken, typeNames: []);
                        taken.Add(variable.Name);
                        repaired++;
                        continue;
                    }
                    list.Add((block, declType));
                }
            }

            repaired += RetargetDuplicateOutDeclarations(body, parameters);
        }
        return repaired;
    }

    /// <summary>
    /// `out var x` where `x` is already declared in this or an enclosing block: reuse that local (CS0128), which also
    /// gives it the definite assignment the repeat was working around (CS0165).
    /// </summary>
    private static int RetargetDuplicateOutDeclarations(BlockStatement body, List<ParameterDeclaration> parameters)
    {
        // Every place a name is introduced before this point, so a repeat can tell whether the earlier one covers it.
        var scopes = new Dictionary<string, List<BlockStatement>>(StringComparer.Ordinal);
        foreach (var p in parameters) if (p.Name is { } paramName) scopes[paramName] = [body];
        foreach (var local in AstWalk.Collect<VariableDeclarationStatement>(body))
        {
            var owner = EnclosingBlock(local, body);
            foreach (var v in local.Variables)
            {
                if (v.Name is not { } localName) continue;
                if (!scopes.TryGetValue(localName, out var owners)) scopes[localName] = owners = [];
                owners.Add(owner);
            }
        }

        var repaired = 0;
        // `out var x` is printed from OutVarDeclarationExpression; a `DeclarationExpression` wrapped in an out
        // direction is the same thing by another name, and `out x` after a retarget must lose the typing.
        var declarations = new List<(AstNode Carrier, string Name)>();
        foreach (var outVar in AstWalk.Collect<OutVarDeclarationExpression>(body))
            declarations.Add((outVar, outVar.Variable.Name));
        foreach (var declaration in AstWalk.Collect<DeclarationExpression>(body))
        {
            if (declaration.Designation is not SingleVariableDesignation designation) continue;
            AstNode? carrier = declaration.Parent switch
            {
                DirectionExpression { FieldDirection: FieldDirection.Out } d when d.Expression == declaration => d,
                InvocationExpression or ObjectCreateExpression => declaration,
                _ => null,
            };
            if (carrier is not null) declarations.Add((carrier, designation.Identifier));
        }

        foreach (var (carrier, name) in declarations)
        {
            if (carrier.Parent is null) continue;
            var owner = EnclosingBlock(carrier, body);
            if (!scopes.TryGetValue(name, out var owners))
            {
                scopes[name] = [owner];
                continue;
            }
            // Only a declaration whose scope covers this point can be reused; a same-named local of a sibling block is
            // out of scope, and retargeting to it would produce CS0103 instead of CS0128.
            if (!owners.Any(o => Covers(o, owner, body))) continue;
            var reuse = new DirectionExpression(FieldDirection.Out, new IdentifierExpression(name));
            carrier.ReplaceWith(reuse);
            repaired++;
        }
        return repaired;
    }

    private static BlockStatement EnclosingBlock(AstNode node, BlockStatement body)
    {
        for (var n = node.Parent; n is not null; n = n.Parent)
        {
            if (n is BlockStatement block) return block;
            if (n == body) break;
        }
        return body;
    }

    /// <summary>True when <paramref name="declaring"/> is <paramref name="use"/> or an ancestor of it.</summary>
    private static bool Covers(BlockStatement declaring, BlockStatement use, BlockStatement body)
    {
        for (AstNode? node = use; node is not null; node = node.Parent)
        {
            if (node == declaring) return true;
            if (node == body) break;
        }
        return false;
    }

    /// <summary>Type names that this body uses: <c>SimpleType</c>/<c>MemberType</c> spellings and <c>TypeReferenceExpression</c> targets.</summary>
    private static HashSet<string> CollectTypeNamesInScope(BlockStatement body)
    {
        var names = new HashSet<string>(StringComparer.Ordinal);
        AstWalk.ForEachNode(body, n =>
        {
            switch (n)
            {
                case SimpleType st when !string.IsNullOrEmpty(st.Identifier):
                    names.Add(st.Identifier);
                    break;
                case MemberType mt when !string.IsNullOrEmpty(mt.MemberName):
                    names.Add(mt.MemberName);
                    break;
            }
        });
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

    private static string NextFree(string name, HashSet<string> taken, HashSet<string> typeNames)
    {
        for (var n = 2; ; n++)
        {
            var candidate = name + n;
            if (!taken.Contains(candidate) && !typeNames.Contains(candidate)) return candidate;
        }
    }

    private static BlockStatement? GetEntityBody(EntityDeclaration entity) => entity switch
    {
        MethodDeclaration m => m.Body,
        ConstructorDeclaration c => c.Body,
        Accessor a => a.Body,
        OperatorDeclaration o => o.Body,
        DestructorDeclaration d => d.Body,
        _ => null,
    };
}
