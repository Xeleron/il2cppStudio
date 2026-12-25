using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;

namespace Il2CppStudio.Core.Decompilation.Coroutines;

/// <summary>
/// IL2CPP inlines iterator factories into their callers, so <c>StartCoroutine(BootTimer())</c> lifts as
/// <c>var d = new &lt;BootTimer&gt;d__14(0); d.&lt;&gt;1__state = 0; d.&lt;&gt;4__this = this; StartCoroutine(d);</c>.
/// This folds that sequence back into a call of the reconstructed iterator method.
/// </summary>
public static class FactoryCallSites
{
    public static int Collapse(TypeDeclaration outer, string machineName, MethodDeclaration factory)
    {
        var parameters = factory.Parameters.Select(p => p.Name).ToList();
        var typeArity = factory.TypeParameters.Count;
        var count = 0;

        foreach (var decl in outer.Descendants.OfType<VariableDeclarationStatement>().ToList())
        {
            if (decl.Parent is not BlockStatement block) continue;
            if (decl.Variables.Count != 1 || decl.Variables.First() is not { } v
                || v.Initializer is not ObjectCreateExpression oce
                || FactoryTypeArguments(oce.Type, machineName, typeArity) is not { } typeArguments) continue;
            if (TryCollapseAt(outer, factory, parameters, block, decl, v.Name, oce, typeArguments))
                count++;
        }

        // Also collapse hoisted allocations: `StateMachine d = default; ... d = new StateMachine(0);`
        // including recursive StartCoroutine(SelfCoroutine()) inside the reconstructed factory itself.
        foreach (var assignStmt in outer.Descendants.OfType<ExpressionStatement>().ToList())
        {
            if (assignStmt.Parent is not BlockStatement block) continue;
            if (assignStmt.Expression is not AssignmentExpression
                {
                    Operator: AssignmentOperatorType.Assign,
                    Left: IdentifierExpression lhs,
                    Right: ObjectCreateExpression oce,
                }
                || FactoryTypeArguments(oce.Type, machineName, typeArity) is not { } typeArguments)
                continue;
            if (!TryCollapseAt(outer, factory, parameters, block, assignStmt, lhs.Identifier, oce, typeArguments))
                continue;
            count++;

            var ownerBody = assignStmt.Ancestors.OfType<EntityDeclaration>().FirstOrDefault()?.GetChild(Slots.Body) ?? block;
            if (ownerBody.Descendants.OfType<IdentifierExpression>().Any(i => i.Identifier == lhs.Identifier))
                continue;
            foreach (var d in ownerBody.Descendants.OfType<VariableDeclarationStatement>().Where(d => d.Variables.Count == 1).ToList())
            {
                var dv = d.Variables.Single();
                if (dv.Name == lhs.Identifier && DispatchLayout.IsTrivialZeroOrNullInit(dv.Initializer))
                    d.Remove();
            }
        }

        if (parameters.Count == 0)
        {
            var factoryIsStatic = factory.Modifiers.HasFlag(Modifiers.Static);
            foreach (var oce in outer.Descendants.OfType<ObjectCreateExpression>().ToList())
            {
                if (oce.Parent is null || oce.Parent is VariableInitializer or AssignmentExpression or MemberReferenceExpression) continue;
                if (FactoryTypeArguments(oce.Type, machineName, typeArity) is not { } typeArguments) continue;
                if (oce.Arguments.Count > 1) continue;
                if (oce.Arguments.Count == 1 && oce.Arguments.Single() is not PrimitiveExpression { Value: 0 }) continue;
                if (oce.Ancestors.OfType<TypeDeclaration>().FirstOrDefault() != outer) continue;
                if (!factoryIsStatic && oce.Ancestors.OfType<MethodDeclaration>().FirstOrDefault()?.Modifiers.HasFlag(Modifiers.Static) == true)
                    continue;
                oce.ReplaceWith(new InvocationExpression(new IdentifierExpression(factory.Name, typeArguments)));
                count++;
            }
        }

        return count;
    }

    private static AstType[]? FactoryTypeArguments(AstType machineType, string machineName, int arity)
    {
        if (arity == 0)
            return machineType.ToString().Contains(machineName, StringComparison.Ordinal) ? [] : null;

        var arguments = machineType switch
        {
            SimpleType simple when simple.Identifier == machineName => simple.TypeArguments,
            MemberType member when member.MemberName == machineName => member.TypeArguments,
            _ => null,
        };
        return arguments is not null && arguments.Count == arity
            ? arguments.Select(argument => argument.Clone()).ToArray()
            : null;
    }

    private static bool TryCollapseAt(
        TypeDeclaration outer,
        MethodDeclaration factory,
        List<string> parameters,
        BlockStatement block,
        Statement allocStmt,
        string varName,
        ObjectCreateExpression oce,
        AstType[] typeArguments)
    {
        // Collapsing into a factory call restarts the machine from its initial
        // state, so an allocation primed with any other state must stand as written.
        if (oce.Arguments.Count > 1) return false;
        if (oce.Arguments.Count == 1 && oce.Arguments.Single() is not PrimitiveExpression { Value: 0 })
            return false;
        var args = new Dictionary<string, Expression>();
        var setup = new List<Statement>();
        var siblings = block.Statements.ToList();
        var declIndex = siblings.IndexOf(allocStmt);
        if (declIndex < 0) return false;
        var index = declIndex + 1;
        Statement? Next() => index < siblings.Count ? siblings[index++] : null;
        Expression? receiver = null;
        var capturedLocal = false;
        var activeVar = varName;
        var aliases = new HashSet<string>(StringComparer.Ordinal) { varName };
        var cursor = Next();
        while (cursor is not null)
        {
            if (cursor is ExpressionStatement { Expression: AssignmentExpression { Left: MemberReferenceExpression { Target: IdentifierExpression id } m } a }
                && id.Identifier == activeVar)
            {
                var param = m.MemberName.StartsWith("<>3__", StringComparison.Ordinal) ? m.MemberName[5..] : m.MemberName;
                if (m.MemberName is StateMachineInfo.StateField
                    && a.Right is not PrimitiveExpression { Value: 0 })
                {
                    // A setup store that primes a resume state is not factory setup;
                    // consuming it would silently restart the coroutine.
                    return false;
                }
                if (m.MemberName is StateMachineInfo.StateField) { }
                else if (m.MemberName is StateMachineInfo.ThisField
                    && (a.Right is ThisReferenceExpression
                        || a.Right is IdentifierExpression && a.Right.Annotation<ILVariableResolveResult>() is not null))
                {
                    receiver = a.Right;
                    capturedLocal = receiver is IdentifierExpression;
                }
                else if (m.MemberName is StateMachineInfo.ThisField) break;
                else if (parameters.Contains(param)) args[param] = a.Right;
                else break;
                setup.Add(cursor);
                cursor = Next();
                continue;
            }

            string? newAlias = null;
            if (cursor is VariableDeclarationStatement { Variables.Count: 1 } aliasDecl
                && aliasDecl.Variables.First() is { Initializer: IdentifierExpression initId } av
                && initId.Identifier == activeVar)
            {
                newAlias = av.Name;
            }
            else if (cursor is ExpressionStatement
                {
                    Expression: AssignmentExpression
                    {
                        Operator: AssignmentOperatorType.Assign,
                        Left: IdentifierExpression lhsAlias,
                        Right: IdentifierExpression rhsId
                    }
                }
                && rhsId.Identifier == activeVar
                && !siblings.Take(declIndex).Any(s => s.DescendantsAndSelf.OfType<IdentifierExpression>().Any(i => i.Identifier == lhsAlias.Identifier)))
            {
                newAlias = lhsAlias.Identifier;
            }

            if (newAlias is not null
                && !block.Descendants.OfType<IdentifierExpression>().Any(i =>
                    i.Identifier == activeVar
                    && !allocStmt.Descendants.Contains(i)
                    && !setup.Any(s => i.Ancestors.Contains(s))
                    && !i.Ancestors.Contains(cursor)))
            {
                aliases.Add(newAlias);
                activeVar = newAlias;
                setup.Add(cursor);
                cursor = Next();
                continue;
            }

            break;
        }
        if (!parameters.All(args.ContainsKey)) return false;

        var factoryIsStatic = factory.Modifiers.HasFlag(Modifiers.Static);
        if (receiver is null && !factoryIsStatic)
        {
            var candidates = siblings.Take(declIndex).OfType<VariableDeclarationStatement>()
                .Where(d => d.Variables.Count == 1
                    && (d.Type.ToString() == outer.Name || d.Type.ToString().EndsWith("." + outer.Name, StringComparison.Ordinal))
                    && !block.Descendants.OfType<IdentifierExpression>().Any(i => i.Identifier == d.Variables.First().Name))
                .ToList();
            if (candidates.Count == 1)
            {
                receiver = new IdentifierExpression(candidates[0].Variables.First().Name);
            }
            else
            {
                var outerDef = outer.GetSymbol() as ICSharpCode.Decompiler.TypeSystem.ITypeDefinition;
                var discards = siblings.Take(declIndex).OfType<ExpressionStatement>()
                    .Where(s => s.Expression is AssignmentExpression { Left: IdentifierExpression { Identifier: "_" }, Right: var rhs }
                        && outerDef is not null
                        && rhs.Annotation<ResolveResult>()?.Type?.GetDefinition()?.Equals(outerDef) == true)
                    .ToList();
                if (discards.Count == 1 && discards[0].Expression is AssignmentExpression { Right: var discardRhs })
                {
                    receiver = discardRhs;
                    discards[0].Remove();
                }
                else if (allocStmt.Ancestors.OfType<MethodDeclaration>().FirstOrDefault()?.Modifiers.HasFlag(Modifiers.Static) == true)
                    return false;
            }
        }

        var uses = block.Descendants.OfType<IdentifierExpression>()
            .Where(i => i.Identifier == activeVar && !allocStmt.Descendants.Contains(i) && !setup.Any(s => i.Ancestors.Contains(s)))
            .ToList();
        if (uses.Count == 0 && cursor is ExpressionStatement { Expression: InvocationExpression { Arguments.Count: 1 } inv }
            && inv.Arguments.Single() is IdentifierExpression orphan
            && !block.Descendants.OfType<AssignmentExpression>().Any(a => a.Left is IdentifierExpression l && l.Identifier == orphan.Identifier))
            uses.Add(orphan);
        if (uses.Count != 1) return false;
        if (aliases.Any(an => an != activeVar
            && block.Descendants.OfType<IdentifierExpression>().Any(i => i.Identifier == an && !allocStmt.Descendants.Contains(i) && !setup.Any(s => i.Ancestors.Contains(s)))))
            return false;

        if (capturedLocal && (cursor is not YieldReturnStatement yield || yield.Expression != uses[0]
            || oce.Arguments.Count != 1 || oce.Arguments.Single() is not PrimitiveExpression { Value: 0 }
            || setup.Any(s => s is ExpressionStatement { Expression: AssignmentExpression
                { Left: MemberReferenceExpression { MemberName: StateMachineInfo.StateField }, Right: not PrimitiveExpression { Value: 0 } } })
            || args.Values.Any(a => a is not (IdentifierExpression or PrimitiveExpression or NullReferenceExpression))))
            return false;

        // The argument expressions move from their setup stores to the single use
        // site. That delay is only exact when the use immediately follows the setup,
        // or when every moved expression still denotes the same value at the use:
        // a literal, this, or a local nothing between setup and use assigns to.
        // An argument reading the machine variable itself can never move, because
        // the allocation it reads is removed.
        if (args.Values.Any(a => a.DescendantsAndSelf.OfType<IdentifierExpression>()
                .Any(id => aliases.Contains(id.Identifier))))
            return false;
        var useSibling = siblings.FirstOrDefault(sib => sib.DescendantsAndSelf.Contains(uses[0]));
        var setupEnd = setup.Count > 0 ? siblings.IndexOf(setup[^1]) : declIndex;
        var useIndex = useSibling is null ? -1 : siblings.IndexOf(useSibling);
        if (useIndex < 0 || useIndex > setupEnd + 1)
        {
            var between = useIndex < 0
                ? siblings.Skip(setupEnd + 1).ToList()
                : siblings.Skip(setupEnd + 1).Take(useIndex - setupEnd - 1).ToList();
            bool DelaySafe(Expression e) => e switch
            {
                PrimitiveExpression or NullReferenceExpression or ThisReferenceExpression
                    or DefaultValueExpression => true,
                IdentifierExpression id => !between.Any(sib => sib.DescendantsAndSelf.Any(n =>
                    n is AssignmentExpression { Left: IdentifierExpression w } && w.Identifier == id.Identifier
                    || n is VariableDeclarationStatement vd && vd.Variables.Any(v => v.Name == id.Identifier)
                    || n is DirectionExpression { Expression: IdentifierExpression d } && d.Identifier == id.Identifier
                    || n is UnaryOperatorExpression { Expression: IdentifierExpression u } un
                        && u.Identifier == id.Identifier
                        && un.Operator is UnaryOperatorType.Increment or UnaryOperatorType.Decrement
                            or UnaryOperatorType.PostIncrement or UnaryOperatorType.PostDecrement)),
                _ => false,
            };
            if (!args.Values.All(DelaySafe)) return false;
            if (receiver is IdentifierExpression receiverId && !DelaySafe(receiverId)) return false;
        }

        Expression target = receiver is null or ThisReferenceExpression
            ? new IdentifierExpression(factory.Name, typeArguments)
            : new MemberReferenceExpression(receiver.Clone(), factory.Name, typeArguments);
        var call = new InvocationExpression(target, parameters.Select(p => args[p].Clone()));
        uses[0].ReplaceWith(call);
        foreach (var s in setup) s.Remove();
        allocStmt.Remove();
        return true;
    }
}
