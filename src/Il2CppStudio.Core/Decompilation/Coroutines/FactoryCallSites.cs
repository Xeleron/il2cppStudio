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
        var count = 0;
        foreach (var decl in outer.Descendants.OfType<VariableDeclarationStatement>().ToList())
        {
            if (decl.Ancestors.Contains(factory) || decl.Parent is not BlockStatement block) continue;
            if (decl.Variables.Count != 1 || decl.Variables.First() is not { } v
                || v.Initializer is not ObjectCreateExpression oce || !oce.Type.ToString().Contains(machineName, StringComparison.Ordinal)) continue;

            var args = new Dictionary<string, Expression>();
            var setup = new List<Statement>();
            var siblings = block.Statements.ToList();
            var declIndex = siblings.IndexOf(decl);
            var index = declIndex + 1;
            Statement? Next() => index < siblings.Count ? siblings[index++] : null;
            Expression? receiver = null;
            var capturedLocal = false;
            var cursor = Next();
            while (cursor is ExpressionStatement { Expression: AssignmentExpression { Left: MemberReferenceExpression { Target: IdentifierExpression id } m } a }
                   && id.Identifier == v.Name)
            {
                var param = m.MemberName.StartsWith("<>3__", StringComparison.Ordinal) ? m.MemberName[5..] : m.MemberName;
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
            }
            if (!parameters.All(args.ContainsKey)) continue;

            var factoryIsStatic = factory.Modifiers.HasFlag(Modifiers.Static);
            if (receiver is null && !factoryIsStatic)
            {
                // The compiler elides the <>4__this store when MoveNext never reads it; the receiver
                // value is then a dead local of the factory's type computed just before the allocation.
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
                    // The load may survive only as a discard assignment (`_ = Singleton<X>.Instance;`)
                    // whose value the elided <>4__this store would have carried.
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
                    else if (decl.Ancestors.OfType<MethodDeclaration>().FirstOrDefault()?.Modifiers.HasFlag(Modifiers.Static) == true)
                        continue;
                }
            }

            var uses = block.Descendants.OfType<IdentifierExpression>().Where(i => i.Identifier == v.Name && !setup.Any(s => i.Ancestors.Contains(s))).ToList();
            if (uses.Count == 0 && cursor is ExpressionStatement { Expression: InvocationExpression { Arguments.Count: 1 } inv }
                && inv.Arguments.Single() is IdentifierExpression orphan
                && !block.Descendants.OfType<AssignmentExpression>().Any(a => a.Left is IdentifierExpression l && l.Identifier == orphan.Identifier))
                uses.Add(orphan);
            if (uses.Count != 1) continue;
            // A local can hold a different value when the iterator eventually gets used. An
            // immediately yielded machine uses the receiver captured in its setup above.
            if (capturedLocal && (cursor is not YieldReturnStatement yield || yield.Expression != uses[0]
                || oce.Arguments.Count != 1 || oce.Arguments.Single() is not PrimitiveExpression { Value: 0 }
                || setup.Any(s => s is ExpressionStatement { Expression: AssignmentExpression
                    { Left: MemberReferenceExpression { MemberName: StateMachineInfo.StateField }, Right: not PrimitiveExpression { Value: 0 } } })
                || args.Values.Any(a => a is not (IdentifierExpression or PrimitiveExpression or NullReferenceExpression))))
                continue;

            Expression target = receiver is null or ThisReferenceExpression
                ? new IdentifierExpression(factory.Name)
                : new MemberReferenceExpression(receiver.Clone(), factory.Name);
            var call = new InvocationExpression(target, parameters.Select(p => args[p].Clone()));
            uses[0].ReplaceWith(call);
            foreach (var s in setup) s.Remove();
            decl.Remove();
            count++;
        }
        return count;
    }
}
