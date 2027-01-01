using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Diagnostics;
using static Il2CppStudio.Core.Decompilation.Coroutines.AsyncStateMachineInfo;
using VariableKind = ICSharpCode.Decompiler.IL.VariableKind;

namespace Il2CppStudio.Core.Decompilation.Coroutines;

public static partial class AsyncTransform
{
    private sealed partial class AwaitPairing
    {
        private readonly HashSet<string> completionVariants = [];
        private string? cleanupLocal;

        private bool MachineField(Expression expression, string name)
        {
            var type = info.Fields[name];
            if (!Field(expression, name) || expression.Annotation<ILVariableResolveResult>() is not null
                || type.Parent is not FieldDeclaration declaration
                || (declaration.Modifiers & (Modifiers.Readonly | Modifiers.Volatile)) != 0
                || !MatchesResolved(expression, type)) return false;
            if (expression.GetSymbol() is not { } symbol) return true;
            var declared = declaration.Variables.Single(v => v.Name == name).GetSymbol();
            var owner = info.Type.GetSymbol() as ITypeDefinition;
            return symbol is IField { IsStatic: false, IsVolatile: false, IsReadOnly: false } field
                && field.Name == name
                && (owner is null || owner.Equals(field.DeclaringTypeDefinition))
                && (type.Annotation<TypeResolveResult>() is not { } resolved || resolved.Type.Equals(field.ReturnType))
                && (declared is null ? owner is not null : declared.Equals(field));
        }

        private bool StateStore(Statement s, int value) =>
            Store(s) is { } a && MachineField(a.Left, info.State) && Literal(a.Right, value);

        private bool BuilderCall(Statement s, string name, out Expression[] args)
        {
            args = [];
            if (s is not ExpressionStatement { Expression: InvocationExpression
                    { Target: MemberReferenceExpression { TypeArguments.Count: 0 } m } call }
                || m.MemberName != name) return false;
            if (!MachineField(m.Target, info.Builder))
            {
                if (info.Kind == BuilderKind.Custom || m.Target is not InvocationExpression { Arguments.Count: 1,
                        Target: MemberReferenceExpression { MemberName: "As", TypeArguments.Count: 2 } cast } reinterpret
                    || reinterpret.Arguments.Single() is not DirectionExpression { FieldDirection: FieldDirection.Ref } reference
                    || !RuntimeUnsafe(reinterpret, cast) || !cast.TypeArguments.All(t => SameType(t, info.BuilderType))
                    || !MachineField(reference.Expression, info.Builder)) return false;
                completionVariants.Add("unsafe-as-builder");
            }
            bool Valid(ISymbol? symbol) => symbol is null || symbol is IMethod
                { IsStatic: false, TypeParameters.Count: 0, ReturnType.Kind: TypeKind.Void, DeclaringType: { } owner } method
                && method.Name == name && method.Parameters.Count == call.Arguments.Count
                && method.Parameters.All(p => p.ReferenceKind == ReferenceKind.None)
                && (name != "SetException" || method.Parameters is [{ Type.FullName: "System.Exception" }])
                && (name != "SetResult" || info.Kind != BuilderKind.TaskGeneric
                    || owner.TypeArguments is [var resultType] && method.Parameters is [var parameter]
                        && resultType.Equals(parameter.Type))
                && (info.BuilderType.Annotation<TypeResolveResult>() is { } builder
                    ? builder.Type.Equals(owner)
                    : SameType(new TypeSystemAstBuilder().ConvertType(owner), info.BuilderType));
            if (!Valid(call.GetSymbol()) || !Valid(m.GetSymbol())) return false;
            args = call.Arguments.ToArray();
            return true;
        }

        private static bool TrimReturn(List<Statement> statements)
        {
            if (statements.LastOrDefault() is not ReturnStatement { Expression: null }) return false;
            statements.RemoveAt(statements.Count - 1);
            return true;
        }

        // A terminal branch to the method's sole named return has the same
        // effect as a return at the branch. Other labels stay in the dispatch.
        private void InlineExit(List<Statement> all)
        {
            if (all is not [.., LabelStatement exit, ReturnStatement { Expression: null }]
                || string.IsNullOrEmpty(exit.Label)
                || body.Descendants.OfType<LabelStatement>().Count(l => l.Label == exit.Label) != 1) return;
            var jumps = body.Descendants.OfType<GotoStatement>().Where(g => g.Label == exit.Label).ToArray();
            if (jumps.Length == 0 || jumps.Any(g => g.Parent == body)) return;
            foreach (var jump in jumps) jump.ReplaceWith(new ReturnStatement());
            all.RemoveAt(all.Count - 2);
            completionVariants.Add("shared-return");
        }

        // Only peel a final lexical scope. Its declarations cannot shadow or
        // escape into a following sibling. Every preceding statement must be
        // accounted for by ReadDeclarations.
        private string? Completion(out List<Statement> core, out Expression[] result)
        {
            core = [];
            result = [];
            var all = body.Statements.ToList();
            if (!body.Descendants.OfType<TryCatchStatement>().Any())
                return body.Descendants.OfType<InvocationExpression>().Any(c => c.Target is MemberReferenceExpression { MemberName: "SetException" })
                    ? "completion:unprotected-setexception" : "completion:no-catch";
            if (info.Kind != BuilderKind.Custom) InlineExit(all);
            TrimReturn(all);
            if (info.Kind != BuilderKind.Custom)
            {
                while (all.LastOrDefault() is BlockStatement or TryCatchStatement { CatchClauses.Count: 0, FinallyBlock: not null })
                {
                    var last = all[^1];
                    if (!ReadDeclarations(all.SkipLast(1))) return "completion:prefix";
                    if (last is BlockStatement block)
                    {
                        completionVariants.Add("block");
                        all = block.Statements.ToList();
                    }
                    else
                    {
                        var wrapper = (TryCatchStatement)last;
                        if (!Cleanup(wrapper.FinallyBlock!)) return "completion:finally";
                        all = wrapper.TryBlock.Statements.ToList();
                    }
                    TrimReturn(all);
                }
            }

            var guards = all.OfType<TryCatchStatement>().ToArray();
            if (guards.Length == 0)
                return body.Descendants.OfType<CatchClause>().Any() ? "completion:nested-catch" : "completion:no-catch";
            if (guards.Length != 1 || guards[0].CatchClauses.Count > 1) return "completion:multiple-handlers";
            var guard = guards[0];
            if (guard.CatchClauses.Count == 0) return "completion:no-setexception";
            if (!ReadDeclarations(all.TakeWhile(s => s != guard))) return "dispatch";
            var success = all.Skip(all.IndexOf(guard) + 1).ToList();
            var outsideTry = success.Count != 0;
            if (guard.FinallyBlock is { } cleanup && (info.Kind == BuilderKind.Custom || !Cleanup(cleanup)))
                return "completion:finally";
            if (Handler(guard.CatchClauses.Single(), outsideTry) is { } error) return error;

            core = guard.TryBlock.Statements.ToList();
            if (!outsideTry)
            {
                TrimReturn(core);
                if (core.Count < 2) return "completion:no-setresult";
                success = core.GetRange(core.Count - 2, 2);
                core.RemoveRange(core.Count - 2, 2);
            }
            if (success.Count != 2 || !StateStore(success[0], -2)
                || !BuilderCall(success[1], "SetResult", out result)
                || info.Kind == BuilderKind.TaskGeneric && result.Length != 1
                || info.Kind != BuilderKind.TaskGeneric && info.Kind != BuilderKind.Custom && result.Length != 0
                || result.Length > 1) return "completion:no-setresult";
            // Outside the protected region an exception in the return operand
            // would escape the builder. Moving such an expression is unsafe.
            if (result is [var returned])
            {
                var types = Arguments(info.BuilderType);
                if (info.Kind == BuilderKind.Custom && types.Length == 0) types = Arguments(factory.ReturnType);
                if (types.Length > 1) return "completion:partial";
                var expected = types.SingleOrDefault();
                var declared = DeclaredType(returned);
                if (expected is not null && !MatchesResolved(returned, expected)
                    || expected is not null && declared is not null && !IsVar(declared) && !SameType(declared, expected)
                    || outsideTry && declared is null && returned is not (PrimitiveExpression or NullReferenceExpression or DefaultValueExpression))
                    return "completion:partial";
            }
            completionVariants.Add(outsideTry ? "result-after-try" : "result-in-try");
            return null;
        }

        // The stack slot dies on every MoveNext exit, including suspension.
        // Never clear a spill field here. MatchAwait must independently prove
        // this is an awaiter local and the output must contain no use of it.
        private bool Cleanup(BlockStatement block)
        {
            if (block.Statements.Count == 0)
            {
                completionVariants.Add("empty-finally");
                return true;
            }
            if (cleanupLocal is not null || block.Statements.Count != 1
                || Store(block.Statements.Single()) is not { Left: IdentifierExpression { TypeArguments.Count: 0 } slot,
                    Right: DefaultValueExpression value }
                || declarations.SingleOrDefault(d => d.Variables.Single().Name == slot.Identifier) is not { } declaration
                || slot.GetSymbol() is IMember or IParameter
                || !ReferenceEquals(slot.GetILVariable(), declaration.Variables.Single().GetILVariable())
                || value.Type is not null && !SameType(value.Type, declaration.Type)
                || !MatchesResolved(slot, declaration.Type)) return false;
            cleanupLocal = slot.Identifier;
            completionVariants.Add("awaiter-local-finally");
            return true;
        }

        private string? Handler(CatchClause handler, bool outsideTry)
        {
            if (handler.Condition is not null) return "completion:catch-filter";
            var caught = handler.VariableName;
            if (string.IsNullOrEmpty(caught) || info.Fields.ContainsKey(caught) || localTypes.ContainsKey(caught)
                || handler.Type is { } type && !IsBcl(type, "System.Exception")) return "completion:catch-binding";
            if (handler.Type is null) completionVariants.Add("catch-all");
            var failure = handler.Body.Statements.ToList();
            var exits = TrimReturn(failure);

            bool ExceptionUse(Expression? e, string name, AstNode binding)
            {
                if (e is not IdentifierExpression { TypeArguments.Count: 0 } id || id.Identifier != name
                    || id.GetSymbol() is IMember or IParameter
                    || id.Annotation<ResolveResult>() is { } rr && rr.Type.FullName != "System.Exception") return false;
                var variable = id.GetILVariable();
                var declared = binding.Annotation<ILVariableResolveResult>()?.Variable;
                return ReferenceEquals(variable, declared) && (variable is null || variable.Type.FullName == "System.Exception"
                    && (binding == handler ? variable.Kind is VariableKind.ExceptionLocal or VariableKind.ExceptionStackSlot
                        : variable.Kind is VariableKind.Local or VariableKind.StackSlot));
            }

            AstNode source = handler;
            var name = caught;
            if (info.Kind != BuilderKind.Custom && failure.FirstOrDefault() is VariableDeclarationStatement
                { Variables.Count: 1, Modifiers: Modifiers.None } alias)
            {
                var local = alias.Variables.Single();
                if (string.IsNullOrEmpty(local.Name) || local.GetSymbol() is IMember or IParameter
                    || !IsVar(alias.Type) && !IsBcl(alias.Type, "System.Exception")
                    || !ExceptionUse(local.Initializer, caught, handler)
                    || body.Descendants.OfType<IdentifierExpression>().Count(i => i.Identifier == local.Name) != 1)
                    return "completion:catch-alias";
                source = local;
                name = local.Name;
                failure.RemoveAt(0);
                completionVariants.Add("exception-local");
            }
            // Preserve the existing report for malformed handler bodies while
            // distinguishing the failed obligations in the detailed counters.
            if (failure.Count != 2)
            {
                ShapeCounters.Hit("async:completion:declined:catch-body");
                return "completion:no-setexception";
            }
            if (!exits && outsideTry) return "completion:catch-fallthrough";
            if (!StateStore(failure[0], -2)) return "completion:catch-state";
            if (!BuilderCall(failure[1], "SetException", out var args) || args.Length != 1)
                return "completion:catch-builder";
            if (ExceptionUse(args[0], name, source)) return null;
            ShapeCounters.Hit("async:completion:declined:exception-identity");
            return "completion:no-setexception";
        }
    }
}
