using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.TypeSystem;
using static Il2CppStudio.Core.Decompilation.Coroutines.AsyncStateMachineInfo;

namespace Il2CppStudio.Core.Decompilation.Coroutines;

public static partial class AsyncTransform
{
    private sealed partial class AwaitPairing
    {
        private readonly Dictionary<string, VariableInitializer> localBindings = new(StringComparer.Ordinal);
        private string resultShape = "direct";

        private bool LocalIdentity(IdentifierExpression use) =>
            use.TypeArguments.Count == 0 && use.GetSymbol() is not (IMember or IParameter)
            && localBindings.TryGetValue(use.Identifier, out var declaration)
            && ReferenceEquals(use.GetILVariable(), declaration.GetILVariable());

        private bool ResultSlot(Expression value, AstType expected)
        {
            if (!MatchesResolved(value, expected)) return false;
            if (value is IdentifierExpression id && LocalIdentity(id))
                return SameType(localTypes[id.Identifier], expected);
            return info.Fields.Any(pair => (info.HoistedLocals.ContainsKey(pair.Key) || info.Copies.ContainsKey(pair.Key))
                && MachineField(value, pair.Key) && SameType(pair.Value, expected));
        }

        // A temporary holding the terminal value must be single-use, in the
        // same basic block and bound to this exact state field. Do not infer
        // completion from the absence of further writes or a name like Done.
        private void FoldTerminalConstant()
        {
            foreach (var write in body.Descendants.OfType<ExpressionStatement>().ToArray())
            {
                if (Store(write) is not { Right: IdentifierExpression id } store
                    || !MachineField(store.Left, info.State) || !LocalIdentity(id)
                    || localBindings[id.Identifier] is not { Initializer: { } init,
                        Parent: VariableDeclarationStatement { Modifiers: Modifiers.None, Variables.Count: 1 } declaration }
                    || write.Parent is not BlockStatement block || declaration.Parent != block
                    || block.Statements.TakeWhile(s => s != write).LastOrDefault() != declaration
                    || !SameType(declaration.Type, info.Fields[info.State]) || info.StateNumber(init) != -2
                    || body.Descendants.OfType<IdentifierExpression>().Count(i => i.Identifier == id.Identifier) != 1)
                    continue;
                store.Right = init.Detach();
                declaration.Remove();
                completionVariants.Add("terminal-constant");
            }
        }

        private string? ReadSuccess(List<Statement> tail, List<Statement> core, bool outsideTry, bool unprotected,
            out Expression[] args)
        {
            args = [];
            if (tail.Count < 2 || !BuilderCall(tail[^1], "SetResult", out args)
                || info.Kind == BuilderKind.TaskGeneric && args.Length != 1
                || info.Kind is BuilderKind.Task or BuilderKind.Void && args.Length != 0
                || args.Length > 1) return completionFailure ?? "completion:no-setresult";
            var terminal = tail.FindLastIndex(s => Store(s) is { } a && Field(a.Left, info.State));
            if (terminal < 0) return "completion:result-state:absent";
            if (!MachineField(Store(tail[terminal])!.Left, info.State)) return "completion:result-state:binding";
            if (!StateStore(tail[terminal], -2)) return "completion:result-state:value";
            if (outsideTry && terminal != 0) return "completion:result-state:prefix";

            var copies = tail.GetRange(terminal + 1, tail.Count - terminal - 2);
            if (args is [var value])
            {
                var types = Arguments(info.BuilderType);
                if (info.Kind == BuilderKind.Custom)
                {
                    var taskTypes = Arguments(factory.ReturnType);
                    if (types.Length == 0) types = taskTypes;
                    else if (taskTypes is [var taskResult] && !SameType(types[0], taskResult))
                        return "completion:result-flow:factory";
                }
                if (types is not [var expected]) return "completion:partial";

                // Walk backwards from the actual SetResult argument. Every
                // intervening store must feed the next read without conversion.
                // Keep the copies in the output so definite assignment, hoisted
                // storage and stack lifetimes are checked by RewriteLocals.
                for (var i = copies.Count - 1; i >= 0; --i)
                {
                    var copy = copies[i];
                    if (!ResultSlot(value, expected)) return "completion:result-flow:destination";
                    if (copy is VariableDeclarationStatement { Modifiers: Modifiers.None, Variables.Count: 1 } d
                        && d.Variables.Single() is { Initializer: { } init } v && Id(value, v.Name))
                        value = init;
                    else if (Store(copy) is { } a && ResultSlot(a.Left, expected) && SameSlot(a.Left, value))
                        value = a.Right;
                    else return "completion:result-flow:intervening";
                }
                if (copies.Count != 0 || outsideTry || unprotected || DeclaredType(value) is not null)
                {
                    if (!ResultSlot(value, expected) && FactoryProof.Initializer(value, expected) is null)
                        return copies.Count == 0 ? "completion:partial" : "completion:result-flow:source";
                    // Names alone cannot connect a store to a later read of
                    // a different IL local or a foreign same-named field.
                    if (value is IdentifierExpression source && LocalIdentity(source)
                        && body.Descendants.OfType<IdentifierExpression>().Any(i => i.Identifier == source.Identifier && !LocalIdentity(i)))
                        return "completion:result-flow:binding";
                }
                else if (!MatchesResolved(value, expected)) return "completion:partial";
            }
            else if (copies.Count != 0) return "completion:result-flow:void";
            if (!outsideTry) core.RemoveRange(terminal, core.Count - terminal);
            core.AddRange(copies);
            if (copies.Count != 0) completionVariants.Add("result-copy");
            if (resultShape == "direct")
                resultShape = copies.Count != 0 ? "copy" : completionVariants.Contains("terminal-constant") ? "constant" : "direct";
            return null;

            bool SameSlot(Expression left, Expression right) =>
                left is IdentifierExpression l && right is IdentifierExpression r && LocalIdentity(l)
                    && LocalIdentity(r) && l.Identifier == r.Identifier
                || info.HoistedLocals.Keys.Any(name => Field(left, name) && Field(right, name));
        }
    }
}
