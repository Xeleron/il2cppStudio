using System.Reflection.Metadata.Ecma335;
using System.Reflection.Metadata;
using ICSharpCode.Decompiler.Metadata;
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

        private readonly HashSet<AstNode> nativePlumbing = [];
        private string? completionFailure;

        private bool FailCall(string reason)
        {
            completionFailure = "completion:" + reason;
            return false;
        }

        private bool BuilderReceiver(Expression receiver, bool native)
        {
            bool Root(Expression value) => MachineField(value, info.Builder);
            if (Root(receiver)) return true;
            if (Reinterpret(receiver, info.BuilderType, Root, out _))
            {
                completionVariants.Add("unsafe-as-builder");
                return true;
            }
            if (!native || receiver.GetSymbol() is not IField field
                || !OffsetZeroStorage(info.BuilderType, Root, ref receiver, field.ReturnType)) return false;
            completionVariants.Add("native-interior");
            return true;
        }

        private bool BuilderCall(Statement s, string name, out Expression[] args)
        {
            args = [];
            if (s is not ExpressionStatement { Expression: InvocationExpression
                    { Target: MemberReferenceExpression { TypeArguments.Count: 0 } m } call }) return false;
            var custom = info.Kind == BuilderKind.Custom;
            var native = custom && m.MemberName == "CallNative";
            var receiver = m.Target;
            var methodName = m.MemberName;
            var builder = info.BuilderType.Annotation<TypeResolveResult>()?.Type;
            if (native)
            {
                if (!NativeSlots(call, out var slots) || !NativeOperand(slots[1], out receiver))
                    return FailCall("native-operands");
                var index = Intrinsic(slots[2], "Asm", out _) ? 2 : 3;
                if (MethodToken(slots[index], info.BuilderType) is not { } token)
                    return FailCall(Zero(slots[index]) ? "native-zero-identity" : "native-method");
                methodName = token;
                if (!Zero(slots[4]) || index == 2 && !Zero(slots[3])) return FailCall("native-operands");
                if (index == 3)
                {
                    if (!NativeOperand(slots[2], out var value)) return FailCall("native-argument");
                    args = [value];
                }
            }
            else args = call.Arguments.ToArray();

            var trying = custom && methodName == "Try" + name;
            if (!trying && methodName != name) return native ? FailCall("native-method") : false;
            if (!BuilderReceiver(receiver, native))
                return custom ? FailCall("builder-receiver") : false;

            var count = args.Length;
            var expected = Arguments(info.BuilderType);
            if (custom && expected.Length == 0) expected = Arguments(factory.ReturnType);
            if (custom && name == "SetResult" && (expected.Length > 1 || count != expected.Length))
                return FailCall("result-arity");
            bool Valid(ISymbol? symbol) => symbol is IMethod
                { IsStatic: false, TypeParameters.Count: 0, DeclaringType: { } owner } method
                && method.Name == methodName && method.Parameters.Count == count
                && (trying ? method.ReturnType.IsKnownType(KnownTypeCode.Boolean) : method.ReturnType.Kind == TypeKind.Void)
                && method.Parameters.All(p => p.ReferenceKind == ReferenceKind.None)
                && (name != "SetException" || method.Parameters is [{ Type.FullName: "System.Exception" }])
                && (name != "SetResult" || count == 0 || expected is [var result]
                    && method.Parameters is [var parameter] && TypeMatches(parameter.Type, result))
                && (builder is not null ? builder.Equals(owner) : TypeMatches(owner, info.BuilderType));

            IMethod? bound;
            if (native)
            {
                // The token lacks a signature. If metadata is available, it
                // must identify exactly one compatible overload.
                bound = null;
                if (builder is not null)
                {
                    var candidates = builder.GetMethods(x => x.Name == methodName && x.Parameters.Count == count).Take(2).ToArray();
                    if (candidates is not [var match] || !Valid(match)) return FailCall("native-signature");
                    bound = match;
                }
                // Only these two closed protocol statements may consume native
                // residue. The return operand is checked again in the output.
                nativePlumbing.UnionWith(call.DescendantsAndSelf);
                completionVariants.Add(name == "SetResult" ? "native-result" : "native-exception");
            }
            else
            {
                var invocation = call.GetSymbol();
                var member = m.GetSymbol();
                bound = (invocation ?? member) as IMethod;
                if (invocation is not null && !Valid(invocation) || member is not null && !Valid(member)
                    || custom && bound is null && (trying || receiver is InvocationExpression))
                    return custom ? FailCall("builder-method") : false;
                if (custom && bound is not null) completionVariants.Add("custom-symbol");
            }
            if (trying)
            {
                if (bound is null || !ForwardsTo(bound, name)) return FailCall("try-forwarder");
                completionVariants.Add(name == "SetResult" ? "try-result" : "try-exception");
            }
            return true;
        }

        private static bool TypeMatches(IType type, AstType syntax) =>
            syntax.Annotation<TypeResolveResult>() is { } resolved ? type.Equals(resolved.Type)
                : SameType(new TypeSystemAstBuilder().ConvertType(type), syntax);

        // Recompilation calls SetResult/SetException. An ignored Boolean
        // from TrySet... is equivalent only if the actual builder forwards
        // this and the same argument and unconditionally discards that result.
        private static bool ForwardsTo(IMethod target, string name)
        {
            if (target.DeclaringType is not { Kind: TypeKind.Struct } owner
                || target.ParentModule is not MetadataModule { MetadataFile: PEFile file } module
                || owner.GetMethods(m => m.Name == name && !m.IsStatic && m.TypeParameters.Count == 0
                    && m.Parameters.Count == target.Parameters.Count).Take(2).ToArray() is not [var wrapper]
                || wrapper.ReturnType.Kind != TypeKind.Void || wrapper.MetadataToken.IsNil
                || !wrapper.Parameters.Zip(target.Parameters).All(p => p.First.ReferenceKind == ReferenceKind.None
                    && p.First.Type.Equals(p.Second.Type))) return false;
            var def = file.Metadata.GetMethodDefinition((MethodDefinitionHandle)wrapper.MetadataToken);
            if (def.RelativeVirtualAddress == 0 || (def.ImplAttributes & System.Reflection.MethodImplAttributes.Synchronized) != 0)
                return false;
            var body = file.Reader.GetMethodBody(def.RelativeVirtualAddress);
            if (body.ExceptionRegions.Length != 0) return false;
            var il = body.GetILContent().AsSpan().TrimStart((byte)0);
            // ldarg.0 [ldarg.1] call <token> pop ret
            if (il is not [0x02, ..]) return false;
            il = il[1..];
            if (target.Parameters.Count == 1)
            {
                if (il is not [0x03, ..]) return false;
                il = il[1..];
            }
            if (il is not [0x28, _, _, _, _, 0x26, ..] || il[6..].TrimStart((byte)0) is not [0x2A]) return false;
            var token = System.Buffers.Binary.BinaryPrimitives.ReadInt32LittleEndian(il[1..]);
            return module.ResolveEntity(MetadataTokens.EntityHandle(token), new GenericContext(wrapper.DeclaringTypeDefinition!.TypeParameters, null))
                is IMethod called && called.MemberDefinition.Equals(target.MemberDefinition)
                && called.DeclaringType!.TypeArguments.SequenceEqual(wrapper.DeclaringTypeDefinition.TypeParameters);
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
            {
                // Missing EH metadata cannot establish the behavior of a
                // throwing GetResult. Require a protected, proven handler.
                if (info.Kind == BuilderKind.Custom)
                    return "completion:custom:" + MissingHandler(body, info.Builder, info.BuilderType, info.State,
                        (state, success) => !StateStore(state, -2) ? "contradictory-leg:state-binding"
                            : BuilderCall(success, "SetResult", out _) ? null
                            : "contradictory-leg:" + (completionFailure?["completion:".Length..] ?? "result-call"));
                if (body.Descendants.OfType<InvocationExpression>().Any(c => c.Target is MemberReferenceExpression
                    { MemberName: "SetException" or "TrySetException" })) return "completion:unprotected-setexception";
                return "completion:no-catch";
            }
            InlineExit(all);
            TrimReturn(all);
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

            var guards = all.OfType<TryCatchStatement>().ToArray();
            if (guards.Length == 0)
                return body.Descendants.OfType<CatchClause>().Any() ? "completion:nested-catch" : "completion:no-catch";
            if (guards.Length != 1 || guards[0].CatchClauses.Count > 1) return "completion:multiple-handlers";
            var guard = guards[0];
            if (guard.CatchClauses.Count == 0) return "completion:no-setexception";
            if (!ReadDeclarations(all.TakeWhile(s => s != guard))) return "dispatch";
            var success = all.Skip(all.IndexOf(guard) + 1).ToList();
            var outsideTry = success.Count != 0;
            if (guard.FinallyBlock is { } cleanup && !Cleanup(cleanup))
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
                || result.Length > 1) return completionFailure ?? "completion:no-setresult";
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
            if (failure.FirstOrDefault() is VariableDeclarationStatement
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
                return completionFailure ?? "completion:catch-builder";
            if (ExceptionUse(args[0], name, source)) return null;
            ShapeCounters.Hit("async:completion:declined:exception-identity");
            return "completion:no-setexception";
        }
    }
}
