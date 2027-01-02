using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Decompilation.Transforms.Casts;
using Il2CppStudio.Core.Decompilation.Transforms.ErasedArguments;
using Il2CppStudio.Core.Decompilation.Transforms.ExplicitInterfaces;
using Il2CppStudio.Core.Decompilation.Transforms.Iterators;
using Il2CppStudio.Core.Decompilation.Transforms.Reinterprets;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Workspace;
using CallInstruction = ICSharpCode.Decompiler.IL.CallInstruction;
using static Il2CppStudio.Core.Decompilation.Transforms.ErasedArguments.ErasedArgumentWitnesses;

namespace Il2CppStudio.Core.Decompilation.Transforms;

public static partial class CompileFixups
{
    /// <summary>
    /// <c>default(ref T).field</c> is not C#: a default value cannot be a ref-typed receiver and the
    /// resulting member access is neither readable nor an assignable variable. The ref-typed default
    /// is the zero struct value with a reference slot; materialize that struct in a local before the
    /// enclosing statement and take the member on the local, which stays assignable for ref/out uses.
    /// </summary>
    internal static void RepairDefaultRefValueTargets(SyntaxTree tree)
    {
        var defaults = new List<DefaultValueExpression>();
        AstWalk.Collect(tree, static (DefaultValueExpression d) =>
            d.Type is ComposedType { HasRefSpecifier: true, BaseType: not null }
            && d.Parent is MemberReferenceExpression mr && ReferenceEquals(mr.Target, d), defaults);
        if (defaults.Count == 0) return;
        var used = new HashSet<string>(StringComparer.Ordinal);
        AstWalk.ForEachNode(tree, n =>
        {
            if (n is IdentifierExpression id) used.Add(id.Identifier);
            else if (n is VariableInitializer vi) used.Add(vi.Name);
        });
        var seq = 0;
        foreach (var d in defaults)
        {
            if (d.Parent is not MemberReferenceExpression member || d.Type is not ComposedType { BaseType: var baseType })
                continue;
            var statement = FindOwnScopeStatement(d, out _);
            while (statement is not null && statement.Parent is not (BlockStatement or SwitchSection))
                statement = statement.Parent as Statement;
            if (statement is null) continue;
            string name;
            do { name = "__defaultRef" + ++seq; } while (!used.Add(name));
            var decl = new VariableDeclarationStatement(baseType.Clone(), name,
                new DefaultValueExpression(baseType.Clone()));
            if (statement.Parent is BlockStatement block)
                block.Statements.InsertBefore(statement, decl);
            else if (statement.Parent is SwitchSection section)
                section.Statements.InsertBefore(statement, decl);
            else
                continue;
            member.Target = new IdentifierExpression(name);
        }
    }

    /// <summary>A <c>Reinterpret&lt;object&gt;(x)</c> wrapper over a provably typed value is
    /// exactly the box/upcast the original call performed; spelling it as a cast removes
    /// an intrinsic token without changing semantics. Unknown-provenance inners (native
    /// escapes, calls) keep the wrapper — their bits may be a reference, not a box.</summary>
    private static void DropProvenObjectReinterpretWrappers(SyntaxTree tree)
    {
        foreach (var call in AstWalk.Collect<InvocationExpression>(tree))
        {
            if (call.Parent is null) continue;
            if (call.Parent is DirectionExpression { FieldDirection: FieldDirection.Ref or FieldDirection.Out }) continue;
            if (call.Target is not MemberReferenceExpression { MemberName: "Reinterpret", TypeArguments.Count: 1 } mr
                || call.Arguments.Count != 1) continue;
            var typeArg = mr.TypeArguments.First();
            if (typeArg is not PrimitiveType { Keyword: "object" } && typeArg.ToString() != "System.Object") continue;
            var inner = call.Arguments.Single();
            if (UnwrapParens(inner) is not (IdentifierExpression or MemberReferenceExpression or CastExpression or ParenthesizedExpression)) continue;
            var innerType = inner.Annotation<ResolveResult>()?.Type
                ?? inner.Annotation<LocalResolveResult>()?.Type
                ?? (inner.Annotation<MemberResolveResult>()?.Member as IField)?.ReturnType
                ?? (inner.Annotation<MemberResolveResult>()?.Member as IProperty)?.ReturnType
                ?? (UnwrapParens(inner) as MemberReferenceExpression)?.GetSymbol() switch
                {
                    IField f => f.ReturnType,
                    IProperty p => p.ReturnType,
                    _ => null,
                };
            if (innerType is null || innerType.Kind is TypeKind.Pointer or TypeKind.Unknown) continue;
            if (innerType.IsKnownType(KnownTypeCode.Object)) continue;
            if (UnwrapParens(inner) is CastExpression { Type: PrimitiveType { Keyword: "object" } } already)
            {
                call.ReplaceWith(already.Detach());
                continue;
            }
            call.ReplaceWith(new CastExpression(new PrimitiveType("object"), inner.Detach()));
        }
    }

    private static void RewriteMemberCalls(SyntaxTree tree, ICompilation? compilation, Func<IMember, bool>? visibleInReference)
    {
        foreach (var call in AstWalk.Collect<InvocationExpression>(tree))
        {
            if (call.Parent is null) continue;
            // A member-name substring cannot justify deleting a call or
            // inventing its result. Unspellable statement targets are handled
            // with their operands by PurgeDiscardsAndDeadStatements.
            if (TryRewriteIntrinsicCall(call)) continue;
            if (call.Target is not MemberReferenceExpression target) continue;
            var args = call.Arguments.ToList();
            if (target.MemberName == "get_Item" && args.Count >= 1 && call.Annotation<InvocationResolveResult>()?.Member is IMethod { IsAccessor: true })
            {
                Expression rep = new IndexerExpression(target.Target.Detach(), args.Select(a => a.Detach()));
                if (call.Annotation<ResolveResult>() is { } rr) rep.AddAnnotation(rr);
                call.ReplaceWith(rep);
            }
            else if (target.MemberName == "set_Item" && args.Count >= 2 && call.Annotation<InvocationResolveResult>()?.Member is IMethod { IsAccessor: true })
                call.ReplaceWith(new AssignmentExpression(new IndexerExpression(target.Target.Detach(), args.Take(args.Count - 1).Select(a => a.Detach())), args[^1].Detach()));
            else if (target.MemberName.StartsWith("get_", StringComparison.Ordinal) && args.Count == 0 && IsAccessor(call))
            {
                Expression rep = new MemberReferenceExpression(AccessorTarget(call, target), target.MemberName[4..]);
                if (call.Annotation<ResolveResult>() is { } rr) rep.AddAnnotation(rr);
                call.ReplaceWith(rep);
            }
            else if (target.MemberName.StartsWith("set_", StringComparison.Ordinal) && args.Count == 1 && IsAccessor(call))
                call.ReplaceWith(new AssignmentExpression(new MemberReferenceExpression(AccessorTarget(call, target), target.MemberName[4..]), args[0].Detach()));
            else if (target.MemberName.StartsWith("add_", StringComparison.Ordinal) && args.Count == 1 && IsAccessor(call))
                call.ReplaceWith(new AssignmentExpression(new MemberReferenceExpression(AccessorTarget(call, target), target.MemberName[4..]), AssignmentOperatorType.Add, args[0].Detach()));
            else if (target.MemberName.StartsWith("remove_", StringComparison.Ordinal) && args.Count == 1 && IsAccessor(call))
                call.ReplaceWith(new AssignmentExpression(new MemberReferenceExpression(AccessorTarget(call, target), target.MemberName[7..]), AssignmentOperatorType.Subtract, args[0].Detach()));
            else if (target.MemberName is ".ctor" or "_ctor" && call.Parent is ExpressionStatement s)
                RewriteCtorStatement(call, target, args, s);
            else if (target.MemberName is ".cctor" or "_cctor" && call.Parent is ExpressionStatement sCctor)
            {
                CountCtorReceiver("cctor-removed", call);
                sCctor.Remove();
            }
            else if (target.MemberName == "CreateString")
                call.ReplaceWith(new ObjectCreateExpression(new PrimitiveType("string"), args.Select(a => a.Detach())));
            else if (target.MemberName == "GetTextContainerLocalCorners" && args.Count == 0 && call.Parent is ExpressionStatement)
                target.MemberName = "ForceMeshUpdate";
            // A member named like a string-hash computation is not rewritten to GetHashCode:
            // the algorithms differ and the managed hash is randomized per process, so the
            // original call stays visible unless identity and algorithm are both proven.
            else if (target.MemberName == "AsPointer" && args.Count == 1 && IsUnsafeTarget(target.Target))
                ReinterpretFixups.RewriteUnsafePointerCall(call, target.Target, args[0], compilation, visibleInReference);
            else if (target.MemberName == "As" && target.TypeArguments.Count == 2 && args.Count == 1
                && IsUnsafeTarget(target.Target)
                && args[0] is DirectionExpression { Expression: var asInner }
                && asInner.Annotation<InlinedCallReconstructor.OutlinedReference>() is null
                && UnwrapParens(asInner) is not (IdentifierExpression or MemberReferenceExpression or IndexerExpression or PointerReferenceExpression or UnaryOperatorExpression { Operator: UnaryOperatorType.Dereference }))
            {
                call.ReplaceWith(new InvocationExpression(
                    NativeIntrinsicsAst.ReinterpretReference(target.TypeArguments.Last().Clone()),
                    asInner.Detach()));
            }
            else if (target.MemberName == "Reinterpret" && args.Count == 1 && target.TypeArguments.Count == 1)
            {
                var tArg = target.TypeArguments.First();
                if (tArg is ComposedType { PointerRank: > 0 } ptrT)
                {
                    call.ReplaceWith(new CastExpression(ptrT.Clone(), new InvocationExpression(
                        NativeIntrinsicsAst.ReinterpretReferenceOn(target.Target.Detach(), new SimpleType("nint")),
                        args[0].Detach())));
                }
                else if (IsSingleAstType(tArg) && TryEvalConstInt(args[0], out var floatBits))
                {
                    var f = BitConverter.Int32BitsToSingle(unchecked((int)floatBits));
                    if (!float.IsNaN(f) && !float.IsInfinity(f))
                        call.ReplaceWith(new PrimitiveExpression(f));
                }
                else if (IsDoubleAstType(tArg) && TryEvalConstInt(args[0], out var doubleBits))
                {
                    var d = BitConverter.Int64BitsToDouble(doubleBits);
                    if (!double.IsNaN(d) && !double.IsInfinity(d))
                        call.ReplaceWith(new PrimitiveExpression(d));
                }
            }
            else if (target.MemberName == "Write" && args.Count == 2 && IsUnsafeTarget(target.Target))
            {
                if (args[0] is UnaryOperatorExpression { Operator: UnaryOperatorType.AddressOf, Expression: var lhs })
                {
                    if (args[1] is NullReferenceExpression && call.Parent is ExpressionStatement s0) s0.Remove();
                    else call.ReplaceWith(new AssignmentExpression(lhs.Detach(), args[1].Detach()));
                }
                else if (call.Parent is ExpressionStatement s1)
                {
                    if (args[1] is InvocationExpression or ObjectCreateExpression) s1.Expression = args[1].Detach();
                    else s1.Remove();
                }
                else call.ReplaceWith(args[1].Detach());
            }
            else if (target.MemberName == "CopyBlockUnaligned" && args.Count == 3 && IsUnsafeTarget(target.Target)
                && call.Parent is ExpressionStatement copyEs && IsZeroByteCount(args[2], copyEs))
            {
                copyEs.Remove();
            }
            else if (target.MemberName == "CallNative" && args.Any(a => a is NamedArgumentExpression))
            {
                var ordered = args.Select((a, idx) => (a, key: CallNativeOrder(a, idx))).OrderBy(x => x.key)
                    .Select(x => x.a is NamedArgumentExpression na ? na.Expression.Detach() : x.a.Detach()).ToList();
                call.Arguments.Clear();
                foreach (var a in ordered) call.Arguments.Add(a);
            }
        }
    }

    private static void MergeEulerRotationDefault(List<ExpressionStatement> candidates)
    {
        foreach (var es in candidates)
        {
            if (es.Parent is null || es.Expression is not InvocationExpression { Target: MemberReferenceExpression { MemberName: "Euler", Target: TypeReferenceExpression or IdentifierExpression { Identifier: "Quaternion" } } } euler)
                continue;
            if (es.NextSibling is ExpressionStatement { Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: MemberReferenceExpression { MemberName: "rotation" } rotLhs, Right: DefaultValueExpression } } nextRot)
            {
                nextRot.Expression = new AssignmentExpression(rotLhs.Detach(), euler.Detach());
                es.Remove();
            }
        }
    }

    private static int CallNativeOrder(Expression a, int idx) => a is NamedArgumentExpression na
        ? na.Name switch { "native" => 0, "arg1" => 1, "arg2" => 2, "arg3" => 3, "arg4" => 4, _ => 10 + idx }
        : idx;

    private static bool TryCreateINumberBaseLiteralFromExplicitName(Expression targetExpr, string memberName, bool isOne, out Expression literal)
    {
        literal = null!;
        if (targetExpr is TypeReferenceExpression tre)
        {
            var tAst = tre.Type;
            literal = CreateTypedNumericLiteral(tAst, (tAst as PrimitiveType)?.Keyword ?? DottedName(tAst), isOne);
            return true;
        }
        var lt = memberName.IndexOf('<');
        var gt = lt >= 0 ? memberName.LastIndexOf('>') : -1;
        if (lt >= 0 && gt > lt)
        {
            var inner = memberName[(lt + 1)..gt].Trim();
            literal = CreateTypedNumericLiteral(new SimpleType(inner), inner, isOne);
            return true;
        }
        return false;
    }

    private static bool TryCreateINumberBaseLiteral(AstType castType, bool isOne, out Expression literal)
    {
        literal = null!;
        static bool MatchesINumberBase(string? name) =>
            name is not null
            && (name == "INumberBase"
                || name.EndsWith(".INumberBase", StringComparison.Ordinal)
                || name.EndsWith("::INumberBase", StringComparison.Ordinal));

        if (castType is SimpleType { Identifier: { } rawId, TypeArguments.Count: 0 }
            && rawId.Contains("INumberBase<", StringComparison.Ordinal))
        {
            var lt = rawId.IndexOf('<');
            var gt = lt >= 0 ? rawId.LastIndexOf('>') : -1;
            if (lt >= 0 && gt > lt)
            {
                var inner = rawId[(lt + 1)..gt].Trim();
                literal = CreateTypedNumericLiteral(new SimpleType(inner), inner, isOne);
                return true;
            }
        }

        AstType? elem = castType switch
        {
            SimpleType { Identifier: var id, TypeArguments.Count: 1 } st when MatchesINumberBase(id) => st.TypeArguments.First(),
            MemberType { MemberName: var mn, TypeArguments.Count: 1 } mt when MatchesINumberBase(mn) => mt.TypeArguments.First(),
            _ => null,
        };
        if (elem is null) return false;
        var kw = (elem as PrimitiveType)?.Keyword
            ?? (elem as SimpleType)?.Identifier
            ?? (elem as MemberType)?.MemberName;
        literal = CreateTypedNumericLiteral(elem, kw, isOne);
        return true;
    }

    private static Expression CreateTypedNumericLiteral(AstType elem, string? typeName, bool isOne)
    {
        var v = isOne ? 1 : 0;
        var kw = typeName switch
        {
            "long" or "Int64" or "System.Int64" => "long",
            "ulong" or "UInt64" or "System.UInt64" => "ulong",
            "int" or "Int32" or "System.Int32" => "int",
            "uint" or "UInt32" or "System.UInt32" => "uint",
            "float" or "Single" or "System.Single" => "float",
            "double" or "Double" or "System.Double" => "double",
            "decimal" or "Decimal" or "System.Decimal" => "decimal",
            "short" or "Int16" or "System.Int16" => "short",
            "ushort" or "UInt16" or "System.UInt16" => "ushort",
            "byte" or "Byte" or "System.Byte" => "byte",
            "sbyte" or "SByte" or "System.SByte" => "sbyte",
            _ => null,
        };
        return kw switch
        {
            "long" => new PrimitiveExpression((long)v),
            "ulong" => new PrimitiveExpression((ulong)v),
            "int" => new PrimitiveExpression(v),
            "uint" => new PrimitiveExpression((uint)v),
            "float" => new PrimitiveExpression((float)v),
            "double" => new PrimitiveExpression((double)v),
            "decimal" => new PrimitiveExpression((decimal)v),
            "short" or "ushort" or "byte" or "sbyte" => new CastExpression(elem.Clone(), new PrimitiveExpression(v)),
            _ => isOne ? new CastExpression(elem.Clone(), new PrimitiveExpression(1)) : new DefaultValueExpression(elem.Clone()),
        };
    }

    /// <summary>
    /// A call whose zero-valued leading arguments were dropped in lifting prints
    /// with fewer arguments than the resolved method takes, and a named argument
    /// further along proves which overload (and which parameter each surviving
    /// argument belongs to): <c>Load("path", notify: false)</c> against
    /// <c>Load(Handler, string, bool, Type = null)</c> does not bind (CS7036).
    /// Realign the surviving arguments onto the resolved parameters — named
    /// arguments fixed by name, positional arguments only where their type is
    /// compatible — and spell each missing slot as its zero value. The repair
    /// runs only when exactly one alignment exists; ambiguity declines, because
    /// a guessed slot would silently move an argument to another parameter.
    /// </summary>
    internal static void RestoreDroppedZeroArguments(SyntaxTree tree, ICompilation? compilation = null)
    {
        foreach (var call in AstWalk.Collect<InvocationExpression>(tree))
        {
            if (call.Parent is null) continue;
            var resolved = call.Annotation<InvocationResolveResult>()?.Member as IMethod
                ?? call.Target.Annotation<MemberResolveResult>()?.Member as IMethod
                ?? call.Target.GetSymbol() as IMethod;
            var args = call.Arguments.ToList();
            List<IMethod>? printedCandidates = null;
            if (!args.Any(a => a is NamedArgumentExpression)) continue;
            if (resolved is null && call.Target is MemberReferenceExpression printedTarget)
            {
                // The annotation can be lost while the printed receiver still
                // names the declaring type exactly; resolve the overload set
                // from that name and let the unique-alignment proof decide.
                var receiverText = printedTarget.Target switch
                {
                    TypeReferenceExpression typeRef => typeRef.Type.ToString(),
                    IdentifierExpression identifier => identifier.Identifier,
                    MemberReferenceExpression nested => nested.ToString(),
                    _ => null,
                };
                var enclosingNs = call.GetParent<NamespaceDeclaration>()?.FullName ?? "";
                var printedType = receiverText is null
                    ? null
                    : TypeFromPrintedText(receiverText, compilation, enclosingNs);
                if (printedType is null && receiverText is not null && compilation is not null)
                {
                    // Unqualified receiver in another namespace, possibly
                    // several same-named types: gather every same-name
                    // overload across them and let the unique-alignment
                    // proof (named label included) decide; ambiguity declines.
                    var simpleName = receiverText.Split('.').Last();
                    var matches = compilation.Modules
                        .SelectMany(a => a.TypeDefinitions)
                        .Where(t => t.Name == simpleName)
                        .Take(8).ToList();
                    ShapeCounters.Hit($"dropped-zero-args:printed-type:{simpleName}:{matches.Count}");
                    if (matches.Count == 1) printedType = matches[0];
                    else if (matches.Count > 1)
                    {
                        printedCandidates = matches
                            .SelectMany(t => t.GetMethods(m => m.Name == printedTarget.MemberName))
                            .ToList();
                        resolved = printedCandidates.FirstOrDefault();
                    }
                }
                resolved ??= printedType?.GetMethods(m => m.Name == printedTarget.MemberName).FirstOrDefault();
                if (resolved is null && printedType is not null)
                    ShapeCounters.Hit($"dropped-zero-args:printed-type-no-method:{printedType.FullName}");
            }
            if (resolved is null)
            {
                ShapeCounters.Hit("dropped-zero-args:decline=no-method");
                continue;
            }

            // The resolved overload may itself be the mis-binding: a named
            // label that exists only on a wider overload proves that overload
            // is the call target and the zero slots were dropped. Consider
            // every same-name overload on the declaring type, and apply only
            // when exactly one (overload, alignment) pair fits.
            var candidates = printedCandidates is { Count: > 0 }
                ? printedCandidates
                    .DistinctBy(m => m.DeclaringType.FullName + "("
                        + string.Join(",", m.Parameters.Select(p => p.Type.FullName + ":" + p.Name)) + ")")
                    .ToList()
                : resolved.DeclaringType is { } declaring
                ? declaring.GetMethods(m => m.Name == resolved.Name)
                    .DistinctBy(m => string.Join(",", m.Parameters.Select(p => p.Type.FullName + ":" + p.Name)))
                    .ToList()
                : [resolved];
            // If any same-name overload already binds the printed arguments
            // exactly (positional in order, named by label, remaining
            // parameters optional), nothing was dropped: realigning onto a
            // wider overload would invent arguments and silently change
            // which method runs. Decline regardless of other alignments.
            bool ExactlyBinds(IMethod method)
            {
                if (args.Count > method.Parameters.Count) return false;
                if (method.Parameters.Any(p => p.IsParams)) return false;
                var assigned = new bool[method.Parameters.Count];
                var positional = 0;
                foreach (var arg in args)
                {
                    int index;
                    if (arg is NamedArgumentExpression named)
                    {
                        index = method.Parameters.TakeWhile(p => p.Name != named.Name).Count();
                        if (index >= method.Parameters.Count || assigned[index]) return false;
                        if (!ArgumentCompatible(named.Expression, method.Parameters[index].Type))
                            return false;
                    }
                    else
                    {
                        index = positional++;
                        if (index >= method.Parameters.Count || assigned[index]) return false;
                        if (!ArgumentCompatible(arg, method.Parameters[index].Type))
                            return false;
                    }
                    assigned[index] = true;
                }
                return method.Parameters.Where((p, i) => !assigned[i]).All(p => p.IsOptional);
            }
            if (candidates.Any(ExactlyBinds))
            {
                ShapeCounters.Hit("dropped-zero-args:decline=exact-binding-overload");
                continue;
            }
            var solutions = new List<(IMethod Method, int[] Alignment)>();
            foreach (var method in candidates)
            {
                if (args.Count == 0 || args.Count >= method.Parameters.Count) continue;
                if (method.Parameters.Any(p => p.IsParams || p.ReferenceKind != ReferenceKind.None)) continue;
                // The naive positional reading already binds: nothing dropped.
                var naiveOk = true;
                for (var i = 0; i < args.Count && naiveOk; i++)
                {
                    naiveOk = args[i] is NamedArgumentExpression named
                        ? method.Parameters[i].Name == named.Name
                        : ArgumentCompatible(args[i], method.Parameters[i].Type);
                }
                if (naiveOk && method.Parameters.Skip(args.Count).All(p => p.IsOptional))
                    continue;
                var current = new int[args.Count];
                void Search(int argIndex, int paramIndex)
                {
                    if (solutions.Count > 1) return;
                    if (argIndex == args.Count)
                    {
                        var assigned = current.ToHashSet();
                        if (method.Parameters.Where((p, i) => !assigned.Contains(i)).Any(p => !p.IsOptional))
                            solutions.Add((method, [.. current]));
                        return;
                    }
                    for (var p = paramIndex; p < method.Parameters.Count; p++)
                    {
                        if (method.Parameters.Count - p < args.Count - argIndex) break;
                        var ok = args[argIndex] is NamedArgumentExpression named
                            ? method.Parameters[p].Name == named.Name
                                && ArgumentCompatible(named.Expression, method.Parameters[p].Type)
                            : ArgumentCompatible(args[argIndex], method.Parameters[p].Type);
                        if (!ok) continue;
                        current[argIndex] = p;
                        Search(argIndex + 1, p + 1);
                    }
                }
                Search(0, 0);
                if (solutions.Count > 1) break;
            }
            if (solutions.Count != 1)
            {
                ShapeCounters.Hit($"dropped-zero-args:decline=solutions-{solutions.Count}:{resolved.Name}:candidates-{candidates.Count}");
                continue;
            }
            var (chosen, alignment) = solutions[0];
            // A void overload cannot be the target of a call whose value is
            // used; that reading proves the alignment picked the wrong
            // overload even when it is unique.
            if (chosen.ReturnType.IsKnownType(KnownTypeCode.Void)
                && call.Parent is not ExpressionStatement)
            {
                ShapeCounters.Hit("dropped-zero-args:decline=void-used-as-value");
                continue;
            }
            ShapeCounters.Hit("dropped-zero-args:applied");
            var rebuilt = new List<Expression>();
            var nextArg = 0;
            for (var p = 0; p < chosen.Parameters.Count; p++)
            {
                if (nextArg < args.Count && alignment[nextArg] == p)
                {
                    rebuilt.Add(args[nextArg].Detach());
                    nextArg++;
                }
                else if (p < alignment[^1] || !chosen.Parameters[p].IsOptional)
                {
                    rebuilt.Add(ZeroArgument(chosen.Parameters[p].Type));
                }
            }
            call.Arguments.Clear();
            foreach (var arg in rebuilt) call.Arguments.Add(arg);
        }

        static Expression ZeroArgument(IType type)
        {
            var ast = new TypeSystemAstBuilder().ConvertType(type);
            return type.IsReferenceType == true
                ? new CastExpression(ast, new NullReferenceExpression())
                : new DefaultValueExpression(ast);
        }
    }

    private static string UnqualifiedTypeText(string text) =>
        System.Text.RegularExpressions.Regex.Replace(
            text, @"(?:[A-Za-z_][A-Za-z0-9_]*\.)+(?=[A-Z])", "");

    private static AstType? SortedSetPairArgument(AstType? target)
    {
        var (name, args) = target switch
        {
            SimpleType simple => (simple.Identifier, simple.TypeArguments),
            MemberType member => (member.MemberName, member.TypeArguments),
            _ => (null, null),
        };
        if (name != "SortedSet" || args is not { Count: 1 }) return null;
        var pair = args.First();
        var pairName = pair switch
        {
            SimpleType simple => simple.Identifier,
            MemberType member => member.MemberName,
            _ => null,
        };
        var pairArgs = pair switch
        {
            SimpleType simple => simple.TypeArguments.Count,
            MemberType member => member.TypeArguments.Count,
            _ => 0,
        };
        return pairName == "KeyValuePair" && pairArgs == 2 ? pair : null;
    }

    private static bool ArgumentCompatible(Expression arg, IType parameterType)
    {
        var inner = UnwrapParens(arg is NamedArgumentExpression named ? named.Expression : arg);
        if (inner is NullReferenceExpression)
            return parameterType.IsReferenceType == true || NullableType.IsNullable(parameterType);
        if (inner is DefaultValueExpression) return true;
        if (LiteralCompatible(inner, parameterType)) return true;
        var argType = inner.Annotation<ResolveResult>()?.Type
            ?? inner.Annotation<LocalResolveResult>()?.Type;
        if (argType is null) return false;
        if (argType.Equals(parameterType)) return true;
        if (parameterType.IsKnownType(KnownTypeCode.Object) && argType.IsReferenceType == true)
            return true;
        if (argType.GetAllBaseTypes().Any(b => b.Equals(parameterType))) return true;
        // Numeric widening only, never narrowing: a dropped slot must not be
        // inferred from an argument that would need a cast to fit.
        static int IntegralRank(IType type) => type switch
        {
            _ when type.IsKnownType(KnownTypeCode.SByte) || type.IsKnownType(KnownTypeCode.Byte) => 1,
            _ when type.IsKnownType(KnownTypeCode.Int16) || type.IsKnownType(KnownTypeCode.UInt16)
                || type.IsKnownType(KnownTypeCode.Char) => 2,
            _ when type.IsKnownType(KnownTypeCode.Int32) || type.IsKnownType(KnownTypeCode.UInt32) => 3,
            _ when type.IsKnownType(KnownTypeCode.Int64) || type.IsKnownType(KnownTypeCode.UInt64) => 4,
            _ => 0,
        };
        var argRank = IntegralRank(argType);
        return argRank > 0 && IntegralRank(parameterType) > argRank;
    }

    private static bool LiteralCompatible(Expression expr, IType parameterType)
    {
        if (expr is not PrimitiveExpression primitive) return false;
        return primitive.Value switch
        {
            string => parameterType.IsKnownType(KnownTypeCode.String)
                || parameterType.FullName == "System.String",
            bool => parameterType.IsKnownType(KnownTypeCode.Boolean)
                || parameterType.FullName == "System.Boolean",
            char => parameterType.IsKnownType(KnownTypeCode.Char)
                || parameterType.FullName == "System.Char",
            int => parameterType.IsKnownType(KnownTypeCode.Int32)
                || parameterType.IsKnownType(KnownTypeCode.Int64)
                || parameterType.IsKnownType(KnownTypeCode.Double),
            long => parameterType.IsKnownType(KnownTypeCode.Int64),
            uint => parameterType.IsKnownType(KnownTypeCode.UInt32)
                || parameterType.IsKnownType(KnownTypeCode.UInt64),
            ulong => parameterType.IsKnownType(KnownTypeCode.UInt64),
            float => parameterType.IsKnownType(KnownTypeCode.Single)
                || parameterType.IsKnownType(KnownTypeCode.Double),
            double => parameterType.IsKnownType(KnownTypeCode.Double),
            _ => false,
        };
    }

    // Type identity across module instances (reference copy versus runtime
    // copy of the same assembly) is by full name and type arguments, not by
    // object identity of the type-system instances.
    private static bool SameTypeName(IType a, IType b) =>
        a.Equals(b)
        || a.Kind == b.Kind
            && a.FullName == b.FullName
            && a.TypeArguments.Count == b.TypeArguments.Count
            && a.TypeArguments.Zip(b.TypeArguments).All(pair => SameTypeName(pair.First, pair.Second));

    /// <summary>
    /// A merged stack slot prints its receiver as <c>default(Node)</c> even though
    /// the value it held is the one local of that type in the method, and the
    /// called member belongs to a type reachable from the slot type through a
    /// unique field/property chain (<c>node.Item.Value.Enqueue(x)</c>). Restore
    /// that receiver only when the local is unique, the chain is unique at its
    /// shortest length, and every step is a plain field or readable property.
    /// Anything else keeps the default receiver: inventing a receiver would be
    /// a semantic guess, not a repair.
    /// </summary>
    internal static void RestoreDefaultReceiverLocals(SyntaxTree tree, ICompilation? compilation = null)
    {
        foreach (var call in AstWalk.Collect<InvocationExpression>(tree))
        {
            if (call.Parent is null) continue;
            if (call.Target is not MemberReferenceExpression target) continue;
            if (UnwrapParens(target.Target) is not DefaultValueExpression slot) continue;
            var method = call.Annotation<InvocationResolveResult>()?.Member as IMethod
                ?? target.Annotation<MemberResolveResult>()?.Member as IMethod
                ?? target.GetSymbol() as IMethod;
            var declaring = method?.DeclaringType;
            var slotType = slot.Type?.Annotation<TypeResolveResult>()?.Type
                ?? slot.Annotation<ResolveResult>()?.Type
                ?? (slot.Type is not null ? TypeFromPrinted(slot.Type, compilation, "") : null);
            if (slotType is null)
            {
                // Textual fallback for the sorted-set node shape when no type
                // annotation survived: SortedSet<KeyValuePair<K,V>>.Node holds
                // its pair in Item and the pair's payload in Value. The local
                // of exactly the printed slot type is the merged value.
                if (slot.Type is MemberType { MemberName: "Node" } nodeType
                    && SortedSetPairArgument(nodeType.Target) is not null
                    && call.GetParent<MethodDeclaration>()?.Body is { } textualBody)
                {
                    var textualLocals = new List<string>();
                    var reached = false;
                    AstWalk.ForEachNode(textualBody, node =>
                    {
                        if (ReferenceEquals(node, call)) reached = true;
                        if (reached) return;
                        if (node is VariableDeclarationStatement decl
                            && UnqualifiedTypeText(decl.Type.ToString())
                                == UnqualifiedTypeText(slot.Type.ToString()))
                            textualLocals.AddRange(decl.Variables.Select(v => v.Name));
                    });
                    if (textualLocals.Count == 1)
                    {
                        ShapeCounters.Hit("default-receiver:applied-textual");
                        target.Target = new MemberReferenceExpression(
                            new MemberReferenceExpression(
                                new IdentifierExpression(textualLocals[0]), "Item"), "Value");
                        continue;
                    }
                }
                ShapeCounters.Hit("default-receiver:decline=no-type");
                continue;
            }
            if (declaring is not null && (SameTypeName(slotType, declaring)
                || slotType.GetAllBaseTypes().Any(b => SameTypeName(b, declaring))))
                continue;   // default(T).Method(): no chain proves a receiver.

            var chains = new List<List<string>>();
            void Walk(IType type, List<string> path, HashSet<string> seen)
            {
                if (chains.Count > 1) return;
                if (path.Count > 0 && (declaring is not null
                        ? SameTypeName(type, declaring)
                        : type.GetMethods(m => m.Name == target.MemberName
                            && m.Parameters.Count == call.Arguments.Count).Any()))
                {
                    chains.Add([.. path]);
                    return;
                }
                if (path.Count >= 3) return;
                foreach (var member in type.GetMembers())
                {
                    if (member.IsStatic) continue;
                    if (member.Accessibility is not (Accessibility.Public or Accessibility.Internal)) continue;
                    var memberType = member switch
                    {
                        IField field => field.ReturnType,
                        IProperty property when property.CanGet => property.ReturnType,
                        _ => null,
                    };
                    if (memberType is null || memberType.Kind is TypeKind.Pointer or TypeKind.Unknown)
                        continue;
                    if (!seen.Add(member.Name + ":" + memberType.FullName)) continue;
                    path.Add(member.Name);
                    Walk(memberType, path, seen);
                    path.RemoveAt(path.Count - 1);
                    seen.Remove(member.Name + ":" + memberType.FullName);
                    if (chains.Count > 1) return;
                }
            }
            Walk(slotType, [], []);
            if (chains.Count != 1)
            {
                ShapeCounters.Hit($"default-receiver:decline=chains-{chains.Count}");
                continue;
            }

            var owner = call.GetParent<MethodDeclaration>();
            if (owner?.Body is not { } body) continue;
            var locals = new List<string>();
            var reachedCall = false;
            AstWalk.ForEachNode(body, node =>
            {
                if (ReferenceEquals(node, call)) reachedCall = true;
                if (reachedCall) return;
                if (node is not VariableDeclarationStatement decl) return;
                var declType = decl.Type.Annotation<TypeResolveResult>()?.Type;
                var textual = decl.Type.ToString() == slot.Type?.ToString();
                if (declType is null ? !textual : !SameTypeName(declType, slotType)) return;
                locals.AddRange(decl.Variables.Select(v => v.Name));
            });
            if (locals.Count != 1)
            {
                ShapeCounters.Hit($"default-receiver:decline=locals-{locals.Count}");
                continue;
            }
            ShapeCounters.Hit("default-receiver:applied");

            Expression receiver = new IdentifierExpression(locals[0]);
            foreach (var step in chains[0])
                receiver = new MemberReferenceExpression(receiver, step);
            target.Target = receiver;
        }
    }

}
