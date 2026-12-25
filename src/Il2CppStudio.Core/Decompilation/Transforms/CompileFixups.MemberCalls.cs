using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Decompilation.Transforms.Casts;
using Il2CppStudio.Core.Decompilation.Transforms.ErasedArguments;
using Il2CppStudio.Core.Decompilation.Transforms.ExplicitInterfaces;
using Il2CppStudio.Core.Decompilation.Transforms.Iterators;
using Il2CppStudio.Core.Decompilation.Transforms.Reinterprets;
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
            var rawMemberName = (call.Target as MemberReferenceExpression)?.MemberName
                ?? (call.Target as PointerReferenceExpression)?.MemberName;
            if (rawMemberName is not null && rawMemberName.Contains("IStructuralEquatable", StringComparison.Ordinal))
            {
                if (call.Parent is ExpressionStatement es) es.Remove();
                else if (rawMemberName.EndsWith("Equals", StringComparison.Ordinal)) call.ReplaceWith(new PrimitiveExpression(false));
                else call.ReplaceWith(new PrimitiveExpression(0));
                continue;
            }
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
                sCctor.Remove();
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
        static bool MatchesINumberBase(string name) =>
            name == "INumberBase"
            || name.EndsWith(".INumberBase", StringComparison.Ordinal)
            || name.EndsWith("::INumberBase", StringComparison.Ordinal);

        if (castType is SimpleType { Identifier: var rawId, TypeArguments.Count: 0 }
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

}
