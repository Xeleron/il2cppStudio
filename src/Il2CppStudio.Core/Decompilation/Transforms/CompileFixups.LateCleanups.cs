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
    internal static void ApplyLateCleanups(SyntaxTree tree, ICompilation? compilation = null)
    {
        RewriteLateIntrinsics(tree);
        DropZeroByteCopyBlockUnaligned(tree);
        SanitizeInaccessiblePointerAndByRefNodes(tree);
        StripRedundantZeroFieldStores(tree);
        CastFixups.RepairUnboundGenericCasts(tree, compilation);
        CastFixups.RetargetInvalidValueCasts(tree, compilation);
        CastFixups.RepairUnconstrainedTypeParameterNullComparisons(tree);
        CastFixups.RetargetArrayStoreCasts(tree);
        DeclareUndeclaredAssignedLocals(tree);
        LocalTypeNarrowing.RetargetStateMachineInterfaceLocals(tree, compilation);
        LocalTypeNarrowing.RewriteStateMachineBackPointerReads(tree, compilation);
        SpellStructNegationAsUnaryMinus(tree);
        RetargetKeyValuePairCasts(tree);
        SpellSwitchLabelsInGoverningType(tree);
        CastFixups.RetargetDelegateCastLambdaParameters(tree);
        BindingRepair.Apply(tree, compilation);
    }

    private static void SanitizeInaccessiblePointerAndByRefNodes(SyntaxTree tree)
    {
        foreach (var ct in AstWalk.Collect<ComposedType>(tree))
        {
            if (ct.Parent is null || ct.PointerRank == 0) continue;
            var baseStr = ct.BaseType.ToString();
            if (baseStr.StartsWith("global::Interop.", StringComparison.Ordinal)
                || baseStr.StartsWith("Interop.", StringComparison.Ordinal))
            {
                if (ct.Parent is CastExpression ce && ce.Parent is AssignmentExpression)
                    ce.ReplaceWith(new NullReferenceExpression());
                else
                    ct.BaseType = new PrimitiveType("void");
            }
        }
        foreach (var call in AstWalk.Collect<InvocationExpression>(tree))
        {
            if (call.Parent is null || call.Arguments.Count != 1) continue;
            if (call.Target is not MemberReferenceExpression { MemberName: "Reinterpret", TypeArguments.Count: 1 } mr) continue;
            var arg = UnwrapParens(call.Arguments.Single());
            if (arg is CastExpression { Type: PrimitiveType { Keyword: "object" } } objCast)
                arg = UnwrapParens(objCast.Expression);
            var t = arg.Annotation<ResolveResult>()?.Type ?? arg.Annotation<LocalResolveResult>()?.Type;
            var isByRefLike = t?.FullName == "System.ByReference" || t?.Name == "ByReference" || t?.Name == "ByReference`1";
            if (!isByRefLike && arg is MemberReferenceExpression argMr)
            {
                var ft = (argMr.GetSymbol() as IField)?.ReturnType ?? (argMr.GetSymbol() as IProperty)?.ReturnType;
                isByRefLike = ft?.Name is "ByReference" or "ByReference`1";
            }
            // Never fabricate `default(T)` for an assignment-position carrier update the
            // decomposition in ReinterpretFixups declined (unknown layout / non-numeric value):
            // an honest visible reinterpret compiles as residue; a fabricated zero silently
            // destroys the pointer advance. Everywhere else the value is unrecoverable and
            // `default(T)` is the established honest placeholder.
            var inCarrierAssignment = call.Parent is AssignmentExpression { Operator: AssignmentOperatorType.Assign } a
                && a.Right == call
                && (a.Left is IdentifierExpression or MemberReferenceExpression);
            if (isByRefLike && !inCarrierAssignment)
                call.ReplaceWith(new DefaultValueExpression(mr.TypeArguments.First().Clone()));
        }
    }

    private static bool TryRewriteIntrinsicCall(InvocationExpression call)
    {
        if (call.Target is IdentifierExpression { Identifier: "ILSpyHelper_AsRefReadOnly" } && call.Arguments.Count == 1)
        {
            call.ReplaceWith(call.Arguments.Single().Detach());
            return true;
        }
        if (call.Arguments.Count != 0 || call.Target is not MemberReferenceExpression target) return false;
        var name = target.MemberName;
        var isOne = name.EndsWith("One", StringComparison.Ordinal);
        if (name is "get_Zero" or "get_One" or "Zero" or "One"
            && UnwrapParens(target.Target) is CastExpression cast
            && TryCreateINumberBaseLiteral(cast.Type, isOne, out var literal))
        {
            call.ReplaceWith(literal);
            return true;
        }
        if (!name.Contains("INumberBase<", StringComparison.Ordinal)
            || !(name.EndsWith(".get_Zero", StringComparison.Ordinal) || name.EndsWith(".get_One", StringComparison.Ordinal)
                || name.EndsWith(".Zero", StringComparison.Ordinal) || name.EndsWith(".One", StringComparison.Ordinal))
            || !TryCreateINumberBaseLiteralFromExplicitName(target.Target, name, isOne, out var explicitLiteral)) return false;
        call.ReplaceWith(explicitLiteral);
        return true;
    }

    private static void RewriteLateIntrinsics(SyntaxTree tree)
    {
        var invocations = new List<InvocationExpression>();
        var members = new List<MemberReferenceExpression>();
        AstWalk.ForEachNode(tree, node =>
        {
            if (node is InvocationExpression { Arguments.Count: 0 }
                or InvocationExpression { Arguments.Count: 1, Target: IdentifierExpression { Identifier: "ILSpyHelper_AsRefReadOnly" } })
                invocations.Add((InvocationExpression)node);
            else if (node is MemberReferenceExpression { MemberName: "Zero" or "One" } member)
                members.Add(member);
        });
        foreach (var call in invocations)
            if (call.Parent is not null) TryRewriteIntrinsicCall(call);
        foreach (var mr in members)
        {
            if (mr.Parent is null or InvocationExpression) continue;
            if (UnwrapParens(mr.Target) is CastExpression { Type: var numInterfaceType }
                && TryCreateINumberBaseLiteral(numInterfaceType, mr.MemberName == "One", out var numLiteral))
            {
                mr.ReplaceWith(numLiteral);
            }
        }
        FixCanonMemberTypes(tree);
    }

    private static void FixCanonMemberTypes(SyntaxTree tree)
    {
        var memberTypes = new List<MemberType>();
        var simpleTypes = new List<SimpleType>();
        AstWalk.ForEachNode(tree, n =>
        {
            if (n is MemberType mt) memberTypes.Add(mt);
            else if (n is SimpleType st) simpleTypes.Add(st);
        });
        foreach (var mt in memberTypes)
        {
            if (mt.Parent is null || mt.MemberName != "__Canon") continue;
            mt.ReplaceWith(new PrimitiveType("object"));
        }
        foreach (var st in simpleTypes)
        {
            if (st.Parent is null || st.Identifier != "__Canon") continue;
            st.ReplaceWith(st.Slot == Slots.TypeArgument ? ReplacementForTypeArgument(st) : new PrimitiveType("object"));
        }
    }

    private static void DropZeroByteCopyBlockUnaligned(SyntaxTree tree)
    {
        foreach (var call in AstWalk.Collect<InvocationExpression>(tree))
        {
            if (call.Parent is not ExpressionStatement copyEs) continue;
            if (call.Target is not MemberReferenceExpression { MemberName: "CopyBlockUnaligned" } target) continue;
            if (call.Arguments.Count != 3 || !IsUnsafeTarget(target.Target)) continue;
            if (IsZeroByteCount(call.Arguments.ElementAt(2), copyEs))
                copyEs.Remove();
        }
    }

    private static bool IsZeroByteCount(Expression sizeArg, Statement atStmt)
    {
        static Expression UnwrapCasts(Expression e)
        {
            while (true)
            {
                e = UnwrapParens(e);
                if (e is CastExpression ce) { e = ce.Expression; continue; }
                return e;
            }
        }
        static bool IsZeroExpr(Expression e)
        {
            e = UnwrapCasts(e);
            return e switch
            {
                PrimitiveExpression { Value: 0 or 0u or 0L or 0UL or (byte)0 or (sbyte)0 or (short)0 or (ushort)0 } => true,
                BinaryOperatorExpression { Operator: BinaryOperatorType.Multiply } m => IsZeroExpr(m.Left) || IsZeroExpr(m.Right),
                _ => false,
            };
        }
        var unwrapped = UnwrapCasts(sizeArg);
        if (IsZeroExpr(unwrapped)) return true;
        if (unwrapped is not IdentifierExpression id) return false;
        for (var prev = atStmt.PrevSibling; prev is not null; prev = prev.PrevSibling)
        {
            if (prev is VariableDeclarationStatement vds)
            {
                foreach (var v in vds.Variables)
                {
                    if (v.Name == id.Identifier)
                        return v.Initializer is not null && IsZeroExpr(v.Initializer);
                }
            }
            else if (prev is ExpressionStatement { Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: IdentifierExpression lhs } assign }
                && lhs.Identifier == id.Identifier)
            {
                return IsZeroExpr(assign.Right);
            }
        }
        return false;
    }

    private static void CollapseCrossTypeCoroutineFactories(List<VariableDeclarationStatement> candidates)
    {
        foreach (var decl in candidates)
        {
            if (decl.Parent is not BlockStatement block) continue;
            var v = decl.Variables.Single();
            if (v.Initializer is not ObjectCreateExpression { Type: MemberType mt } || ParseStateMachineFactory(mt.MemberName) is not { } factoryName) continue;
            var stmts = block.Statements.ToList();
            var idx = stmts.IndexOf(decl) + 1;
            var setup = new List<Statement>();
            Expression? receiver = null;
            var bad = false;
            while (idx < stmts.Count && stmts[idx] is ExpressionStatement { Expression: AssignmentExpression { Left: MemberReferenceExpression { Target: IdentifierExpression id } m } a }
                && id.Identifier == v.Name)
            {
                if (m.MemberName is "<>1__state" or "__1__state") { }
                else if (m.MemberName is "<>4__this" or "__4__this") receiver = a.Right;
                else { bad = true; break; }
                setup.Add(stmts[idx++]);
            }
            if (bad || receiver is null) continue;
            var uses = new List<IdentifierExpression>();
            AstWalk.Collect<IdentifierExpression>(block, i =>
            {
                if (i.Identifier != v.Name) return false;
                for (AstNode? a = i.Parent; a is not null && a != block; a = a.Parent)
                    if (a == decl || setup.Contains(a)) return false;
                return true;
            }, uses);
            if (uses.Count != 1) continue;
            uses[0].ReplaceWith(new InvocationExpression(new MemberReferenceExpression(receiver.Clone(), factoryName)));
            foreach (var s in setup) s.Remove();
            decl.Remove();
        }
    }

    private static string? ParseStateMachineFactory(string memberName)
    {
        if (memberName.StartsWith('<') && memberName.IndexOf(">d__", StringComparison.Ordinal) is > 1 and var idx1)
            return memberName[1..idx1];
        if (memberName.StartsWith('_') && memberName.IndexOf("_d__", StringComparison.Ordinal) is > 1 and var idx2)
            return memberName[1..idx2];
        return null;
    }

}
