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
    /// <summary>A numeric cast of a <c>KeyValuePair</c> value has no source form: the lift projected
    /// the pair's first field, so retarget the cast onto its <c>Key</c>.</summary>
    private static void RetargetKeyValuePairCasts(SyntaxTree tree)
    {
        foreach (var cast in AstWalk.Collect<CastExpression>(tree))
        {
            var targetName = cast.Type switch
            {
                PrimitiveType { Keyword: var kw } => kw,
                SimpleType { Identifier: var sn } => sn,
                _ => null,
            };
            if (targetName is not ("sbyte" or "byte" or "short" or "ushort" or "int" or "uint" or "long" or "ulong"
                or "char" or "float" or "double" or "decimal"
                or "SByte" or "Byte" or "Int16" or "UInt16" or "Int32" or "UInt32" or "Int64" or "UInt64"
                or "Char" or "Single" or "Double" or "Decimal"))
                continue;
            var inner = UnwrapParens(cast.Expression);
            var isPair = inner.Annotation<ResolveResult>()?.Type?.GetDefinition()
                is { Namespace: "System.Collections.Generic", Name: "KeyValuePair`2" };
            if (!isPair && inner is IdentifierExpression idExpr)
            {
                var root = cast.Ancestors.FirstOrDefault(a => a is MethodDeclaration or ConstructorDeclaration or Accessor);
                isPair = root?.Descendants.OfType<VariableDeclarationStatement>()
                    .Any(d => d.Variables.Any(v => v.Name == idExpr.Identifier)
                        && d.Type.ToString().Contains("KeyValuePair<")) == true;
            }
            if (!isPair) continue;
            cast.Expression = new MemberReferenceExpression(inner.Detach(), "Key");
        }
    }

    /// <summary>Case labels materialized wider than the governing switch type (long labels on an
    /// integral switch with no implicit conversion) are spelled in the governing type when they fit;
    /// a long-governed switch whose variable was declared narrower widens the declaration instead.</summary>
    private static void SpellSwitchLabelsInGoverningType(SyntaxTree tree)
    {
        foreach (var sw in AstWalk.Collect<SwitchStatement>(tree))
        {
            var governing = UnwrapParens(sw.Expression).Annotation<ResolveResult>()?.Type;
            var hasLongLabel = sw.SwitchSections.SelectMany(s => s.CaseLabels)
                .Any(l => l.Expression is PrimitiveExpression { Value: long });
            if (governing?.FullName == "System.Int64" && hasLongLabel
                && UnwrapParens(sw.Expression) is IdentifierExpression governingId)
            {
                var root = sw.Ancestors.FirstOrDefault(a => a is MethodDeclaration or ConstructorDeclaration or Accessor);
                var decl = root?.Descendants.OfType<VariableDeclarationStatement>()
                    .FirstOrDefault(d => d.Type is PrimitiveType { Keyword: "int" or "short" or "ushort" or "byte" or "sbyte" }
                        && d.Variables.Any(v => v.Name == governingId.Identifier));
                if (decl is not null) decl.Type = new PrimitiveType("long");
                continue;
            }
            if (governing?.FullName is not ("System.Int32" or "System.Int16" or "System.UInt16" or "System.Byte" or "System.SByte"))
                continue;
            foreach (var sec in sw.SwitchSections)
                foreach (var label in sec.CaseLabels)
                    if (label.Expression is PrimitiveExpression { Value: long lv } && lv is >= int.MinValue and <= int.MaxValue)
                        label.Expression = new PrimitiveExpression((int)lv);
        }
    }

    private static void StripImmutableKeyValuePairFieldStores(SyntaxTree tree)
    {
        foreach (var es in AstWalk.Collect<ExpressionStatement>(tree))
        {
            if (es.Parent is null
                || es.Expression is not AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: MemberReferenceExpression lhs })
                continue;

            var hitImmutableKvpValue = false;
            for (var cur = UnwrapParens(lhs.Target); cur is MemberReferenceExpression mr; cur = UnwrapParens(mr.Target))
            {
                if (mr.MemberName != "Value") continue;
                if (mr.Annotation<MemberResolveResult>()?.Member is IProperty { DeclaringTypeDefinition.Name: "KeyValuePair", ReturnType.IsReferenceType: false }
                    || (mr.Target is IdentifierExpression tid && IsKeyValuePairLocal(mr, tid.Identifier)))
                {
                    hitImmutableKvpValue = true;
                    break;
                }
            }
            if (hitImmutableKvpValue) es.Remove();
        }

        static bool IsKeyValuePairLocal(AstNode origin, string name)
        {
            for (AstNode? n = origin; n is not null; n = n.Parent)
            {
                if (n is BlockStatement b)
                {
                    foreach (var vds in b.Statements.OfType<VariableDeclarationStatement>())
                        if (vds.Variables.Any(v => v.Name == name))
                            return vds.Type is SimpleType { Identifier: "KeyValuePair" }
                                or MemberType { MemberName: "KeyValuePair" };
                }
            }
            return false;
        }
    }

    private static bool IsZeroIntLiteral(Expression e) =>
        UnwrapParens(e) is PrimitiveExpression { Value: 0 or 0L or 0u or 0UL };

    // `0[i]` / `0.member`: the receiver register was erased to a zero literal. The
    // zero stays as the operand of a visible reinterpretation to the receiver type
    // the annotations prove; a fabricated null array or a reference to address zero
    // would present invented storage as recovered code. When no receiver type is
    // proven for a member access, the zero receiver stays exactly as written.
    private static void RepairZeroIndexersAndMembers(SyntaxTree tree)
    {
        var typeBuilder = new TypeSystemAstBuilder { AlwaysUseGlobal = true };
        foreach (var idx in AstWalk.Collect<IndexerExpression>(tree))
        {
            if (idx.Parent is null || !IsZeroIntLiteral(idx.Target)) continue;
            IType? elemType = idx.Annotation<ResolveResult>()?.Type;
            if (elemType is null || elemType.Kind == TypeKind.Unknown)
            {
                if (idx.Parent is CastExpression ce && ce.Expression == idx)
                    elemType = ce.Type.Annotation<TypeResolveResult>()?.Type;
                else if (idx.Parent is InvocationExpression inv && inv.Arguments.Count == 1 && inv.Arguments.First() == idx
                    && inv.Annotation<InvocationResolveResult>()?.Member is IMethod { Parameters.Count: 1 } pm)
                    elemType = pm.Parameters[0].Type;
            }
            AstType elemAst = elemType is not null && elemType.Kind != TypeKind.Unknown
                ? typeBuilder.ConvertType(elemType)
                : new PrimitiveType("object");
            var arrType = new ComposedType { BaseType = elemAst };
            arrType.ArraySpecifiers.Add(new ArraySpecifier());
            idx.Target = NativeIntrinsicsAst.Reinterpret(arrType, idx.Target.Detach());
        }

        foreach (var mr in AstWalk.Collect<MemberReferenceExpression>(tree))
        {
            if (mr.Parent is null || !IsZeroIntLiteral(mr.Target)) continue;
            var member = mr.Annotation<MemberResolveResult>()?.Member ?? mr.GetSymbol() as IMember;
            if (member is null || member.IsStatic || member.DeclaringType is not { Kind: not TypeKind.Unknown } declType) continue;
            mr.Target = NativeIntrinsicsAst.Reinterpret(typeBuilder.ConvertType(declType), mr.Target.Detach());
        }
    }

    private static void PromoteMixedVectorBinaryOperands(SyntaxTree tree)
    {
        foreach (var bin in AstWalk.Collect<BinaryOperatorExpression>(tree))
        {
            if (bin.Parent is null || bin.Operator is not (BinaryOperatorType.Add or BinaryOperatorType.Subtract)) continue;
            var lt = VectorKindOf(bin.Left);
            var rt = VectorKindOf(bin.Right);
            if (lt is null || rt is null || lt == rt) continue;
            if (lt == "Vector2" && rt == "Vector3")
            {
                var v3Type = new MemberType(new MemberType(new SimpleType("global"), "UnityEngine") { IsDoubleColon = true }, "Vector3");
                var left = bin.Left.Detach();
                if (left is BinaryOperatorExpression or UnaryOperatorExpression or ConditionalExpression or AssignmentExpression)
                    left = new ParenthesizedExpression(left);
                bin.Left = new CastExpression(v3Type, left);
            }
            else if (lt == "Vector3" && rt == "Vector2")
            {
                var v3Type = new MemberType(new MemberType(new SimpleType("global"), "UnityEngine") { IsDoubleColon = true }, "Vector3");
                var right = bin.Right.Detach();
                if (right is BinaryOperatorExpression or UnaryOperatorExpression or ConditionalExpression or AssignmentExpression)
                    right = new ParenthesizedExpression(right);
                bin.Right = new CastExpression(v3Type, right);
            }
        }

        static string? VectorKindOf(Expression expr)
        {
            var e = UnwrapParens(expr);
            var t = e.Annotation<ResolveResult>()?.Type ?? e.Annotation<LocalResolveResult>()?.Type;
            if (t is not null)
            {
                if (t.FullName == "UnityEngine.Vector2") return "Vector2";
                if (t.FullName == "UnityEngine.Vector3") return "Vector3";
            }
            switch (e)
            {
                case InvocationExpression { Target: MemberReferenceExpression { MemberName: "Reinterpret" or "AsRef", TypeArguments.Count: 1 } mr }:
                    return VectorKindOfAstType(mr.TypeArguments.First());
                case CastExpression ce:
                    return VectorKindOfAstType(ce.Type);
                case ObjectCreateExpression oce:
                    return VectorKindOfAstType(oce.Type);
                case IdentifierExpression id:
                    for (AstNode? n = e.Parent; n is not null; n = n.Parent)
                    {
                        if (n is BlockStatement b)
                        {
                            foreach (var vds in b.Statements.OfType<VariableDeclarationStatement>())
                                if (vds.Variables.Any(v => v.Name == id.Identifier))
                                    return VectorKindOfAstType(vds.Type);
                        }
                        else if (n is MethodDeclaration m)
                        {
                            var p = m.Parameters.FirstOrDefault(p => p.Name == id.Identifier);
                            return p is null ? null : VectorKindOfAstType(p.Type);
                        }
                        else if (n is ConstructorDeclaration c)
                        {
                            var p = c.Parameters.FirstOrDefault(p => p.Name == id.Identifier);
                            return p is null ? null : VectorKindOfAstType(p.Type);
                        }
                    }
                    break;
            }
            return null;
        }

        static string? VectorKindOfAstType(AstType? t) => t switch
        {
            SimpleType { Identifier: "Vector2" } or MemberType { MemberName: "Vector2" } => "Vector2",
            SimpleType { Identifier: "Vector3" } or MemberType { MemberName: "Vector3" } => "Vector3",
            _ => null,
        };
    }

    private static void RepairConstrainedGenericObjectArgs(SyntaxTree tree, ICompilation? compilation)
    {
        static bool IsObjectTypeAst(AstType t) =>
            t is PrimitiveType { Keyword: "object" } || t.ToString() is "object" or "System.Object" or "global::System.Object";

        static bool IsKnownValueTypeExpr(Expression expr)
        {
            var e = UnwrapParens(expr);
            var t = e.Annotation<ResolveResult>()?.Type ?? e.Annotation<LocalResolveResult>()?.Type;
            if (t is not null && t.Kind != TypeKind.Unknown)
                return t.IsReferenceType == false;
            if (e is PrimitiveExpression { Value: not (null or string) }) return true;
            if (e is not IdentifierExpression id) return false;
            for (AstNode? n = e.Parent; n is not null; n = n.Parent)
            {
                if (n is BlockStatement b)
                {
                    foreach (var vds in b.Statements.OfType<VariableDeclarationStatement>())
                        if (vds.Variables.Any(v => v.Name == id.Identifier))
                            return vds.Type is PrimitiveType { Keyword: not ("object" or "string") };
                }
                else if (n is MethodDeclaration m)
                {
                    var p = m.Parameters.FirstOrDefault(p => p.Name == id.Identifier);
                    if (p is not null)
                        return p.Type is PrimitiveType { Keyword: not ("object" or "string") };
                    return false;
                }
                else if (n is ConstructorDeclaration c)
                {
                    var p = c.Parameters.FirstOrDefault(p => p.Name == id.Identifier);
                    if (p is not null)
                        return p.Type is PrimitiveType { Keyword: not ("object" or "string") };
                    return false;
                }
            }
            return false;
        }

        var enclosingNs = "";
        var nsSeen = false;
        var usings = new List<UsingDeclaration>();
        var invocations = new List<InvocationExpression>();
        AstWalk.ForEachNode(tree, n =>
        {
            if (!nsSeen && n is NamespaceDeclaration ns)
            {
                nsSeen = true;
                enclosingNs = ns.Name ?? "";
            }
            else if (compilation is not null && n is UsingDeclaration u) usings.Add(u);
            else if (n is InvocationExpression inv) invocations.Add(inv);
        });

        var typeBuilder = new TypeSystemAstBuilder { AlwaysUseGlobal = true };
        foreach (var inv in invocations)
        {
            if (inv.Parent is null || inv.Arguments.Count == 0) continue;
            var mr = inv.Target as MemberReferenceExpression;
            var idTarget = inv.Target as IdentifierExpression;
            var typeArgs = mr?.TypeArguments ?? idTarget?.TypeArguments;
            if (typeArgs is null) continue;

            var resolved = (inv.Annotation<InvocationResolveResult>()?.Member
                ?? inv.Target.Annotation<MemberResolveResult>()?.Member
                ?? inv.Target.GetSymbol()) as IMethod;
            if (resolved is null && mr is not null)
                resolved = ResolveMethodFallback(inv, compilation, enclosingNs, usings);
            if (resolved is null && idTarget is not null && compilation is not null
                && inv.GetParent<TypeDeclaration>()?.GetSymbol() is ITypeDefinition enclosingDef)
            {
                foreach (var bt in enclosingDef.GetAllBaseTypes())
                {
                    resolved = bt.GetMethods(m => m.Name == idTarget.Identifier
                        && m.TypeParameters.Count == idTarget.TypeArguments.Count
                        && m.Parameters.Count >= inv.Arguments.Count).FirstOrDefault();
                    if (resolved is not null) break;
                }
            }
            if (resolved is null) continue;
            var def = resolved.MemberDefinition as IMethod ?? resolved;
            if (def.TypeParameters.Count == 0 || def.Parameters.Count < inv.Arguments.Count) continue;

            var hasExplicitNonObjectTypeArg = typeArgs.Count > 0 && typeArgs.All(ta => !IsObjectTypeAst(ta));
            if (hasExplicitNonObjectTypeArg)
            {
                // e.g. Instantiate<NotebookScript>((object)num) or Instantiate<Sub>(Reinterpret<UnityEngine.Object>(x))
                var argList = inv.Arguments.ToList();
                for (var i = 0; i < argList.Count; i++)
                {
                    if (def.Parameters[i].Type is not ITypeParameter tp || tp.Index >= typeArgs.Count) continue;
                    var rawArg = argList[i];
                    var unwrapped = UnwrapParens(rawArg);
                    var taAst = typeArgs.ElementAt(tp.Index);
                    var taType = taAst.Annotation<TypeResolveResult>()?.Type;
                    if (unwrapped is CastExpression { Type: PrimitiveType { Keyword: "object" } } objCast)
                    {
                        var inner = UnwrapParens(objCast.Expression);
                        if (taType is not null && taType.IsReferenceType != true) continue;
                        if (IsKnownValueTypeExpr(inner))
                            rawArg.ReplaceWith(NativeIntrinsicsAst.Reinterpret(taAst.Clone(), inner.Detach()));
                        else
                            rawArg.ReplaceWith(e => new CastExpression(taAst.Clone(), (Expression)e));
                    }
                    else if (unwrapped is InvocationExpression { Arguments.Count: 1, Target: MemberReferenceExpression { MemberName: "Reinterpret", TypeArguments.Count: 1 } reintMr })
                    {
                        var reintTa = reintMr.TypeArguments.First();
                        var reintStr = reintTa.ToString();
                        var taStr = taAst.ToString();
                        if (reintStr == taStr) continue;
                        var reintType = reintTa.Annotation<TypeResolveResult>()?.Type;
                        if (IsObjectTypeAst(reintTa)
                            || (reintType is not null && taType is not null && IsStrictDerivedType(taType, reintType))
                            || reintStr.EndsWith("UnityEngine.Object", StringComparison.Ordinal)
                            || reintStr == "Object")
                        {
                            reintMr.TypeArguments.ReplaceWith([taAst.Clone()]);
                        }
                    }
                }
                continue;
            }

            // No explicit non-object type argument: check constrained reference-type params receiving object/Reinterpret<object>.
            var args = inv.Arguments.ToList();
            for (var i = 0; i < args.Count; i++)
            {
                if (def.Parameters[i].Type is not ITypeParameter tp) continue;
                var constraint = tp.EffectiveBaseClass;
                if (constraint is null || constraint.IsKnownType(KnownTypeCode.Object) || constraint.IsReferenceType != true)
                    continue;
                var constraintAst = typeBuilder.ConvertType(constraint);
                var rawArg = args[i];
                var unwrapped = UnwrapParens(rawArg);
                if (unwrapped is InvocationExpression { Arguments.Count: 1, Target: MemberReferenceExpression { MemberName: "Reinterpret", TypeArguments.Count: 1 } reintMr }
                    && IsObjectTypeAst(reintMr.TypeArguments.First()))
                {
                    reintMr.TypeArguments.ReplaceWith([constraintAst.Clone()]);
                }
                else if (unwrapped is CastExpression { Type: PrimitiveType { Keyword: "object" } } objCast)
                {
                    var inner = UnwrapParens(objCast.Expression);
                    if (IsKnownValueTypeExpr(inner))
                        rawArg.ReplaceWith(NativeIntrinsicsAst.Reinterpret(constraintAst.Clone(), inner.Detach()));
                    else
                        rawArg.ReplaceWith(e => new CastExpression(constraintAst.Clone(), (Expression)e));
                }
                else
                {
                    var argType = unwrapped.Annotation<ResolveResult>()?.Type ?? unwrapped.Annotation<LocalResolveResult>()?.Type;
                    if (argType is not null && argType.IsKnownType(KnownTypeCode.Object))
                        rawArg.ReplaceWith(e => new CastExpression(constraintAst.Clone(), (Expression)e));
                }
                if (typeArgs.Count > tp.Index && IsObjectTypeAst(typeArgs.ElementAt(tp.Index)))
                    typeArgs.ElementAt(tp.Index).ReplaceWith(constraintAst.Clone());
            }
        }
    }

    private static void CastFloatLiteralsAssignedToIntegrals(SyntaxTree tree)
    {
        foreach (var assign in AstWalk.Collect<AssignmentExpression>(tree))
        {
            if (assign.Parent is null || assign.Operator != AssignmentOperatorType.Assign) continue;
            var rhs = UnwrapParens(assign.Right);
            if (rhs is not PrimitiveExpression { Value: float or double } fpLit) continue;
            var targetKw = IntegralKeywordOf(assign.Left);
            if (targetKw is null) continue;
            var isZero = fpLit.Value is float fv ? fv == 0f : fpLit.Value is double dv && dv == 0d;
            if (isZero)
            {
                assign.Right = targetKw switch
                {
                    "long" => new PrimitiveExpression(0L),
                    "ulong" => new PrimitiveExpression(0UL),
                    "uint" => new PrimitiveExpression(0u),
                    _ => new PrimitiveExpression(0),
                };
            }
            else
            {
                assign.Right = new CastExpression(new PrimitiveType(targetKw), fpLit.Detach());
            }
        }

        static string? IntegralKeywordOf(Expression lhs)
        {
            lhs = UnwrapParens(lhs);
            var t = lhs.Annotation<ResolveResult>()?.Type ?? lhs.Annotation<LocalResolveResult>()?.Type;
            if (t is not null)
            {
                var kw = t.GetDefinition()?.KnownTypeCode switch
                {
                    KnownTypeCode.Int32 => "int",
                    KnownTypeCode.UInt32 => "uint",
                    KnownTypeCode.Int64 => "long",
                    KnownTypeCode.UInt64 => "ulong",
                    KnownTypeCode.Int16 => "short",
                    KnownTypeCode.UInt16 => "ushort",
                    KnownTypeCode.Byte => "byte",
                    KnownTypeCode.SByte => "sbyte",
                    _ => null,
                };
                if (kw is not null) return kw;
            }
            if (lhs is not IdentifierExpression id) return null;
            for (AstNode? n = lhs.Parent; n is not null; n = n.Parent)
            {
                if (n is BlockStatement b)
                    foreach (var vds in b.Statements.OfType<VariableDeclarationStatement>())
                        if (vds.Variables.Any(v => v.Name == id.Identifier) && vds.Type is PrimitiveType pt
                            && pt.Keyword is "int" or "uint" or "long" or "ulong" or "short" or "ushort" or "byte" or "sbyte")
                            return pt.Keyword;
                if (n is MethodDeclaration m)
                    return m.Parameters.FirstOrDefault(p => p.Name == id.Identifier)?.Type is PrimitiveType mp
                        && mp.Keyword is "int" or "uint" or "long" or "ulong" or "short" or "ushort" or "byte" or "sbyte" ? mp.Keyword : null;
            }
            return null;
        }
    }

}
