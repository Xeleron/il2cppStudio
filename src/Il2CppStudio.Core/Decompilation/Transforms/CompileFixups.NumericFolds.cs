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
    private static void FoldDoubleUnaryMinus(SyntaxTree tree)
    {
        foreach (var u in AstWalk.Collect<UnaryOperatorExpression>(tree, static e => e.Operator == UnaryOperatorType.Minus))
        {
            if (u.Parent is null) continue;
            var rawInner = UnwrapParens(u.Expression);
            if (rawInner is PrimitiveExpression pe)
            {
                Expression? folded = pe.Value switch
                {
                    sbyte v when v < 0 && v != sbyte.MinValue => new PrimitiveExpression(-v),
                    short v when v < 0 && v != short.MinValue => new PrimitiveExpression(-v),
                    int v when v < 0 && v != int.MinValue => new PrimitiveExpression(-v),
                    long v when v < 0 && v != long.MinValue => new PrimitiveExpression(-v),
                    float v when v < 0f => new PrimitiveExpression(-v),
                    double v when v < 0d => new PrimitiveExpression(-v),
                    _ => null,
                };
                if (folded is not null)
                {
                    u.ReplaceWith(folded);
                    continue;
                }
                if (u.Expression is not ParenthesizedExpression && pe.Value is int.MinValue or long.MinValue)
                    u.Expression = new ParenthesizedExpression(u.Expression.Detach());
            }
            else if (rawInner is UnaryOperatorExpression { Operator: UnaryOperatorType.Minus } innerMinus)
            {
                if (UnwrapParens(innerMinus.Expression) is PrimitiveExpression innerPe)
                    u.ReplaceWith(innerPe.Detach());
                else if (u.Expression is not ParenthesizedExpression)
                    u.Expression = new ParenthesizedExpression(innerMinus.Detach());
            }
        }
    }

    private static void FixDoubleToFloatAndThisAddress(SyntaxTree tree, in TreeFlags flags)
    {
        static bool CoerceDoubleLiteralToFloat(Expression expr, out Expression replacement)
        {
            if (expr is PrimitiveExpression { Value: double d })
            {
                replacement = new PrimitiveExpression((float)d);
                return true;
            }
            if (expr is UnaryOperatorExpression { Operator: UnaryOperatorType.Minus, Expression: PrimitiveExpression { Value: double dn } })
            {
                replacement = new UnaryOperatorExpression(UnaryOperatorType.Minus, new PrimitiveExpression((float)dn));
                return true;
            }
            replacement = null!;
            return false;
        }

        var floatLocalNames = new HashSet<string>(StringComparer.Ordinal);
        foreach (var vds in AstWalk.Collect<VariableDeclarationStatement>(tree))
        {
            if (vds.Type is not PrimitiveType { Keyword: "float" }) continue;
            foreach (var v in vds.Variables)
            {
                floatLocalNames.Add(v.Name);
                if (v.Initializer is not null && CoerceDoubleLiteralToFloat(v.Initializer, out var rep))
                    v.Initializer = rep;
            }
        }

        foreach (var assign in AstWalk.Collect<AssignmentExpression>(tree))
        {
            if (assign.Operator != AssignmentOperatorType.Assign || assign.Right is null) continue;
            var isFloatTarget = assign.Left.Annotation<ResolveResult>()?.Type.IsKnownType(KnownTypeCode.Single) == true
                || (assign.Left is IdentifierExpression id && floatLocalNames.Contains(id.Identifier));
            if (isFloatTarget && CoerceDoubleLiteralToFloat(assign.Right, out var rep))
                assign.Right = rep;
        }

        if (!flags.HasPointerSyntax) return;
        foreach (var u in AstWalk.Collect<UnaryOperatorExpression>(tree, static x => x.Operator == UnaryOperatorType.AddressOf))
        {
            if (u.Parent is null || UnwrapParens(u.Expression) is not ThisReferenceExpression) continue;
            var enclosingTd = u.GetParent<TypeDeclaration>();
            if (enclosingTd is { ClassType: ClassType.Struct }) continue;

            AstNode cur = u;
            while (cur.Parent is ParenthesizedExpression pe) cur = pe;
            if (cur.Parent is CastExpression { Type: ComposedType { PointerRank: 1 } ptrType } cast)
            {
                AstNode afterCast = cast;
                while (afterCast.Parent is ParenthesizedExpression pe2) afterCast = pe2;
                if (afterCast.Parent is UnaryOperatorExpression { Operator: UnaryOperatorType.Dereference } deref
                    && deref.Parent is not DirectionExpression
                    && !(deref.Parent is AssignmentExpression ae && ae.Left == deref))
                {
                    deref.ReplaceWith(new InvocationExpression(
                        NativeIntrinsicsAst.ReinterpretReference(ptrType.BaseType.Clone()),
                        new ThisReferenceExpression()));
                    continue;
                }
            }

            u.ReplaceWith(new InvocationExpression(
                NativeIntrinsicsAst.ReinterpretReference(new SimpleType("nint")),
                new ThisReferenceExpression()));
        }
    }

    private static void FoldReinterpretFloatLocals(SyntaxTree tree)
    {
        foreach (var method in AstWalk.Collect<MethodDeclaration>(tree, static m => m.Body is not null))
        {
            var decls = new Dictionary<string, (VariableDeclarationStatement Stmt, VariableInitializer Init, bool IsDouble)>(StringComparer.Ordinal);
            foreach (var vds in AstWalk.Collect<VariableDeclarationStatement>(method.Body))
            {
                if (vds.Variables.Count != 1) continue;
                var v = vds.Variables.Single();
                var kw = (vds.Type as PrimitiveType)?.Keyword;
                if (kw is "int" or "long")
                    decls[v.Name] = (vds, v, kw == "long");
            }
            if (decls.Count == 0) continue;

            var writes = new Dictionary<string, List<(AssignmentExpression Assign, long Bits)>>(StringComparer.Ordinal);
            var reads = new Dictionary<string, List<(InvocationExpression Call, bool IsDouble)>>(StringComparer.Ordinal);
            var invalid = new HashSet<string>(StringComparer.Ordinal);

            foreach (var id in AstWalk.Collect<IdentifierExpression>(method.Body))
            {
                if (id.TypeArguments.Count > 0 || !decls.ContainsKey(id.Identifier)) continue;
                var name = id.Identifier;
                if (invalid.Contains(name)) continue;

                if (id.Parent is AssignmentExpression ae && ae.Left == id && ae.Operator == AssignmentOperatorType.Assign
                    && TryEvalConstInt(ae.Right, out var bits))
                {
                    (writes.TryGetValue(name, out var wl) ? wl : writes[name] = []).Add((ae, bits));
                    continue;
                }
                if (id.Parent is InvocationExpression inv && inv.Arguments.Count == 1 && inv.Arguments.Single() == id
                    && inv.Target is MemberReferenceExpression { MemberName: "Reinterpret" } mr
                    && mr.Target.ToString().EndsWith("NativeIntrinsics", StringComparison.Ordinal))
                {
                    var ta = mr.TypeArguments.FirstOrDefault();
                    if (IsSingleAstType(ta) || IsDoubleAstType(ta))
                    {
                        (reads.TryGetValue(name, out var rl) ? rl : reads[name] = []).Add((inv, IsDoubleAstType(ta)));
                        continue;
                    }
                }
                invalid.Add(name);
            }

            foreach (var (name, (stmt, init, _)) in decls)
            {
                var rlist = reads.GetValueOrDefault(name);
                var wlist = writes.GetValueOrDefault(name);
                if (rlist is null || rlist.Count == 0 || wlist is null || wlist.Count == 0) continue;
                var toDouble = rlist[0].IsDouble;
                if (rlist.Any(r => r.IsDouble != toDouble)) continue;
                if (init.Initializer is not (null or DefaultValueExpression or PrimitiveExpression { Value: 0 or 0L }))
                    continue;

                if (!invalid.Contains(name))
                {
                    var newType = new PrimitiveType(toDouble ? "double" : "float");
                    stmt.Type = newType;
                    if (init.Initializer is DefaultValueExpression dve)
                        dve.Type = newType.Clone();
                    else if (init.Initializer is PrimitiveExpression pe)
                        pe.ReplaceWith(new PrimitiveExpression(toDouble ? 0.0 : 0.0f));

                    foreach (var (ae, bits) in wlist)
                        ae.Right = toDouble
                            ? new PrimitiveExpression(BitConverter.Int64BitsToDouble(bits))
                            : new PrimitiveExpression(BitConverter.Int32BitsToSingle(unchecked((int)bits)));
                    foreach (var (call, _) in rlist)
                        call.ReplaceWith(new IdentifierExpression(name));
                    continue;
                }

                // When the compiler reuses the local later (e.g. num3 = transforms.Length; after the switch in UiManager.Start),
                // promote only the prefix before the first non-const write if all reads in that prefix are Reinterpret calls.
                var order = new Dictionary<AstNode, int>();
                var seq = 0;
                AstWalk.ForEachNode(method.Body, n => order[n] = seq++);
                var lastReadPos = rlist.Max(r => order.GetValueOrDefault(r.Call, -1));
                var allRefs = AstWalk.Collect<IdentifierExpression>(method.Body, id => id.Identifier == name && id.TypeArguments.Count == 0);
                var cutoff = allRefs
                    .Where(id => id.Parent is AssignmentExpression a && a.Left == id && !wlist.Any(w => w.Assign == a))
                    .Select(id => order.GetValueOrDefault(id, int.MaxValue))
                    .DefaultIfEmpty(int.MaxValue)
                    .Min();
                if (cutoff <= lastReadPos) continue;
                if (allRefs.Any(id => order.GetValueOrDefault(id, int.MaxValue) < cutoff
                    && !(id.Parent is AssignmentExpression a && a.Left == id && wlist.Any(w => w.Assign == a))
                    && !(id.Parent is InvocationExpression inv && rlist.Any(r => r.Call == inv))))
                    continue;

                var preWrites = wlist.Where(w => order.GetValueOrDefault(w.Assign, int.MaxValue) < cutoff).ToList();
                if (preWrites.Count == 0) continue;
                var usedNames = decls.Keys.ToHashSet(StringComparer.Ordinal);
                var freshName = name + "Float";
                while (!usedNames.Add(freshName)) freshName += "_";
                var freshType = new PrimitiveType(toDouble ? "double" : "float");
                var freshDecl = new VariableDeclarationStatement(freshType, freshName, new DefaultValueExpression(freshType.Clone()));
                if (stmt.Parent is BlockStatement parentBlock) parentBlock.Statements.InsertBefore(stmt, freshDecl);
                foreach (var (ae, bits) in preWrites)
                {
                    ae.Left = new IdentifierExpression(freshName);
                    ae.Right = toDouble
                        ? new PrimitiveExpression(BitConverter.Int64BitsToDouble(bits))
                        : new PrimitiveExpression(BitConverter.Int32BitsToSingle(unchecked((int)bits)));
                }
                foreach (var (call, _) in rlist)
                    call.ReplaceWith(new IdentifierExpression(freshName));
            }
        }
    }

    /// <summary>
    /// A cast between two value types neither of which converts to the other (<c>(MobModelParameter)genericValue</c>,
    /// <c>(int)keyValuePair</c>) is a reinterpretation of the same bytes. Numeric conversions are real conversions and
    /// are left alone.
    /// </summary>
    /// <summary>
    /// <c>Math.Round(intExpr, ...)</c>: an integer literal, cast, or local makes the call ambiguous between the
    /// <c>decimal</c> and <c>double</c> overloads (CS0121), because the lift omitted the widening conversion to
    /// <c>double</c>. Cast integer first-arguments explicitly to <c>double</c>.
    /// </summary>
    private static void DisambiguateMathRound(SyntaxTree tree)
    {
        foreach (var inv in AstWalk.Collect<InvocationExpression>(tree))
        {
            if (inv.Arguments.Count is < 1 or > 3) continue;
            if (inv.Target is not MemberReferenceExpression { MemberName: "Round" or "Ceiling" or "Floor" } rounding) continue;
            if (rounding.MemberName is "Ceiling" or "Floor" && inv.Arguments.Count != 1) continue;
            var callee = UnwrapParens(rounding.Target);
            if (callee is not (IdentifierExpression { Identifier: "Math" }
                or MemberReferenceExpression { MemberName: "Math" }
                or TypeReferenceExpression { Type: SimpleType { Identifier: "Math" } or MemberType { MemberName: "Math" } })) continue;
            if (inv.Arguments.Count == 3
                && UnwrapParens(inv.Arguments.ElementAt(2)) is not MemberReferenceExpression { MemberName: "AwayFromZero" or "ToEven" or "ToZero" or "ToNegativeInfinity" or "ToPositiveInfinity" }) continue;
            var operand = UnwrapParens(inv.Arguments.ElementAt(0));
            if (!IsAmbiguousIntegerOperand(operand)) continue;
            operand.ReplaceWith(new CastExpression(new PrimitiveType("double"), (Expression)operand.Clone()));
        }

        static bool IsAmbiguousIntegerOperand(Expression operand) => operand switch
        {
            PrimitiveExpression { Value: sbyte or byte or short or ushort or int or uint or long or ulong } => true,
            DefaultValueExpression { Type: var t } => IsIntegerAstType(t),
            CastExpression { Type: var t } => IsIntegerAstType(t),
            IdentifierExpression { Identifier: var id } => FindDeclaredType(operand, id) is { } dt && IsIntegerAstType(dt),
            InvocationExpression { Target: IdentifierExpression { Identifier: "Asm" or "CallNative" } } => true,
            InvocationExpression { Target: MemberReferenceExpression { MemberName: "Asm" or "CallNative" } } => true,
            InvocationExpression { Target: MemberReferenceExpression { MemberName: "Reinterpret", TypeArguments.Count: 1 } re } => IsIntegerAstType(re.TypeArguments.First()),
            _ => false,
        };

        static bool IsIntegerAstType(AstType? type) => type switch
        {
            PrimitiveType { Keyword: "sbyte" or "byte" or "short" or "ushort" or "int" or "uint" or "long" or "ulong" } => true,
            SimpleType { Identifier: "SByte" or "Byte" or "Int16" or "UInt16" or "Int32" or "UInt32" or "Int64" or "UInt64" } => true,
            MemberType { MemberName: "SByte" or "Byte" or "Int16" or "UInt16" or "Int32" or "UInt32" or "Int64" or "UInt64" } => true,
            _ => false,
        };

        static AstType? FindDeclaredType(AstNode origin, string name)
        {
            for (AstNode? n = origin; n is not null; n = n.Parent)
            {
                switch (n)
                {
                    case BlockStatement b:
                        foreach (var vds in b.Statements.OfType<VariableDeclarationStatement>())
                            if (vds.Variables.Any(v => v.Name == name))
                                return vds.Type;
                        break;
                    case MethodDeclaration m:
                        foreach (var p in m.Parameters)
                            if (p.Name == name) return p.Type;
                        return null;
                    case ConstructorDeclaration c:
                        foreach (var p in c.Parameters)
                            if (p.Name == name) return p.Type;
                        return null;
                    case OperatorDeclaration o:
                        foreach (var p in o.Parameters)
                            if (p.Name == name) return p.Type;
                        return null;
                    case Accessor a when a.Slot == PropertyDeclaration.SetterSlot && name == "value":
                        return (a.Parent as PropertyDeclaration)?.ReturnType;
                }
            }
            return null;
        }
    }

    /// <summary>
    /// Unity's IL2CPP <c>System.RuntimeTypeHandle</c> declares a private <c>value</c> field (even in Unity 7 CoreCLR),
    /// whereas pristine .NET 10 <c>System.Private.CoreLib</c> uses <c>m_type</c>. Rewriting field stores/reads on
    /// <c>RuntimeTypeHandle.value</c> to <c>RuntimeTypeHandle.FromIntPtr</c>/<c>ToIntPtr</c> compiles against both
    /// Mono <c>mscorlib</c> and CoreCLR <c>System.Private.CoreLib</c> cleanly.
    /// </summary>
    private static void RewriteRuntimeTypeHandleValueField(SyntaxTree tree)
    {
        foreach (var mr in AstWalk.Collect<MemberReferenceExpression>(tree))
        {
            if (mr.Parent is null || mr.MemberName != "value") continue;
            var recv = UnwrapParens(mr.Target);
            if (!IsRuntimeTypeHandleExpr(mr, recv)) continue;

            if (mr.Parent is AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: var lhs, Right: var rhs } assign
                && ReferenceEquals(UnwrapParens(lhs), mr))
            {
                var rthRef = new TypeReferenceExpression(new MemberType(new MemberType(new SimpleType("global"), "System") { IsDoubleColon = true }, "RuntimeTypeHandle"));
                var fromIntPtr = new InvocationExpression(new MemberReferenceExpression(rthRef, "FromIntPtr"), rhs.Detach());
                assign.ReplaceWith(new AssignmentExpression(recv.Detach(), fromIntPtr));
            }
            else if (mr.Parent is not DirectionExpression)
            {
                var rthRef = new TypeReferenceExpression(new MemberType(new MemberType(new SimpleType("global"), "System") { IsDoubleColon = true }, "RuntimeTypeHandle"));
                mr.ReplaceWith(new InvocationExpression(new MemberReferenceExpression(rthRef, "ToIntPtr"), recv.Detach()));
            }
        }

        static bool IsRuntimeTypeHandleExpr(AstNode context, Expression recv)
        {
            var resolved = recv.Annotation<ResolveResult>()?.Type ?? recv.Annotation<LocalResolveResult>()?.Type;
            if (resolved is not null && resolved.Kind != TypeKind.Unknown)
                return resolved.FullName == "System.RuntimeTypeHandle";
            if (recv is not IdentifierExpression id) return false;
            for (AstNode? n = context; n is not null; n = n.Parent)
            {
                switch (n)
                {
                    case BlockStatement b:
                        foreach (var vds in b.Statements.OfType<VariableDeclarationStatement>())
                            if (vds.Variables.Any(v => v.Name == id.Identifier))
                                return IsRthAstType(vds.Type);
                        break;
                    case MethodDeclaration m:
                        foreach (var p in m.Parameters)
                            if (p.Name == id.Identifier) return IsRthAstType(p.Type);
                        return false;
                    case ConstructorDeclaration c:
                        foreach (var p in c.Parameters)
                            if (p.Name == id.Identifier) return IsRthAstType(p.Type);
                        return false;
                }
            }
            return false;
        }

        static bool IsRthAstType(AstType t) =>
            t is SimpleType { Identifier: "RuntimeTypeHandle" } or MemberType { MemberName: "RuntimeTypeHandle" };
    }

    /// <summary>
    /// Evaluates constant integer arithmetic under C#'s compile-time overflow rules and wraps expressions that throw
    /// <see cref="OverflowException"/> in <c>unchecked(...)</c> (preventing CS0220).
    /// </summary>
    private static void WrapConstantOverflowInUnchecked(SyntaxTree tree)
    {
        foreach (var bin in AstWalk.Collect<BinaryOperatorExpression>(tree))
        {
            if (bin.Parent is null || IsInsideExplicitCheckedContext(bin)) continue;
            if (bin.Operator is not (BinaryOperatorType.Add or BinaryOperatorType.Subtract or BinaryOperatorType.Multiply
                or BinaryOperatorType.Divide or BinaryOperatorType.Modulus or BinaryOperatorType.ShiftLeft or BinaryOperatorType.ShiftRight))
                continue;
            if (TryEvalCheckedConst(bin, out _, out var overflowed) && overflowed)
                bin.ReplaceWith(new UncheckedExpression((Expression)bin.Clone()));
        }

        foreach (var un in AstWalk.Collect<UnaryOperatorExpression>(tree))
        {
            if (un.Parent is null || IsInsideExplicitCheckedContext(un)) continue;
            if (un.Operator != UnaryOperatorType.Minus) continue;
            if (TryEvalCheckedConst(un, out _, out var overflowed) && overflowed)
                un.ReplaceWith(new UncheckedExpression((Expression)un.Clone()));
        }

        foreach (var cast in AstWalk.Collect<CastExpression>(tree))
        {
            if (cast.Parent is null || IsInsideExplicitCheckedContext(cast)) continue;
            if (cast.Type is not (SimpleType or MemberType)) continue;
            if (TryEvalCheckedConst(cast.Expression, out var cval, out var overflowed)
                && (overflowed
                    || (cval is long lv && (lv < int.MinValue || lv > int.MaxValue))
                    || (cval is ulong uv && uv > uint.MaxValue)))
            {
                cast.ReplaceWith(new UncheckedExpression((Expression)cast.Clone()));
            }
        }

        static bool IsInsideExplicitCheckedContext(AstNode node)
        {
            for (var p = node.Parent; p is not null; p = p.Parent)
                if (p is UncheckedExpression or CheckedExpression or UncheckedStatement or CheckedStatement)
                    return true;
            return false;
        }

        static bool TryEvalCheckedConst(Expression expr, out object? value, out bool overflowed)
        {
            value = null;
            overflowed = false;
            expr = UnwrapParens(expr);
            switch (expr)
            {
                case PrimitiveExpression { Value: int or uint or long or ulong } pe:
                    value = pe.Value;
                    return true;
                case UnaryOperatorExpression { Operator: UnaryOperatorType.Minus } ue:
                {
                    if (!TryEvalCheckedConst(ue.Expression, out var inner, out overflowed)) return false;
                    if (overflowed) return true;
                    try
                    {
                        checked
                        {
                            value = inner switch
                            {
                                int i => -i,
                                long l => -l,
                                uint u => -(long)u,
                                _ => null,
                            };
                        }
                        return value is not null;
                    }
                    catch (OverflowException) { overflowed = true; return true; }
                }
                case UnaryOperatorExpression { Operator: UnaryOperatorType.Plus } ue:
                    return TryEvalCheckedConst(ue.Expression, out value, out overflowed);
                case BinaryOperatorExpression be:
                {
                    if (!TryEvalCheckedConst(be.Left, out var l, out var lo)
                        || !TryEvalCheckedConst(be.Right, out var r, out var ro))
                        return false;
                    if (lo || ro) { overflowed = true; return true; }
                    if (l is long || r is long)
                    {
                        if (l is ulong || r is ulong) return false;
                        long lv = Convert.ToInt64(l), rv = Convert.ToInt64(r);
                        try
                        {
                            checked
                            {
                                value = be.Operator switch
                                {
                                    BinaryOperatorType.Add => lv + rv,
                                    BinaryOperatorType.Subtract => lv - rv,
                                    BinaryOperatorType.Multiply => lv * rv,
                                    BinaryOperatorType.Divide => rv == 0 ? throw new OverflowException() : lv / rv,
                                    BinaryOperatorType.Modulus => rv == 0 ? throw new OverflowException() : lv % rv,
                                    BinaryOperatorType.ShiftLeft => lv << (int)rv,
                                    BinaryOperatorType.ShiftRight => lv >> (int)rv,
                                    _ => throw new NotSupportedException(),
                                };
                            }
                            return true;
                        }
                        catch (OverflowException) { overflowed = true; return true; }
                        catch (NotSupportedException) { return false; }
                    }
                    if (l is int li && r is int ri)
                    {
                        try
                        {
                            checked
                            {
                                value = be.Operator switch
                                {
                                    BinaryOperatorType.Add => li + ri,
                                    BinaryOperatorType.Subtract => li - ri,
                                    BinaryOperatorType.Multiply => li * ri,
                                    BinaryOperatorType.Divide => ri == 0 ? throw new OverflowException() : li / ri,
                                    BinaryOperatorType.Modulus => ri == 0 ? throw new OverflowException() : li % ri,
                                    BinaryOperatorType.ShiftLeft => li << ri,
                                    BinaryOperatorType.ShiftRight => li >> ri,
                                    _ => throw new NotSupportedException(),
                                };
                            }
                            return true;
                        }
                        catch (OverflowException) { overflowed = true; return true; }
                        catch (NotSupportedException) { return false; }
                    }
                    return false;
                }
                default:
                    return false;
            }
        }
    }

}
