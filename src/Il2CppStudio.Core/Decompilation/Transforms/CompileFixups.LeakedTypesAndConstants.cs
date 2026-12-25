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
    private static void FixLeakedTypeParameters(SyntaxTree tree)
    {
        var leaked = new List<SimpleType>();
        AstWalk.Collect<SimpleType>(tree, static st =>
            !string.IsNullOrEmpty(st.Identifier) && !(st.Slot == Slots.TypeArgument && string.IsNullOrEmpty(st.Identifier))
            && (st.Identifier[0] == '!' || st.Identifier is "_0" or "_1" or "_2" or "_3" or "__0" or "__1" or "__2" or "__3" or "TKey" or "TValue" or "T" or "__Canon"),
            leaked);
        FixLeakedTypeParametersCore(leaked);
    }

    private static void FixLeakedTypeParametersCore(List<SimpleType> leaked)
    {
        foreach (var st in leaked)
        {
            if (st.Parent is null) continue;
            var rt = st.Annotation<TypeResolveResult>()?.Type;
            if (st.Identifier != "__Canon" && rt is not null && rt.Kind is not (TypeKind.Unknown or TypeKind.TypeParameter)) continue;
            var isDeclared = false;
            for (AstNode? a = st.Parent; a is not null && !isDeclared; a = a.Parent)
            {
                switch (a)
                {
                    case TypeDeclaration td:
                        foreach (var tp in td.TypeParameters) if (tp.Name == st.Identifier) { isDeclared = true; break; }
                        break;
                    case MethodDeclaration md:
                        foreach (var tp in md.TypeParameters) if (tp.Name == st.Identifier) { isDeclared = true; break; }
                        break;
                    case DelegateDeclaration dd:
                        foreach (var tp in dd.TypeParameters) if (tp.Name == st.Identifier) { isDeclared = true; break; }
                        break;
                }
            }
            if (!isDeclared)
                st.ReplaceWith(st.Slot == Slots.TypeArgument ? ReplacementForTypeArgument(st) : new PrimitiveType("object"));
        }
    }

    private static void FixLeakedAndConstantPatterns(SyntaxTree tree)
    {
        var leaked = new List<SimpleType>();
        var arrays = new List<ArrayCreateExpression>();
        var casts = new List<CastExpression>();
        var bins = new List<BinaryOperatorExpression>();
        AstWalk.ForEachNode(tree, n =>
        {
            switch (n)
            {
                case SimpleType st when st.Parent is not null && !string.IsNullOrEmpty(st.Identifier)
                    && (st.Identifier[0] == '!' || st.Identifier is "_0" or "_1" or "_2" or "_3" or "__0" or "__1" or "__2" or "__3" or "TKey" or "TValue" or "T" or "__Canon"):
                    leaked.Add(st);
                    break;
                case ArrayCreateExpression ace when ace.Arguments.Count > 0:
                    arrays.Add(ace);
                    break;
                case CastExpression c when c.Type is PrimitiveType { Keyword: "uint" or "ulong" or "byte" or "ushort" or "int" or "sbyte" or "short" }:
                    casts.Add(c);
                    break;
                case BinaryOperatorExpression b when b.Parent is not (BinaryOperatorExpression or ParenthesizedExpression or CastExpression or UncheckedExpression):
                    bins.Add(b);
                    break;
            }
        });

        FixLeakedTypeParametersCore(leaked);

        foreach (var ace in arrays)
        {
            foreach (var arg in ace.Arguments.ToList())
            {
                if (!HasIdentMemberOrCall(arg) && TryEvalConstInt(arg, out var len) && len < 0)
                    arg.ReplaceWith(new PrimitiveExpression(0));
            }
        }

        for (var i = casts.Count - 1; i >= 0; i--)
        {
            var cast = casts[i];
            if (cast.Parent is null or UncheckedExpression || HasUncheckedAncestor(cast)) continue;
            if (HasIdentMemberOrCall(cast.Expression)) continue;
            var kw = ((PrimitiveType)cast.Type).Keyword;
            if (!AstWalk.HasAny<DefaultValueExpression>(cast.Expression))
            {
                if (TryEvalConstInt(cast.Expression, out var intVal))
                {
                    if (IsIntInTargetRange(kw, intVal)) continue;
                }
                else if (TryEvalConstFloat(cast.Expression, out var dblVal)
                    && double.IsFinite(dblVal)
                    && TryConvertFloatInRange(kw, dblVal, out var folded))
                {
                    if (Unwrap(cast.Expression) is BinaryOperatorExpression or UnaryOperatorExpression)
                        cast.ReplaceWith(new PrimitiveExpression(folded));
                    continue;
                }
            }
            if (HasPrimOrDefault(cast.Expression))
                cast.ReplaceWith(new UncheckedExpression(cast.Clone()));
        }

        for (var i = bins.Count - 1; i >= 0; i--)
        {
            var bin = bins[i];
            if (bin.Parent is null or BinaryOperatorExpression or ParenthesizedExpression or CastExpression or UncheckedExpression) continue;
            if (!HasIdentMemberOrCall(bin) && TryEvalDefaultComparison(bin, out var constBool))
            {
                bin.ReplaceWith(new PrimitiveExpression(constBool));
                continue;
            }
            if (HasUncheckedAncestor(bin)) continue;
            if (!AstWalk.HasAny<DefaultValueExpression>(bin)) continue;
            if (HasIdentMemberOrCall(bin)) continue;
            bin.ReplaceWith(new UncheckedExpression(bin.Clone()));
        }

        foreach (var ifs in AstWalk.Collect<IfElseStatement>(tree, static s => s.Condition is PrimitiveExpression { Value: bool } && s.Parent is BlockStatement))
        {
            if (ifs.Parent is not BlockStatement block || ifs.Condition is not PrimitiveExpression { Value: bool condVal }) continue;
            if (!condVal)
            {
                if (ifs.FalseStatement is null)
                    ifs.Remove();
                else if (ifs.FalseStatement is BlockStatement fb && !fb.Statements.OfType<VariableDeclarationStatement>().Any())
                {
                    foreach (var st in fb.Statements.ToList())
                        block.Statements.InsertBefore(ifs, st.Detach());
                    ifs.Remove();
                }
                else
                {
                    var rep = ifs.FalseStatement.Detach();
                    if (rep is BlockStatement || !rep.Descendants.OfType<VariableDeclarationStatement>().Any())
                        ifs.ReplaceWith(rep);
                }
            }
            else if (ifs.TrueStatement is BlockStatement tb && !tb.Statements.OfType<VariableDeclarationStatement>().Any())
            {
                foreach (var st in tb.Statements.ToList())
                    block.Statements.InsertBefore(ifs, st.Detach());
                ifs.Remove();
            }
        }

        static bool TryEvalDefaultComparison(BinaryOperatorExpression b, out bool result)
        {
            result = false;
            if (b.Operator is not (BinaryOperatorType.Equality or BinaryOperatorType.InEquality
                or BinaryOperatorType.LessThan or BinaryOperatorType.LessThanOrEqual
                or BinaryOperatorType.GreaterThan or BinaryOperatorType.GreaterThanOrEqual))
                return false;
            if (!TryZeroConst(b.Left, out var lIsDef, out var lv) || !TryZeroConst(b.Right, out var rIsDef, out var rv))
                return false;
            if (!lIsDef && !rIsDef) return false;
            result = b.Operator switch
            {
                BinaryOperatorType.Equality => lv == rv,
                BinaryOperatorType.InEquality => lv != rv,
                BinaryOperatorType.LessThan => lv < rv,
                BinaryOperatorType.LessThanOrEqual => lv <= rv,
                BinaryOperatorType.GreaterThan => lv > rv,
                BinaryOperatorType.GreaterThanOrEqual => lv >= rv,
                _ => false,
            };
            return true;
        }

        static bool TryZeroConst(Expression e, out bool isDefault, out long val)
        {
            e = UnwrapParens(e);
            if (e is DefaultValueExpression dve && dve.Type is PrimitiveType
                {
                    Keyword: "int" or "uint" or "long" or "ulong" or "byte" or "sbyte" or "short" or "ushort" or "bool" or "char"
                })
            {
                isDefault = true;
                val = 0;
                return true;
            }
            isDefault = false;
            return TryEvalConstInt(e, out val);
        }

        static bool HasUncheckedAncestor(AstNode n)
        {
            for (AstNode? a = n.Parent; a is not null; a = a.Parent)
                if (a is UncheckedExpression) return true;
            return false;
        }
        static bool HasIdentMemberOrCall(AstNode n) =>
            n is IdentifierExpression or MemberReferenceExpression or InvocationExpression
            || AstWalk.HasAny(n, static x => x is IdentifierExpression or MemberReferenceExpression or InvocationExpression);
        static bool HasPrimOrDefault(AstNode n) =>
            n is PrimitiveExpression or DefaultValueExpression
            || AstWalk.HasAny(n, static x => x is PrimitiveExpression or DefaultValueExpression);
    }

    private static bool IsStrictDerivedType(IType derived, IType baseType) =>
        !derived.Equals(baseType) && derived.GetAllBaseTypes().Any(b => b.Equals(baseType));

    private static bool IsNonNullableValueTarget(Expression target)
    {
        var vt = target.Annotation<ResolveResult>()?.Type;
        if (vt is not null && vt.Kind is not (TypeKind.Unknown or TypeKind.TypeParameter))
            return vt.FullName != "System.Nullable" && !TypeSystemCache.TypeHasMember(vt, "Value");
        if (target is DefaultValueExpression dve && dve.Type is not ComposedType { HasNullableSpecifier: true }
            && dve.Type is not SimpleType { Identifier: "Nullable" } && dve.Type is not MemberType { MemberName: "Nullable" })
        {
            var dt = dve.Type?.Annotation<TypeResolveResult>()?.Type;
            return dt is not null && dt.Kind is not (TypeKind.Unknown or TypeKind.TypeParameter)
                && dt.FullName != "System.Nullable" && !TypeSystemCache.TypeHasMember(dt, "Value");
        }
        return false;
    }

    internal static PrimitiveType ReplacementForTypeArgument(SimpleType st)
    {
        ITypeDefinition? def = null;
        int argIndex = -1;
        if (st.Parent is SimpleType pst)
        {
            argIndex = pst.TypeArguments.TakeWhile(a => a != st).Count();
            def = pst.Annotation<TypeResolveResult>()?.Type.GetDefinition()
                ?? (pst.Parent as TypeReferenceExpression)?.Annotation<ResolveResult>()?.Type.GetDefinition()
                ?? (pst.Parent as ObjectCreateExpression)?.Annotation<ResolveResult>()?.Type.GetDefinition();
        }
        else if (st.Parent is MemberType pmt)
        {
            argIndex = pmt.TypeArguments.TakeWhile(a => a != st).Count();
            def = pmt.Annotation<TypeResolveResult>()?.Type.GetDefinition()
                ?? (pmt.Parent as TypeReferenceExpression)?.Annotation<ResolveResult>()?.Type.GetDefinition()
                ?? (pmt.Parent as ObjectCreateExpression)?.Annotation<ResolveResult>()?.Type.GetDefinition();
        }
        else if (st.Parent is MemberReferenceExpression pmr)
        {
            argIndex = pmr.TypeArguments.TakeWhile(a => a != st).Count();
            if ((pmr.Parent as InvocationExpression)?.Annotation<InvocationResolveResult>()?.Member is IMethod pm
                && argIndex >= 0 && argIndex < pm.TypeParameters.Count && pm.TypeParameters[argIndex].HasValueTypeConstraint)
                return new PrimitiveType("int");
        }
        if (def is not null && argIndex >= 0 && argIndex < def.TypeParameters.Count && def.TypeParameters[argIndex].HasValueTypeConstraint)
            return new PrimitiveType("int");
        return new PrimitiveType("object");
    }

    private static bool IsDelegateCreation(Expression e) => e is ObjectCreateExpression oce && (
        oce.Annotation<ResolveResult>()?.Type.Kind == TypeKind.Delegate
        || oce.Type.Annotation<TypeResolveResult>()?.Type.Kind == TypeKind.Delegate
        || (oce.Arguments.Count == 1 && (oce.Arguments.Single() is AnonymousMethodExpression or LambdaExpression
            || oce.Arguments.Single().Annotation<ResolveResult>()?.GetType().Name == "MethodGroupResolveResult")));

    private static bool IsAbstractTypeInTree(SyntaxTree tree, AstType type)
    {
        var name = type switch { SimpleType s => s.Identifier, MemberType m => m.MemberName, _ => "" };
        if (string.IsNullOrEmpty(name)) return false;
        var found = false;
        AstWalk.Visit<TypeDeclaration>(tree, td =>
        {
            if (!found && td.Modifiers.HasFlag(Modifiers.Abstract) && td.Name == name) found = true;
        });
        return found;
    }

    private static bool IsTypeNameInSet(HashSet<string> names, AstType type)
    {
        if (names.Count == 0) return false;
        var name = type switch { SimpleType s => s.Identifier, MemberType m => m.MemberName, _ => "" };
        return !string.IsNullOrEmpty(name) && names.Contains(name);
    }

    private static bool TryEvalConstInt(Expression expr, out long value)
    {
        value = 0;
        switch (expr)
        {
            case ParenthesizedExpression p:
                return TryEvalConstInt(p.Expression, out value);
            case DefaultValueExpression:
                return true;
            case PrimitiveExpression { Value: byte or sbyte or short or ushort or int or uint or long } pe:
                value = Convert.ToInt64(pe.Value);
                return true;
            case UnaryOperatorExpression u when TryEvalConstInt(u.Expression, out var uv):
                if (u.Operator == UnaryOperatorType.Plus) { value = uv; return true; }
                if (u.Operator == UnaryOperatorType.Minus) { value = unchecked(-uv); return true; }
                if (u.Operator == UnaryOperatorType.BitNot) { value = ~uv; return true; }
                return false;
            case CastExpression c when TryEvalConstInt(c.Expression, out var cv) && c.Type is PrimitiveType pt:
                switch (pt.Keyword)
                {
                    case "int": value = unchecked((int)cv); return true;
                    case "uint": value = unchecked((uint)cv); return true;
                    case "long": value = cv; return true;
                    case "short": value = unchecked((short)cv); return true;
                    case "ushort": value = unchecked((ushort)cv); return true;
                    case "sbyte": value = unchecked((sbyte)cv); return true;
                    case "byte": value = unchecked((byte)cv); return true;
                }
                return false;
            case BinaryOperatorExpression b when TryEvalConstInt(b.Left, out var lv) && TryEvalConstInt(b.Right, out var rv):
                switch (b.Operator)
                {
                    case BinaryOperatorType.Add: value = unchecked(lv + rv); return true;
                    case BinaryOperatorType.Subtract: value = unchecked(lv - rv); return true;
                    case BinaryOperatorType.Multiply: value = unchecked(lv * rv); return true;
                    case BinaryOperatorType.ShiftLeft: value = unchecked(lv << (int)(rv & 0x3F)); return true;
                    case BinaryOperatorType.ShiftRight: value = unchecked(lv >> (int)(rv & 0x3F)); return true;
                    case BinaryOperatorType.UnsignedShiftRight: value = unchecked((long)((ulong)lv >>> (int)(rv & 0x3F))); return true;
                    case BinaryOperatorType.BitwiseAnd: value = lv & rv; return true;
                    case BinaryOperatorType.BitwiseOr: value = lv | rv; return true;
                    case BinaryOperatorType.ExclusiveOr: value = lv ^ rv; return true;
                    case BinaryOperatorType.Divide when rv != 0: value = unchecked(lv / rv); return true;
                    case BinaryOperatorType.Modulus when rv != 0: value = unchecked(lv % rv); return true;
                }
                return false;
            default:
                return false;
        }
    }

    private static bool IsIntInTargetRange(string keyword, long value) => keyword switch
    {
        "sbyte" => value is >= sbyte.MinValue and <= sbyte.MaxValue,
        "byte" => value is >= byte.MinValue and <= byte.MaxValue,
        "short" => value is >= short.MinValue and <= short.MaxValue,
        "ushort" => value is >= ushort.MinValue and <= ushort.MaxValue,
        "int" => value is >= int.MinValue and <= int.MaxValue,
        "uint" => value is >= uint.MinValue and <= uint.MaxValue,
        "long" => true,
        "ulong" => value >= 0,
        _ => false,
    };

    private static bool TryConvertFloatInRange(string keyword, double value, out object converted)
    {
        converted = 0;
        var t = Math.Truncate(value);
        switch (keyword)
        {
            case "sbyte" when t is >= sbyte.MinValue and <= sbyte.MaxValue: converted = (sbyte)t; return true;
            case "byte" when t is >= byte.MinValue and <= byte.MaxValue: converted = (byte)t; return true;
            case "short" when t is >= short.MinValue and <= short.MaxValue: converted = (short)t; return true;
            case "ushort" when t is >= ushort.MinValue and <= ushort.MaxValue: converted = (ushort)t; return true;
            case "int" when t is >= int.MinValue and <= int.MaxValue: converted = (int)t; return true;
            case "uint" when t is >= uint.MinValue and <= uint.MaxValue: converted = (uint)t; return true;
            case "ulong" when t is >= 0.0 and < 18446744073709551616.0: converted = (ulong)t; return true;
            default: return false;
        }
    }

    private static bool TryEvalConstFloat(Expression expr, out double value)
    {
        value = 0;
        switch (expr)
        {
            case ParenthesizedExpression p:
                return TryEvalConstFloat(p.Expression, out value);
            case PrimitiveExpression { Value: float or double or byte or sbyte or short or ushort or int or uint or long or ulong } pe:
                value = Convert.ToDouble(pe.Value);
                return true;
            case UnaryOperatorExpression u when TryEvalConstFloat(u.Expression, out var uv):
                if (u.Operator == UnaryOperatorType.Plus) { value = uv; return true; }
                if (u.Operator == UnaryOperatorType.Minus) { value = -uv; return true; }
                return false;
            case CastExpression c when c.Type is PrimitiveType pt && TryEvalConstFloat(c.Expression, out var cv):
                switch (pt.Keyword)
                {
                    case "float": value = (float)cv; return true;
                    case "double": value = cv; return true;
                    case "int" when double.IsFinite(cv) && Math.Truncate(cv) is >= int.MinValue and <= int.MaxValue:
                        value = (int)cv; return true;
                    case "uint" when double.IsFinite(cv) && Math.Truncate(cv) is >= uint.MinValue and <= uint.MaxValue:
                        value = (uint)cv; return true;
                    case "long" when double.IsFinite(cv) && Math.Truncate(cv) is >= -9223372036854775808.0 and < 9223372036854775808.0:
                        value = (long)cv; return true;
                }
                return false;
            case BinaryOperatorExpression b when TryEvalConstFloat(b.Left, out var lv) && TryEvalConstFloat(b.Right, out var rv):
                switch (b.Operator)
                {
                    case BinaryOperatorType.Add: value = lv + rv; return true;
                    case BinaryOperatorType.Subtract: value = lv - rv; return true;
                    case BinaryOperatorType.Multiply: value = lv * rv; return true;
                    case BinaryOperatorType.Divide when rv != 0: value = lv / rv; return true;
                }
                return false;
            default:
                return false;
        }
    }

}
