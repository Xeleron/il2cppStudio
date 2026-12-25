using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;

namespace Il2CppStudio.Core.Decompilation.Transforms;

public static partial class InlinedCallReconstructor
{
    // ------------------------------------------------------------------ soundness & guards

    private static bool CheckAccessibilityAndThreshold(
        CalleeTemplate tmpl,
        CallerContext caller,
        Expression? receiver,
        bool recvThis,
        bool isExpr)
    {
        var isSameType = IsCallerSameType(tmpl, caller);
        var isDerived = IsCallerSameOrDerivedOf(tmpl, caller);

        var accessible = tmpl.Accessibility switch
        {
            Accessibility.Public or Accessibility.Internal or Accessibility.ProtectedOrInternal => true,
            Accessibility.Protected => isDerived,
            Accessibility.Private => isSameType,
            _ => isSameType,
        };
        if (!accessible) return false;

        if (!tmpl.IsStatic && receiver is null && !recvThis)
            return false;


        // Same-type cycle guard & minimum-weight threshold.
        if (isSameType && (recvThis || receiver is ThisReferenceExpression))
        {
            if (caller.CallerTotalStmtCount > 0 && !isExpr)
            {
                // Allow outlining ONLY when strictly smaller than the caller body (prevents mutual/self rewriting).
                if (tmpl.TotalStatements > caller.CallerTotalStmtCount) return false;
                if (tmpl.TotalStatements == caller.CallerTotalStmtCount && tmpl.Weight >= caller.CallerWeight)
                    return false;
            }

            if (isExpr)
                return tmpl.PureReturnExpression is not MemberReferenceExpression { Target: ThisReferenceExpression };

            // For same-class (`this`) statement calls, require >= 2 statements, control-flow stmt, or non-trivial compound 0-arg helper (`UpdateItemName()`).
            return tmpl.Statements.Count >= 2 || tmpl.ContainsControlFlow || (tmpl.Parameters.Count == 0 && tmpl.HasCompoundSingleStatement);
        }

        // Cross-class thresholds:
        if (isExpr)
            return tmpl.AccessesPrivateMembers || tmpl.Weight >= 6;

        if (tmpl.Statements.Count >= 2 || tmpl.ContainsControlFlow)
            return true;

        return tmpl.AccessesPrivateMembers || tmpl.IsUniquePublicZeroArgConstantSetter;
    }

    private static bool ValidateStatementArgBindings(CalleeTemplate tmpl, MatchBindings bindings, Expression? receiver)
    {
        if (ReferencesBoundTemplateLocal(receiver, bindings)) return false;
        if (tmpl.Parameters.Count == 0) return true;
        foreach (var p in tmpl.Parameters)
        {
            if (tmpl.FixedArgs is not null && tmpl.FixedArgs.ContainsKey(p.Index))
                continue;
            if (!bindings.Args.TryGetValue(p.Index, out var boundExpr))
                return false;

            if (ReferencesBoundTemplateLocal(boundExpr, bindings))
                return false;

            if (HasSideEffects(boundExpr))
            {
                var count = CountTemplateParamUses(tmpl.Statements, p.Name);
                if (count != 1) return false;
                if (!IsFirstSideEffectInStatements(tmpl.Statements, p.Name)) return false;
            }
        }
        return true;
    }

    private static bool ValidateArgumentBindings(CalleeTemplate tmpl, Expression bodyExpr, MatchBindings bindings, Expression? receiver)
    {
        if (ReferencesBoundTemplateLocal(receiver, bindings)) return false;
        foreach (var p in tmpl.Parameters)
        {
            if (!bindings.Args.TryGetValue(p.Index, out var boundExpr))
                return false;
            if (ReferencesBoundTemplateLocal(boundExpr, bindings))
                return false;
            if (HasSideEffects(boundExpr) && CountIdentifierOccurrences(bodyExpr, p.Name) != 1)
                return false;
        }
        return true;
    }

    private static bool ReferencesBoundTemplateLocal(Expression? expr, MatchBindings bindings) =>
        expr is not null && bindings.LocalRenames.Values.Any(name => ReferencesIdentifier(expr, name));

    private static int CountTemplateParamUses(IReadOnlyList<Statement> stmts, string paramName)
    {
        var count = 0;
        foreach (var s in stmts) count += CountIdentifierOccurrences(s, paramName);
        return count;
    }

    private static int CountIdentifierOccurrences(AstNode root, string name)
    {
        var c = 0;
        if (root is IdentifierExpression rootId && rootId.Identifier == name)
            c++;
        AstWalk.Visit<IdentifierExpression>(root, id =>
        {
            if (id.Identifier == name && !(id.Parent is MemberReferenceExpression mr && mr.MemberName == name && mr.Target != id))
                c++;
        });
        return c;
    }

    private static bool IsFirstSideEffectInStatements(IReadOnlyList<Statement> stmts, string paramName)
    {
        var sawEarlierEffect = false;
        foreach (var s in stmts)
        {
            var stack = new Stack<AstNode>();
            stack.Push(s);
            while (stack.Count > 0)
            {
                var n = stack.Pop();
                if (n is IdentifierExpression id && id.Identifier == paramName
                    && !(id.Parent is MemberReferenceExpression mr && mr.MemberName == paramName && mr.Target != id))
                    return !sawEarlierEffect;
                if (n is AssignmentExpression or InvocationExpression or ObjectCreateExpression
                    || n is UnaryOperatorExpression { Operator: UnaryOperatorType.Increment or UnaryOperatorType.Decrement or UnaryOperatorType.PostIncrement or UnaryOperatorType.PostDecrement })
                    sawEarlierEffect = true;
                var ch = n.LastChild;
                while (ch is not null) { stack.Push(ch); ch = ch.PrevSibling; }
            }
        }
        return !sawEarlierEffect;
    }

    private static Statement? BuildCallStatement(
        CalleeTemplate tmpl,
        CallerContext caller,
        Expression? receiver,
        bool recvThis,
        MatchBindings bindings)
    {
        var expr = BuildCallOrPropertyExpr(tmpl, caller, receiver, recvThis, bindings);
        return expr is null ? null : new ExpressionStatement(expr);
    }

    /// <summary>
    /// True when replacing <paramref name="node"/> with a call to <paramref name="tmpl"/> keeps its static type,
    /// or when either type cannot be determined from the tree.
    /// </summary>
    private static bool HasCompatibleResultType(CalleeTemplate tmpl, Expression node)
    {
        var returnType = tmpl.ReturnTypeFullName;
        if (string.IsNullOrEmpty(returnType) || tmpl.IsVoid) return true;
        // A numeric cast may be the only conversion consumed by the caller.
        // A template whose declared return widens that cast cannot replace it.
        if (Unparen(node) is CastExpression cast && ExpressionTypeFullName(cast) is null
            && tmpl.PureReturnExpression is CastExpression)
            return false;
        var nodeType = ExpressionTypeFullName(node);
        if (node.Parent is ReturnStatement { Parent.Parent: MethodDeclaration method }
            && method.GetSymbol() is IMethod { ReturnType: { } expected }
            && expected.IsReferenceType == false && expected.Kind != TypeKind.TypeParameter
            && expected.FullName != returnType)
            return false;
        return nodeType is null || string.Equals(nodeType, returnType, StringComparison.Ordinal);
    }

    /// <summary>
    /// Static type of an expression for the purposes of <see cref="HasCompatibleResultType"/>: the type recorded when
    /// this same expression was outlined by an earlier pass, else whatever the decompiler's symbols know.
    /// </summary>
    private static string? ExpressionTypeFullName(Expression expr)
    {
        if (OutlinedType.TryGetValue(expr, out var recorded)) return recorded;
        try
        {
            if (expr is CastExpression cast)
                return cast.Type.Annotation<TypeResolveResult>()?.Type.FullName
                    ?? cast.Annotation<ConversionResolveResult>()?.Type.FullName;
            // A member access whose own symbol is missing (the decompiler does not resolve every cross-type
            // access) can still be typed through its receiver's symbol.
            if (expr is MemberReferenceExpression mre)
            {
                var receiverType = mre.Target.GetSymbol() switch
                {
                    IType type => type,
                    IMember { ReturnType: { } rt } => rt,
                    IVariable { Type: { } vt } => vt,
                    _ => mre.Target.Annotation<TypeResolveResult>()?.Type,
                };
                if (receiverType is not null
                    && receiverType.GetMembers(m => m.Name == mre.MemberName).FirstOrDefault() is { } member)
                    return member.ReturnType.FullName;
                if (mre.Target is IdentifierExpression { Identifier: var typeName }
                    && KnownUnityStaticTypeNames.TryGetValue(typeName, out var unityType))
                    return unityType;
            }
            if (expr.GetSymbol() is IMember m) return m.ReturnType.FullName;
            if (expr.GetSymbol() is IVariable variable) return variable.Type.FullName;
            if (expr.Annotation<TypeResolveResult>() is { } tr) return tr.Type.FullName;
            if (expr.Annotation<MemberResolveResult>() is { } mr) return mr.Member.ReturnType.FullName;
            if (expr.Annotation<ConversionResolveResult>() is { } cr) return cr.Type.FullName;
        }
        catch (InvalidOperationException)
        {
            // Symbol resolution is best-effort in a tree that transforms have already edited.
        }
        return null;
    }

    /// <summary>Type each outlined expression was left with, so a later pass cannot widen it (see the guard above).</summary>
    private static readonly System.Runtime.CompilerServices.ConditionalWeakTable<AstNode, string> OutlinedType = new();

    private static readonly Dictionary<string, string> KnownUnityStaticTypeNames = new(StringComparer.Ordinal)
    {
        ["Vector2"] = "UnityEngine.Vector2",
        ["Vector3"] = "UnityEngine.Vector3",
        ["Vector4"] = "UnityEngine.Vector4",
        ["Quaternion"] = "UnityEngine.Quaternion",
        ["Color"] = "UnityEngine.Color",
        ["Color32"] = "UnityEngine.Color32",
        ["Matrix4x4"] = "UnityEngine.Matrix4x4",
    };

    private static Expression? BuildCallOrPropertyExpr(
        CalleeTemplate tmpl,
        CallerContext caller,
        Expression? receiver,
        bool recvThis,
        MatchBindings bindings)
    {
        Expression target;
        if (tmpl.IsStatic)
        {
            var type = ParseAstType(tmpl.DeclaringTypeName);
            ITypeDefinition? owner = null;
            if (caller.OwnerTypeDef?.ParentModule?.Compilation is { } compilation)
            {
                // Template full names strip arity, so FindType needs the arity candidates;
                // the caller's own declaring chain usually holds the owner definition.
                for (var o = caller.OwnerTypeDef; o is not null && owner is null; o = o.DeclaringTypeDefinition)
                    if (string.Equals(StripGenericArity(o.FullName), StripGenericArity(tmpl.DeclaringTypeFullName), StringComparison.Ordinal))
                        owner = o;
                for (var arity = 0; owner is null && arity <= 3; arity++)
                {
                    var candidate = arity == 0 ? tmpl.DeclaringTypeFullName : tmpl.DeclaringTypeFullName + "`" + arity;
                    if (compilation.FindType(new FullTypeName(candidate)).GetDefinition() is { } found)
                        owner = found;
                }
            }
            if (owner is not null)
                type.AddAnnotation(new TypeResolveResult(owner));
            if (owner is not null && owner.TypeParameters.Count > 0)
            {
                // The bare declaring name does not compile for a generic type (CS0305). Supply
                // the owner's own type parameters when the caller is nested inside the owner;
                // otherwise the spelling needs a closed instantiation this site cannot name,
                // so leave the original expression untouched.
                var nested = false;
                for (var o = caller.OwnerTypeDef; o is not null; o = o.DeclaringTypeDefinition)
                    if (o.Equals(owner)) { nested = true; break; }
                if (!nested || owner.DeclaringTypeDefinition is not null) return null;
                foreach (var tp in owner.TypeParameters)
                {
                    if (type is SimpleType simpleType) simpleType.TypeArguments.Add(new SimpleType(tp.Name));
                    else if (type is MemberType memberType) memberType.TypeArguments.Add(new SimpleType(tp.Name));
                    else return null;
                }
            }
            else if (owner is null && tmpl.DeclaringTypeFullName.Contains('`'))
                return null;
            target = new MemberReferenceExpression(new TypeReferenceExpression(type), tmpl.Name);
        }
        else if (recvThis || receiver is ThisReferenceExpression)
        {
            target = caller.CallerLocalAndParamNames.Contains(tmpl.Name)
                ? new MemberReferenceExpression(new ThisReferenceExpression(), tmpl.Name)
                : new IdentifierExpression(tmpl.Name);
        }
        else if (receiver is not null)
        {
            target = new MemberReferenceExpression((Expression)receiver.Clone(), tmpl.Name);
        }
        else
        {
            return null;
        }

        if (tmpl.IsPropertyGetter)
            return target;

        var args = new Expression[tmpl.Parameters.Count];
        for (var i = 0; i < tmpl.Parameters.Count; i++)
        {
            var p = tmpl.Parameters[i];
            if (tmpl.FixedArgs is not null && tmpl.FixedArgs.TryGetValue(p.Index, out var fixedVal))
            {
                args[i] = FormatArgExpression(p, fixedVal);
                continue;
            }
            if (!bindings.Args.TryGetValue(p.Index, out var arg))
                return null;
            args[i] = FormatArgExpression(p, arg);
        }

        var inv = new InvocationExpression(target);
        foreach (var a in args) inv.Arguments.Add(a);
        return inv;
    }

    private static Expression FormatArgExpression(TemplateParam param, Expression bound)
    {
        var clone = (Expression)bound.Clone();
        if (param.IsEnum && TryGetIntConstant(clone, out var enumVal))
        {
            if (param.EnumNames is not null && param.EnumNames.TryGetValue(enumVal, out var memberName))
                return new MemberReferenceExpression(EnumTypeExpression(param), memberName);
            return new CastExpression(ParseAstType(QualifiedTypeName(param)), new PrimitiveExpression((int)enumVal));
        }
        if (param.IsEnum && (param.IsNestedEnum || param.TypeFullName.Contains('/'))
            && clone is MemberReferenceExpression member && TryGetEnumConstantName(param, member, out var name))
            return new MemberReferenceExpression(EnumTypeExpression(param), name);
        return clone;
    }

}
