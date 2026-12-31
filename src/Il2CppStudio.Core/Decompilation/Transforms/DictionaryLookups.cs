using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Diagnostics;
using static Il2CppStudio.Core.Decompilation.Transforms.CompilePatterns;
using VariableKind = ICSharpCode.Decompiler.IL.VariableKind;

namespace Il2CppStudio.Core.Decompilation.Transforms;

internal static class DictionaryLookups
{
    // Use the constructed receiver and the core library's definition. A
    // matching simple name, arity or erased instantiation is insufficient.
    private static ParameterizedType? Receiver(InvocationExpression call, MemberReferenceExpression target, IMethod method)
    {
        if (call.Target != target || target.TypeArguments.Count != 0 || target.MemberName != method.Name
            || method.IsStatic || method.TypeParameters.Count != 0
            || UnwrapParens(target.Target).Annotation<ResolveResult>()?.Type is not ParameterizedType receiver
            || !receiver.Equals(method.DeclaringType) || receiver.TypeArguments.Any(t => t.Kind == TypeKind.Unknown)
            || receiver.GetDefinition() is not { ParentModule: { } module } definition
            || !definition.Equals(method.DeclaringTypeDefinition)
            || !definition.Equals(module.Compilation.FindType(KnownTypeCode.Object).GetDefinition()?.ParentModule?
                .GetTypeDefinition(new TopLevelTypeName("System.Collections.Generic", "Dictionary", 2)))
            || method.Parameters.Count != call.Arguments.Count
            || method.Parameters[0].ReferenceKind != ReferenceKind.None
            || !method.Parameters[0].Type.Equals(receiver.TypeArguments[0])
            || !Consistent(call.Annotation<InvocationResolveResult>(), receiver)
            || !Consistent(target.Annotation<MemberResolveResult>(), receiver))
            return null;
        var index = 0;
        foreach (var argument in call.Arguments)
        {
            var value = argument;
            if (argument is NamedArgumentExpression named)
            {
                if (named.Name != method.Parameters[index].Name) return null;
                value = named.Expression;
            }
            if (index == 0 && value is DirectionExpression or OutVarDeclarationExpression or DeclarationExpression)
                return null;
            index++;
        }
        return receiver;

        bool Consistent(MemberResolveResult? binding, IType type) => binding is null
            || method.Equals(binding.Member) && (binding.TargetResult is null || type.Equals(binding.TargetResult.Type));
    }

    internal static bool TryRecoverContainsKey(InvocationExpression call, MemberReferenceExpression target,
        IMethod find, ITypeDefinition declaring)
    {
        if (find.Name != "FindEntry" || call.Arguments.Count != 1 || !find.ReturnType.IsKnownType(KnownTypeCode.Int32)
            || Receiver(call, target, find) is not { } dictionary || !declaring.Equals(dictionary.GetDefinition())
            || dictionary.GetMethods(m => m.Name == "ContainsKey").Take(2).ToArray() is not
                [{ IsStatic: false, Accessibility: Accessibility.Public, TypeParameters.Count: 0,
                    Parameters: [{ ReferenceKind: ReferenceKind.None } key] } contains]
            || !contains.ReturnType.IsKnownType(KnownTypeCode.Boolean)
            || !key.Type.Equals(dictionary.TypeArguments[0])
            || call.Arguments.First() is NamedArgumentExpression named && named.Name != key.Name)
        {
            ShapeCounters.Hit("dictionary-wrapper:findentry-decline=binding");
            return false;
        }
        if (Comparison(call) is not { } test)
        {
            ShapeCounters.Hit("dictionary-wrapper:findentry-decline=use");
            return false;
        }
        target.MemberName = "ContainsKey";
        target.RemoveAnnotations<ResolveResult>();
        call.RemoveAnnotations<ResolveResult>();
        call.AddAnnotation(new InvocationResolveResult(new ResolveResult(dictionary), contains));
        call.Detach();
        test.Comparison.ReplaceWith(test.Found ? call : new UnaryOperatorExpression(UnaryOperatorType.Not, call));
        test.Assignment?.Remove();
        test.Declaration?.Remove();
        ShapeCounters.Hit("dictionary-wrapper:findentry-containskey");
        if (test.Declaration is not null)
            ShapeCounters.Hit(test.Assignment is null ? "dictionary-wrapper:findentry-initializer"
                : "dictionary-wrapper:findentry-assignment");
        return true;
    }

    private static Expression WithParens(Expression expr)
    {
        while (expr.Parent is ParenthesizedExpression parent) expr = parent;
        return expr;
    }

    private static (BinaryOperatorExpression Comparison, bool Found, VariableDeclarationStatement? Declaration,
        ExpressionStatement? Assignment)? Comparison(InvocationExpression call)
    {
        var value = WithParens(call);
        if (value.Parent is BinaryOperatorExpression { Parent: not null } inline
            && SignTestPolarity(inline, value) is { } found)
            return (inline, found, null, null);

        // Only a straight-line definition followed immediately by a single
        // unconditional test may move. Reject delayed, repeated or reordered reads.
        ExpressionStatement? assignment = null;
        IdentifierExpression? write = null;
        VariableDeclarationStatement declaration;
        if (value.Parent is VariableInitializer { Parent: VariableDeclarationStatement initialized })
            declaration = initialized;
        else if (value.Parent is AssignmentExpression { Operator: AssignmentOperatorType.Assign,
                Left: IdentifierExpression lhs, Parent: ExpressionStatement statement }
            && statement.PrevSibling is VariableDeclarationStatement { Variables: [{ Initializer: null }] } empty)
        {
            declaration = empty;
            assignment = statement;
            write = lhs;
        }
        else return null;

        if (declaration is not { Parent: BlockStatement, Variables: [var variable], Modifiers: Modifiers.None }
            || declaration.Type is not (PrimitiveType { Keyword: "int" } or SimpleType { Identifier: "var" })
            || variable.Annotation<ILVariableResolveResult>()?.Variable is not
                { Kind: VariableKind.Local or VariableKind.StackSlot, AddressCount: 0, CaptureScope: null,
                    LoadCount: <= 1, StoreCount: <= 1 } local
            || !local.Type.IsKnownType(KnownTypeCode.Int32)
            || write is not null && !SameLocal(write))
            return null;
        var next = ((Statement?)assignment ?? declaration).NextSibling;
        var condition = next switch
        {
            IfElseStatement branch => branch.Condition,
            ReturnStatement ret => ret.Expression,
            _ => null,
        };
        if (UnwrapParens(condition) is not BinaryOperatorExpression test) return null;
        var read = UnwrapParens(test.Left) as IdentifierExpression ?? UnwrapParens(test.Right) as IdentifierExpression;
        if (read is null || !SameLocal(read) || SignTestPolarity(test, WithParens(read)) is not { } polarity)
            return null;

        var body = call.GetParent<MethodDeclaration>()?.Body ?? call.GetParent<ConstructorDeclaration>()?.Body;
        if (body is null || body.Descendants.OfType<IdentifierExpression>().Any(id =>
                id != read && id != write && (id.Identifier == variable.Name
                    || ReferenceEquals(id.Annotation<ILVariableResolveResult>()?.Variable, local))))
            return null;
        return (test, polarity, declaration, assignment);

        bool SameLocal(IdentifierExpression id) => id.Identifier == variable.Name
            && ReferenceEquals(id.Annotation<ILVariableResolveResult>()?.Variable, local);
    }

    private static bool? SignTestPolarity(BinaryOperatorExpression comparison, Expression inv)
    {
        var (other, mirrored) = comparison.Left == inv
            ? (comparison.Right, false)
            : comparison.Right == inv ? (comparison.Left, true) : (null, false);
        int? constant = UnwrapParens(other) switch
        {
            PrimitiveExpression { Value: int number } => number,
            UnaryOperatorExpression { Operator: UnaryOperatorType.Minus, Expression: PrimitiveExpression { Value: 1 } } => -1,
            _ => null,
        };
        var op = comparison.Operator;
        if (mirrored)
            op = op switch
            {
                BinaryOperatorType.GreaterThan => BinaryOperatorType.LessThan,
                BinaryOperatorType.GreaterThanOrEqual => BinaryOperatorType.LessThanOrEqual,
                BinaryOperatorType.LessThan => BinaryOperatorType.GreaterThan,
                BinaryOperatorType.LessThanOrEqual => BinaryOperatorType.GreaterThanOrEqual,
                _ => op,
            };
        return (op, constant) switch
        {
            (BinaryOperatorType.GreaterThanOrEqual, 0) => true,
            (BinaryOperatorType.GreaterThan, -1) => true,
            (BinaryOperatorType.InEquality, -1) => true,
            (BinaryOperatorType.LessThan, 0) => false,
            (BinaryOperatorType.Equality, -1) => false,
            (BinaryOperatorType.LessThanOrEqual, -1) => false,
            _ => null,
        };
    }

    internal static (Expression Slot, IType Value)? OutSlot(InvocationExpression call, bool countDeclines = false)
    {
        if (call.Target is not MemberReferenceExpression { MemberName: "TryGetValue" } target) return null;
        if (call.Arguments.Count != 2)
        {
            if (countDeclines) ShapeCounters.Hit("dictionary-out:decline=arity");
            return null;
        }
        var last = call.Arguments.Last();
        var slot = (last is NamedArgumentExpression named ? named.Expression : last) switch
        {
            OutVarDeclarationExpression variable => variable,
            DirectionExpression { FieldDirection: FieldDirection.Out } direction => direction.Expression,
            _ => null,
        };
        if (slot is null)
        {
            if (countDeclines) ShapeCounters.Hit("dictionary-out:decline=no-out");
            return null;
        }
        var member = call.Annotation<InvocationResolveResult>()?.Member ?? target.Annotation<MemberResolveResult>()?.Member;
        if (member is not IMethod { Accessibility: Accessibility.Public } method
            || Receiver(call, target, method) is not { } dictionary
            || !method.ReturnType.IsKnownType(KnownTypeCode.Boolean)
            || method.Parameters[1] is not { ReferenceKind: ReferenceKind.Out, Type: ByReferenceType byRef }
            || byRef.ElementType.Kind == TypeKind.Unknown || !byRef.ElementType.Equals(dictionary.TypeArguments[1])
            || dictionary.GetMethods(m => m.Name == "TryGetValue").Take(2).ToArray() is not [var candidate]
            || !candidate.Equals(method))
        {
            if (countDeclines) ShapeCounters.Hit("dictionary-out:decline=binding");
            return null;
        }
        return (slot, byRef.ElementType);
    }
}
