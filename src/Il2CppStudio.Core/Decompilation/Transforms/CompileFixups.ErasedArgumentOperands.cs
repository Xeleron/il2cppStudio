using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;

namespace Il2CppStudio.Core.Decompilation.Transforms;

public static partial class CompileFixups
{
    private static IType? OperandStaticType(InvocationExpression inv, Expression operand,
        ICompilation? compilation, string enclosingNs)
    {
        var t = StaticTypeOfExpr(UnwrapParens(operand));
        if (UnwrapParens(operand) is IdentifierExpression oid)
        {
            // Erased shared code annotates the local with a dummy type
            // parameter; its declaration in this method carries the type.
            var decls = inv.GetParent<MethodDeclaration>()?.Descendants.OfType<VariableDeclarationStatement>()
                .Where(v => v.Variables.Any(x => x.Name == oid.Identifier)).ToList();
            if (decls is not null && decls.Any(v => v.Type is PrimitiveType { Keyword: "bool" })
                && compilation is not null)
                return compilation.FindType(KnownTypeCode.Boolean);
            var decl = decls?.FirstOrDefault();
            var dt = decl?.Type.Annotation<TypeResolveResult>()?.Type;
            if (dt is not null && dt.Kind is not (TypeKind.TypeParameter or TypeKind.Unknown)) return dt;
            dt = decl is not null ? TypeFromPrinted(decl.Type, compilation, enclosingNs) : null;
            if (dt is not null && dt.Kind is not (TypeKind.TypeParameter or TypeKind.Unknown)) return dt;
            if (decl?.Type is PrimitiveType { Keyword: "bool" }
                && compilation is not null)
                return compilation.FindType(KnownTypeCode.Boolean);
        }
        if (t is not null && t.Kind is not (TypeKind.TypeParameter or TypeKind.Unknown)
            && !t.IsKnownType(KnownTypeCode.Object)) return t;
        return t;
    }

    private static bool OperandIsIntegral(InvocationExpression inv, Expression operand,
        ICompilation? compilation, string enclosingNs)
    {
        if (UnwrapParens(operand) is PrimitiveExpression lit
            && lit.Value is sbyte or byte or short or ushort or int or uint or long or ulong or char) return true;
        var t = OperandStaticType(inv, operand, compilation, enclosingNs);
        return t is not null && IsIntegral(t);
    }

    // Only a numeric (or enum) operand converts to an integral element
    // type: a whole struct boxed through object has no such conversion,
    // and casting it spells CS0030 where the erased form was CS1503.
    private static bool OperandCastableToIntegral(InvocationExpression inv, Expression operand,
        ICompilation? compilation, string enclosingNs)
    {
        if (OperandIsIntegral(inv, operand, compilation, enclosingNs)) return true;
        var t = OperandStaticType(inv, operand, compilation, enclosingNs);
        if (t is null || t.Kind is TypeKind.TypeParameter or TypeKind.Unknown) return true;
        if (t.IsKnownType(KnownTypeCode.Object)) return true;
        if (t.Kind == TypeKind.Enum) return true;
        return t.IsKnownType(KnownTypeCode.Single) || t.IsKnownType(KnownTypeCode.Double)
            || t.IsKnownType(KnownTypeCode.Decimal);
    }

    private static Expression CastToElementType(InvocationExpression inv, AstType elemAst, IType? elemType,
        Expression operandClone, Expression operandSource, ICompilation? compilation, string enclosingNs)
    {
        // An integral operand has no explicit conversion to bool (`(bool)1`
        // is CS0030); its boolean spelling is the `!= 0` test.
        if ((elemType?.IsKnownType(KnownTypeCode.Boolean) == true
                || elemAst is PrimitiveType { Keyword: "bool" })
            && OperandIsIntegral(inv, operandSource, compilation, enclosingNs))
            return new BinaryOperatorExpression(operandClone, BinaryOperatorType.InEquality, new PrimitiveExpression(0));
        return new CastExpression(elemAst, operandClone);
    }

    // `dictionary.TryGetValue(k, out object v)` against a
    // Dictionary<string, T> receiver: the slot local was erased to object,
    // but the parameter is out T. Retype the out-var declaration to the
    // parameter type; when the same name is reused by a later out use of a
    // different type, rename this declaration and its uses inside the
    // enclosing statement so the later use keeps its own local.
    private static void TryRetargetOutVar(InvocationExpression callInv, IMethod resolvedMethod,
        NamedArgumentExpression? namedArg, OutVarDeclarationExpression outVar, int argIndex,
        ICompilation? comp, string ns, IReadOnlyList<UsingDeclaration> callUsings)
    {
        var paramIndex = argIndex;
        if (namedArg is not null && !string.IsNullOrEmpty(namedArg.Name))
        {
            var byName = resolvedMethod.Parameters.Select((p, idx) => (p, idx))
                .FirstOrDefault(x => x.p.Name == namedArg.Name);
            if (byName.p is null) return;
            paramIndex = byName.idx;
        }
        if (paramIndex >= resolvedMethod.Parameters.Count) return;
        var paramType = resolvedMethod.Parameters[paramIndex].Type;
        var elemType = paramType is ByReferenceType byRef ? byRef.ElementType : paramType;
        if (elemType is ITypeParameter tp && resolvedMethod.DeclaringType?.GetDefinition() is { } declaringDef)
        {
            var receiverType = ReceiverTypeOf(callInv, comp, ns, callUsings);
            if (receiverType is ParameterizedType pt && pt.GetDefinition() is { } ptDef
                && ptDef.Equals(declaringDef) && tp.Index < pt.TypeArguments.Count)
                elemType = pt.TypeArguments[tp.Index];
        }
        // The annotation may already be the erased instantiation
        // (Dictionary<string, object>.TryGetValue) while the printed
        // receiver is Dictionary<string, T>: the definition parameter
        // names the declaring type parameter to read off the receiver.
        if (elemType.IsKnownType(KnownTypeCode.Object)
            && (resolvedMethod.MemberDefinition as IMethod)?.Parameters.ElementAtOrDefault(paramIndex)?.Type
                is ByReferenceType definitionByRef
            && definitionByRef.ElementType is ITypeParameter definitionParam
            && resolvedMethod.DeclaringType?.GetDefinition() is { } definitionDeclaring
            && ReceiverTypeOf(callInv, comp, ns, callUsings) is ParameterizedType receiverPt
            && receiverPt.GetDefinition() is { } receiverDef
            && receiverDef.Equals(definitionDeclaring)
            && definitionParam.Index < receiverPt.TypeArguments.Count)
            elemType = receiverPt.TypeArguments[definitionParam.Index];
        if (elemType.Kind == TypeKind.Unknown) return;
        if (elemType is ITypeParameter leaked
            && callInv.GetParent<TypeDeclaration>()?.TypeParameters.All(p => p.Name != leaked.Name) != false
            && callInv.GetParent<MethodDeclaration>()?.TypeParameters.All(p => p.Name != leaked.Name) != false)
            return;
        var printed = outVar.Type?.ToString();
        if (printed is null || printed == elemType.FullName
            || printed == elemType.Name) return;
        if (outVar.Type is not PrimitiveType
            && printed is not ("object" or "System.Object")) return;
        var methodDecl = callInv.GetParent<MethodDeclaration>();
        if (methodDecl?.Body is null) return;
        var name = outVar.Variable.Name;
        var enclosing = callInv.Ancestors.OfType<Statement>()
            .FirstOrDefault(s => s.Parent is BlockStatement);
        var outsideUses = methodDecl.Body.Descendants.OfType<IdentifierExpression>()
            .Where(id => id.Identifier == name
                && (enclosing is null || !id.Ancestors.Contains(enclosing)))
            .ToList();
        if (outsideUses.Count > 0)
        {
            if (enclosing is null) return;
            var fresh = name + "_typed";
            var suffix = 1;
            var taken = methodDecl.Body.Descendants.OfType<IdentifierExpression>()
                .Select(id => id.Identifier).ToHashSet(StringComparer.Ordinal);
            while (taken.Contains(fresh)) fresh = name + "_typed" + suffix++;
            foreach (var id in enclosing.Descendants.OfType<IdentifierExpression>()
                         .Where(id => id.Identifier == name))
                id.Identifier = fresh;
            outVar.Variable.Name = fresh;
        }
        outVar.Type = new TypeSystemAstBuilder { AlwaysUseGlobal = true }.ConvertType(elemType);
    }

    private static void TryRetargetOutLocal(InvocationExpression callInv, IMethod resolvedMethod, NamedArgumentExpression? namedArg,
        IdentifierExpression outId, int argIndex, ICompilation? comp, string ns, IReadOnlyList<UsingDeclaration> callUsings)
    {
        var paramIndex = argIndex;
        if (namedArg is not null && !string.IsNullOrEmpty(namedArg.Name))
        {
            var byName = resolvedMethod.Parameters.Select((p, idx) => (p, idx))
                .FirstOrDefault(x => x.p.Name == namedArg.Name);
            if (byName.p is null) return;
            paramIndex = byName.idx;
        }
        if (paramIndex >= resolvedMethod.Parameters.Count) return;
        var paramType = resolvedMethod.Parameters[paramIndex].Type;
        var elemType = paramType is ByReferenceType byRef ? byRef.ElementType : paramType;
        if (elemType is ITypeParameter tp && resolvedMethod.DeclaringType?.GetDefinition() is { } declaringDef)
        {
            var receiverType = ReceiverTypeOf(callInv, comp, ns, callUsings);
            if (receiverType is ParameterizedType pt && pt.GetDefinition() is { } ptDef
                && ptDef.Equals(declaringDef) && tp.Index < pt.TypeArguments.Count)
                elemType = pt.TypeArguments[tp.Index];
        }
        // A type parameter the enclosing declaration itself declares is a
        // bindable out type (Dictionary<string, T>.TryGetValue in a generic
        // class); only an undeclared leaked parameter declines.
        if (elemType.Kind == TypeKind.Unknown) return;
        if (elemType is ITypeParameter leaked
            && callInv.GetParent<TypeDeclaration>()?.TypeParameters.All(p => p.Name != leaked.Name) != false
            && callInv.GetParent<MethodDeclaration>()?.TypeParameters.All(p => p.Name != leaked.Name) != false)
            return;
        var methodDecl = callInv.GetParent<MethodDeclaration>();
        if (methodDecl is null || methodDecl.Body is null) return;
        // An erased receiver (`Dictionary<string, T> dictionary =
        // (Dictionary<string, T>)(object)dic; dictionary.TryGetValue(k,
        // out object v)`) is the object instantiation at runtime: calling
        // through the pre-cast local binds the out local as printed,
        // where retyping it to T would break its other object uses.
        if (elemType is ITypeParameter
            && callInv.Target is MemberReferenceExpression receiverMember
            && UnwrapParens(receiverMember.Target) is IdentifierExpression receiverId)
        {
            var receiverDecl = methodDecl.Body.Descendants.OfType<VariableDeclarationStatement>()
                .FirstOrDefault(v => v.Variables.Any(x => x.Name == receiverId.Identifier));
            var initializer = receiverDecl?.Variables
                .FirstOrDefault(x => x.Name == receiverId.Identifier)?.Initializer;
            Expression? inner = initializer;
            while (inner is CastExpression or ParenthesizedExpression)
                inner = inner is CastExpression cast ? cast.Expression
                    : ((ParenthesizedExpression)inner).Expression;
            if (inner is IdentifierExpression sourceId
                && methodDecl.Body.Descendants.OfType<VariableDeclarationStatement>()
                    .Any(v => v.Variables.Any(x => x.Name == sourceId.Identifier)
                        && v.Type.ToString().Contains("object")))
            {
                receiverMember.Target = new IdentifierExpression(sourceId.Identifier);
                return;
            }
        }
        var declarations = methodDecl.Body.Descendants.OfType<VariableDeclarationStatement>()
            .Where(v => v.Variables.Count == 1 && v.Variables.Single().Name == outId.Identifier).ToList();
        if (declarations.Count != 1) return;
        var declaration = declarations[0];
        var variable = declaration.Variables.Single();
        static bool Defaultish(Expression? e)
        {
            while (e is CastExpression cast) e = cast.Expression;
            return e is null || UnwrapParens(e) is
                NullReferenceExpression or DefaultValueExpression
                or PrimitiveExpression { Value: 0 or 0L or false };
        }
        if (!Defaultish(variable.Initializer)) return;
        var declaredType = TypeFromPrinted(declaration.Type, comp, ns);
        if (!(declaration.Type is PrimitiveType
            || declaration.Type.ToString() is "object" or "System.Object"
            || declaredType?.IsKnownType(KnownTypeCode.Object) == true))
            return;
        if (declaration.Type.ToString() == elemType.FullName) return;
        // Repeated out uses of one slot local are fine when every resolved
        // use asks for the same element type; a resolved use asking for a
        // different type declines rather than breaking that site.
        foreach (var dir in methodDecl.Body.Descendants.OfType<DirectionExpression>()
                     .Where(d => d.Expression is IdentifierExpression id && id.Identifier == outId.Identifier))
        {
            AstNode? node = dir;
            while (node is not null and not InvocationExpression) node = node.Parent;
            if (node is not InvocationExpression useInv) continue;
            var useMethod = (useInv.Annotation<InvocationResolveResult>()?.Member
                ?? useInv.Target.Annotation<MemberResolveResult>()?.Member
                ?? useInv.Target.GetSymbol()) as IMethod;
            if (useMethod is null) continue;
            var useIndex = useInv.Arguments.TakeWhile(a => !a.DescendantsAndSelf.Contains(dir)).Count();
            if (useIndex >= useMethod.Parameters.Count) continue;
            var useParam = useMethod.Parameters[useIndex].Type;
            var useElem = useParam is ByReferenceType useByRef ? useByRef.ElementType : useParam;
            if (useElem.FullName != elemType.FullName
                && useElem.Kind != TypeKind.TypeParameter) return;
        }
        // Slot-phi stores of a default value are the only assignments a
        // retyped local may carry; they are respelled as default(new type).
        var assignments = methodDecl.Body.Descendants.OfType<AssignmentExpression>()
            .Where(a => a.Left is IdentifierExpression id && id.Identifier == outId.Identifier).ToList();
        if (assignments.Any(a => !Defaultish(a.Right))) return;
        var newTypeAst = new TypeSystemAstBuilder { AlwaysUseGlobal = true }.ConvertType(elemType);
        declaration.Type = newTypeAst;
        variable.Initializer = new DefaultValueExpression(newTypeAst.Clone());
        foreach (var assignment in assignments)
            assignment.Right = new DefaultValueExpression(newTypeAst.Clone());
    }

    private static IType? FieldTypeInContainingType(InvocationExpression inv, string fieldName,
        ICompilation? compilation, string enclosingNs)
    {
        var enclosingType = inv.GetParent<TypeDeclaration>();
        if (enclosingType is null) return null;
        foreach (var fieldDecl in enclosingType.Members.OfType<FieldDeclaration>())
        {
            foreach (var variable in fieldDecl.Variables)
            {
                if (variable.Name != fieldName) continue;
                var resolved = fieldDecl.ReturnType.Annotation<TypeResolveResult>()?.Type
                    ?? TypeFromPrinted(fieldDecl.ReturnType, compilation, enclosingNs);
                if (resolved is { Kind: not (TypeKind.Unknown or TypeKind.TypeParameter) }) return resolved;
            }
        }
        return null;
    }

    private static IType? ExpressionType(InvocationExpression inv, Expression expression,
        ICompilation? compilation, string enclosingNs, IReadOnlyList<UsingDeclaration> usings)
    {
        var direct = StaticTypeOfExpr(expression);
        if (direct is not null) return direct;
        switch (UnwrapParens(expression))
        {
            case CastExpression cast:
                var castCore = (cast.Type as ComposedType)?.BaseType ?? cast.Type;
                var castType = castCore.Annotation<TypeResolveResult>()?.Type
                    ?? TypeFromPrinted(castCore, compilation, enclosingNs);
                if (castType is { Kind: not (TypeKind.Unknown or TypeKind.TypeParameter) }) return castType;
                return ExpressionType(inv, cast.Expression, compilation, enclosingNs, usings);
            case IdentifierExpression id:
                var local = InScopeLocals(id).FirstOrDefault(l => l.Name == id.Identifier);
                if (local.Type is not null)
                {
                    var localType = local.Type.Annotation<TypeResolveResult>()?.Type
                        ?? TypeFromPrinted(local.Type, compilation, enclosingNs);
                    if (localType is { Kind: not (TypeKind.Unknown or TypeKind.TypeParameter) }) return localType;
                }
                return FieldTypeInContainingType(inv, id.Identifier, compilation, enclosingNs);
            case MemberReferenceExpression mr:
                IType? baseType = ReceiverExprType(UnwrapParens(mr.Target), mr, compilation, enclosingNs, usings);
                if (baseType is null && mr.Target is IdentifierExpression targetId)
                {
                    baseType = FieldTypeInContainingType(inv, targetId.Identifier, compilation, enclosingNs)
                        ?? TypeFromPrinted(new SimpleType(targetId.Identifier), compilation, enclosingNs);
                }
                if (baseType is not null)
                {
                    var lookupType = StripPointerAndRef(baseType);
                    var member = lookupType.GetMembers(m => m.Name == mr.MemberName)
                        .FirstOrDefault(m => m is IField or IProperty);
                    if (member is IField field) return SubstituteDeclaringTypeArguments(field.ReturnType, baseType);
                    if (member is IProperty property) return SubstituteDeclaringTypeArguments(property.ReturnType, baseType);
                }
                return null;
            case InvocationExpression iv:
                var candidates = ReceiverTypeCandidates(iv, compilation, enclosingNs, usings);
                if (candidates.Count == 1) return candidates[0].ReturnType;
                var symbol = (iv.Target.GetSymbol() as IMethod)
                    ?? (iv.Annotation<InvocationResolveResult>()?.Member as IMethod);
                return symbol?.ReturnType;
        }
        return null;
    }

    private static AstType? ReceiverElementAst(InvocationExpression inv, ICompilation? compilation,
        string enclosingNs, IReadOnlyList<UsingDeclaration> usings)
    {
        var printed = inv.Target switch
        {
            MemberReferenceExpression mrt when UnwrapParens(mrt.Target) is InvocationExpression { Target: MemberReferenceExpression { MemberName: "Reinterpret" } reMrt }
                => GenericArgumentAst(reMrt.TypeArguments.FirstOrDefault()),
            MemberReferenceExpression mrtAs when UnwrapParens(mrtAs.Target) is InvocationExpression asInv
                && asInv.Target is MemberReferenceExpression { MemberName: "As", TypeArguments.Count: 2 } asMrt
                => GenericArgumentAst(SharedGenericRecovery.AlignUnsafeAsTypeArguments(asInv, compilation, enclosingNs) ?? asMrt.TypeArguments.ElementAt(1)),
            PointerReferenceExpression prt when UnwrapParens(prt.Target) is CastExpression cast
                => GenericArgumentAst((cast.Type as ComposedType)?.BaseType ?? cast.Type),
            _ => null,
        };
        if (printed is not null) return printed;
        var recvType = ReceiverTypeOf(inv, compilation, enclosingNs, usings);
        if (recvType is null) return null;
        recvType = StripPointerAndRef(recvType);
        if (recvType is ParameterizedType pt && pt.TypeArguments.Count > 0
            && pt.TypeArguments.All(a => a.Equals(pt.TypeArguments[0])))
            return new TypeSystemAstBuilder { AlwaysUseGlobal = true }.ConvertType(pt.TypeArguments[0]);
        return null;
    }

    private static bool SameLayout(IType a, IType b, Il2CppStudio.Core.Metadata.MetadataModel? model)
    {
        if (a.Kind != TypeKind.Struct || b.Kind != TypeKind.Struct
            || a.TypeArguments.Count != 0 || b.TypeArguments.Count != 0) return false;
        if (a.GetDefinition() is { } da && b.GetDefinition() is { } db)
        {
            if (da.KnownTypeCode != KnownTypeCode.None || db.KnownTypeCode != KnownTypeCode.None) return false;
            var fa = da.Fields.Where(f => !f.IsStatic).ToList();
            var fb = db.Fields.Where(f => !f.IsStatic).ToList();
            if (fa.Count > 0 && fb.Count > 0)
            {
                // Byte-layout prefix: the destination's primitive leaves must match the
                // source's first leaves (field names are irrelevant to a bit copy).
                var la = LeafTypes(da);
                var lb = LeafTypes(db);
                return la.Count > 0 && la.Count <= lb.Count && la.SequenceEqual(lb.Take(la.Count));
            }
        }
        if (model is null) return false;
        var ta = model.Types.FirstOrDefault(t => t.FullName == a.FullName);
        var tb = model.Types.FirstOrDefault(t => t.FullName == b.FullName);
        if (ta is null || tb is null || ta.Fields.Count == 0 || ta.Fields.Count > tb.Fields.Count) return false;
        return ta.Fields.Zip(tb.Fields).All(p =>
            p.First.Name == p.Second.Name
            && ModelTypeName(model, p.First.TypeIndex) == ModelTypeName(model, p.Second.TypeIndex));

        static string? ModelTypeName(Il2CppStudio.Core.Metadata.MetadataModel m, int idx) =>
            (uint)idx < (uint)m.Types.Count ? m.Types[idx].FullName : null;
    }
}
