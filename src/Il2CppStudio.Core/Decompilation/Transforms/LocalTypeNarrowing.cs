using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>
/// A local whose declared type is wider than the type the body uses it as. The lifter types the slot from the
/// register (or from the first store), while the source narrowed the *declaration*; the narrowing then survives only
/// as a cast at one store, so every member access on the local is CS1061 and every assignment into a narrower slot
/// (<c>Widget widget2 = widget;</c>) is CS0266.
///
/// Two independent signals prove the narrower type, and both are required:
/// <list type="bullet">
/// <item>a store that explicitly casts to it (<c>mob = (Mob)characterBase;</c>),</item>
/// <item>a slot that requires it (<c>Widget widget2 = widget;</c>) — the source could not have compiled that from the wide type.</item>
/// </list>
/// Every write is then either the declaration's initializer or a cast to that same type, so the declaration is
/// narrowed and the remaining stores take the cast the source must have had. Nothing is rewritten when a name is
/// declared more than once, is a parameter or member, or receives a cast to a different type.
/// </summary>
public static class LocalTypeNarrowing
{
    public static void Apply(SyntaxTree tree, ICompilation? compilation = null)
    {
        var enumeratorMachines = EnumeratorMachineTypes(tree);
        foreach (var type in AstWalk.Collect<TypeDeclaration>(tree))
        {
            var memberNames = new HashSet<string>(StringComparer.Ordinal);
            foreach (var member in type.Members)
                if (member is EntityDeclaration { Name: { Length: > 0 } name })
                    memberNames.Add(name);
            if (type.TypeParameters is { Count: > 0 })
                foreach (var tp in type.TypeParameters)
                    memberNames.Add(tp.Name);

            foreach (var method in AstWalk.Collect<EntityDeclaration>(type))
                if (method is MethodDeclaration or ConstructorDeclaration or DestructorDeclaration)
                {
                    ApplyToBody(method, memberNames);
                    WidenEnumeratorLocals(method, enumeratorMachines);
                    RetypePlaceholderLocals(method, compilation);
                }
        }
    }

    /// <summary>
    /// Local declarations of a compiler-generated enumerator state-machine type. The source held the interface
    /// (<c>IEnumerator routine = OpenSomeMenu(…);</c>), but the lifter typed the slot from the machine it
    /// materialised, so every store of an <c>IEnumerator</c> value into it is CS0266.
    /// </summary>
    private static HashSet<string> EnumeratorMachineTypes(SyntaxTree tree)
    {
        var names = new HashSet<string>(StringComparer.Ordinal);
        foreach (var td in AstWalk.Collect<TypeDeclaration>(tree))
        {
            if (!td.Name.StartsWith('_') && !td.Name.StartsWith('<')) continue;
            foreach (var bt in td.BaseTypes)
                if (TypeName(bt) == "IEnumerator")
                {
                    names.Add(td.Name);
                    break;
                }
        }
        return names;
    }

    /// <summary>
    /// The compiler names every iterator/async state machine <c>_&lt;Method&gt;d__N</c> (or <c>&lt;Method&gt;d__N</c>);
    /// display classes are <c>__c…</c> and have no <c>d__</c>, so the name alone identifies a machine, including one
    /// declared in a different file than the local that uses it.
    /// </summary>
    private static bool IsStateMachineName(string name) =>
        (name.StartsWith('_') || name.StartsWith('<')) && name.Contains("d__");

    /// <summary>
    /// Late re-run of the enumerator widening below: hoisting, definite-assignment
    /// and cast-repair passes after <see cref="Apply"/> can mint the machine-typed
    /// declaration (or strip the narrowing cast from one factory store, leaving a
    /// bare <c>IEnumerator</c> store into a machine local, CS0266) after the first
    /// widening already ran.
    /// </summary>
    internal static void WidenEnumeratorLocals(SyntaxTree tree)
    {
        var enumeratorMachines = EnumeratorMachineTypes(tree);
        foreach (var type in AstWalk.Collect<TypeDeclaration>(tree))
            foreach (var method in AstWalk.Collect<EntityDeclaration>(type))
                if (method is MethodDeclaration or ConstructorDeclaration or DestructorDeclaration)
                    WidenEnumeratorLocals(method, enumeratorMachines);
    }

    /// <summary>
    /// A placeholder local (<c>T x = Reinterpret&lt;T&gt;(Asm(…))</c>) whose every use is a
    /// member access the annotation proves belongs to another type: the lifter typed
    /// the slot from a same-named proxy type. Retype the declaration and the
    /// reinterpret to the members' declaring type.
    /// </summary>
    private static void RetypePlaceholderLocals(EntityDeclaration method, ICompilation? compilation)
    {
        var body = (method as MethodDeclaration)?.Body
            ?? (method as ConstructorDeclaration)?.Body
            ?? (method as DestructorDeclaration)?.Body;
        if (body is null) return;
        foreach (var statement in AstWalk.Collect<VariableDeclarationStatement>(body))
        {
            if (statement.Variables.Count != 1) continue;
            var variable = statement.Variables.Single();
            if (variable.Initializer is not InvocationExpression
                {
                    Target: MemberReferenceExpression { MemberName: "Reinterpret" } reinterpret
                } || reinterpret.TypeArguments.Count != 1)
                continue;
            if (!AstWalk.HasAny(variable.Initializer,
                    static n => n is MemberReferenceExpression { MemberName: "Asm" }))
                continue;
            var declaredType = statement.Type.Annotation<ResolveResult>()?.Type;
            IType? candidate = null;
            var memberNames = new HashSet<string>(StringComparer.Ordinal);
            var uses = 0;
            var proven = true;
            foreach (var id in AstWalk.Collect<IdentifierExpression>(body))
            {
                if (id.Identifier != variable.Name) continue;
                uses++;
                if (id.Parent is not MemberReferenceExpression member
                    || !ReferenceEquals(member.Target, id))
                {
                    proven = false;
                    break;
                }
                memberNames.Add(member.MemberName);
                if (member.Annotation<MemberResolveResult>()?.Member?.DeclaringType is { } declaring)
                {
                    if (candidate is null) candidate = declaring;
                    else if (!candidate.Equals(declaring)) { proven = false; break; }
                }
            }
            if (!proven || uses == 0) continue;
            if (candidate is null && compilation is not null && variable.Name.Length > 0)
            {
                // The member did not bind on the proxy type, so no annotation
                // survives. The slot name is the evidence: a unique type of
                // that name (capitalized) carrying every used member, while
                // the declared proxy type carries none of them.
                var typeName = char.ToUpperInvariant(variable.Name[0]) + variable.Name[1..];
                var matches = compilation.Modules
                    .SelectMany(m => m.TypeDefinitions)
                    .Where(t => t.Name == typeName
                        && memberNames.All(n => t.GetMembers(m => m.Name == n).Any()))
                    .Take(2).ToList();
                if (matches.Count == 1
                    && (declaredType is null
                        || !memberNames.Any(n => declaredType.GetMembers(m => m.Name == n).Any())))
                    candidate = matches[0];
            }
            if (candidate is null
                || (declaredType is not null && candidate.Equals(declaredType)))
                continue;
            var typeBuilder = new TypeSystemAstBuilder { AlwaysUseGlobal = true };
            statement.Type = typeBuilder.ConvertType(candidate);
            reinterpret.TypeArguments.Clear();
            reinterpret.TypeArguments.Add(typeBuilder.ConvertType(candidate));
            Diagnostics.ShapeCounters.Hit("placeholder-local:retype-declaring-type");
        }
    }

    /// <summary>
    /// Widens such a local to <c>IEnumerator</c> when a store into it is a call (the caller's real shape) and it is
    /// never used as a member receiver or a cast operand — the two uses that need the machine type itself.
    /// A factory store wrapped in a cast to the machine type itself counts too: the cast is the
    /// lifter narrowing the interface value to the slot it typed, and widening drops it.
    /// </summary>
    private static void WidenEnumeratorLocals(EntityDeclaration method, HashSet<string> machines)
    {
        var body = (method as MethodDeclaration)?.Body
            ?? (method as ConstructorDeclaration)?.Body
            ?? (method as DestructorDeclaration)?.Body;
        if (body is null) return;

        foreach (var statement in AstWalk.Collect<VariableDeclarationStatement>(body))
        {
            var declared = TypeName(statement.Type);
            if (declared is null || !(machines.Contains(declared) || IsStateMachineName(declared))) continue;
            foreach (var variable in statement.Variables)
            {
                var name = variable.Name;
                bool IsFactoryStore(Expression? value) => value is InvocationExpression
                    || value is CastExpression cast
                        && TypeName(cast.Type) == declared
                        && UnwrapLocal(cast.Expression) is InvocationExpression;
                var storesCall = IsFactoryStore(variable.Initializer);
                foreach (var assignment in AstWalk.Collect<AssignmentExpression>(body))
                    if (assignment.Operator == AssignmentOperatorType.Assign
                        && assignment.Left is IdentifierExpression { Identifier: var left } && left == name
                        && IsFactoryStore(assignment.Right))
                    {
                        storesCall = true;
                        break;
                    }
                if (!storesCall) continue;

                var needsMachine = false;
                foreach (var id in AstWalk.Collect<IdentifierExpression>(body))
                {
                    if (id.Identifier != name) continue;
                    AstNode node = id;
                    while (node.Parent is ParenthesizedExpression paren) node = paren;
                    if (node.Parent is MemberReferenceExpression member && ReferenceEquals(member.Target, node)) { needsMachine = true; break; }
                    if (node.Parent is CastExpression cast && ReferenceEquals(cast.Expression, node)) { needsMachine = true; break; }
                }
                if (needsMachine) continue;

                statement.Type = new SimpleType("IEnumerator");
                // The narrowing cast on a factory store and a default(machine)
                // initializer name the slot type the lifter chose, not the value:
                // both go with the widening so no machine spelling remains.
                if (variable.Initializer is CastExpression initCast
                    && TypeName(initCast.Type) == declared
                    && UnwrapLocal(initCast.Expression) is InvocationExpression)
                    variable.Initializer = initCast.Expression.Detach();
                else if (variable.Initializer is DefaultValueExpression defaultInit
                    && defaultInit.Type is not null && TypeName(defaultInit.Type) == declared)
                    defaultInit.Type = new SimpleType("IEnumerator");
                foreach (var assignment in AstWalk.Collect<AssignmentExpression>(body))
                    if (assignment.Operator == AssignmentOperatorType.Assign
                        && assignment.Left is IdentifierExpression { Identifier: var target } && target == name
                        && assignment.Right is CastExpression storeCast
                        && TypeName(storeCast.Type) == declared
                        && UnwrapLocal(storeCast.Expression) is InvocationExpression)
                        assignment.Right = storeCast.Expression.Detach();
                break;
            }
        }
    }

    private static void ApplyToBody(EntityDeclaration method, HashSet<string> memberNames)
    {
        var body = (method as MethodDeclaration)?.Body
            ?? (method as ConstructorDeclaration)?.Body
            ?? (method as DestructorDeclaration)?.Body;
        if (body is null) return;

        var parameterNames = new HashSet<string>(StringComparer.Ordinal);
        IEnumerable<ParameterDeclaration> parameters = method switch
        {
            MethodDeclaration md => md.Parameters,
            ConstructorDeclaration cd => cd.Parameters,
            _ => Array.Empty<ParameterDeclaration>(),
        };
        foreach (var p in parameters)
            if (p.Name is { } name) parameterNames.Add(name);

        var declarations = new Dictionary<string, List<VariableDeclarationStatement>>(StringComparer.Ordinal);
        foreach (var vds in AstWalk.Collect<VariableDeclarationStatement>(body))
            foreach (var v in vds.Variables)
            {
                if (!declarations.TryGetValue(v.Name, out var list))
                    declarations[v.Name] = list = [];
                list.Add(vds);
            }

        var writes = new Dictionary<string, List<AssignmentExpression>>(StringComparer.Ordinal);
        foreach (var assignment in AstWalk.Collect<AssignmentExpression>(body))
        {
            if (assignment.Operator != AssignmentOperatorType.Assign) continue;
            if (assignment.Left is not IdentifierExpression id) continue;
            if (!writes.TryGetValue(id.Identifier, out var list))
                writes[id.Identifier] = list = [];
            list.Add(assignment);
        }

        foreach (var (name, declared) in declarations)
        {
            if (declared.Count != 1) continue;
            if (memberNames.Contains(name) || parameterNames.Contains(name)) continue;
            var statement = declared[0];
            var variable = statement.Variables.First();
            var declaredName = TypeName(statement.Type);
            if (declaredName is null || declaredName == "var") continue;

            // Signal A: a store that casts to the narrower type, and no store that casts to anything else.
            string? narrow = null;
            var ambiguous = false;
            foreach (var write in writes.GetValueOrDefault(name) ?? [])
            {
                if (write.Right is not CastExpression cast) continue;
                var castName = TypeName(cast.Type);
                if (castName is null) continue;
                if (narrow is null) narrow = castName;
                else if (narrow != castName) ambiguous = true;
            }
            if (narrow is null || ambiguous || narrow == declaredName) continue;
            if (statement.Type is PrimitiveType) continue;

            // Signal B: some slot requires the narrower type.
            if (!RequiresType(body, narrow, name)) continue;

            var narrowType = (AstType)((CastExpression)(writes[name].First(w => w.Right is CastExpression c && TypeName(c.Type) == narrow)).Right).Type.Clone();
            statement.Type = (AstType)narrowType.Clone();

            if (variable.Initializer is { } init && init is not NullReferenceExpression and not DefaultValueExpression)
            {
                var value = init.Detach();
                variable.Initializer = new CastExpression((AstType)narrowType.Clone(), value);
            }

            foreach (var write in writes[name])
            {
                if (write.Right is CastExpression c && TypeName(c.Type) == narrow) continue;
                if (write.Right is NullReferenceExpression or DefaultValueExpression) continue;
                var value = write.Right.Detach();
                write.Right = new CastExpression((AstType)narrowType.Clone(), value);
            }
        }
    }

    /// <summary>True when a declaration or assignment of the narrower type is initialized from <paramref name="name"/>.</summary>
    private static bool RequiresType(BlockStatement body, string typeName, string name)
    {
        foreach (var v in AstWalk.Collect<VariableInitializer>(body))
        {
            if (v.Parent is not VariableDeclarationStatement statement) continue;
            if (TypeName(statement.Type) != typeName) continue;
            if (v.Initializer is IdentifierExpression { Identifier: var id } && id == name) return true;
        }
        return false;
    }

    internal static void RetargetStateMachineInterfaceLocals(SyntaxTree tree, ICompilation? compilation)
    {
        foreach (var method in AstWalk.Collect<MethodDeclaration>(tree))
        {
            if (method.Body is null) continue;
            RetargetDelegateLocalsFromField(method);
            if (compilation is null) continue;
            var ns = method.Ancestors.OfType<NamespaceDeclaration>().FirstOrDefault()?.Name ?? "";
            RetargetDowncastInitializers(method, compilation, ns);
            foreach (var decl in method.Body.Descendants.OfType<VariableDeclarationStatement>())
            {
                if (decl.Variables.Count != 1) continue;
                var variable = decl.Variables.Single();
                if (variable.Initializer is null) continue;
                var declared = CompileFixups.TypeFromPrinted(decl.Type, compilation, ns);
                if (declared is null) continue;
                var isLoose = declared.Kind is TypeKind.Interface or TypeKind.TypeParameter
                    || declared.IsKnownType(KnownTypeCode.Object);
                if (!isLoose) continue;
                var name = variable.Name;
                var accesses = method.Body.Descendants.OfType<MemberReferenceExpression>()
                    .Where(mr => mr.Target is IdentifierExpression id && id.Identifier == name)
                    .ToList();
                if (accesses.Count == 0) continue;
                var accessedNames = accesses.Select(mr => mr.MemberName).Distinct().ToList();
                static bool HasMember(IType type, string printedName) =>
                    type.GetMembers(m => m.Name == printedName
                        || IdentifierEscaper.Escape(m.Name) == printedName).Any();
                if (accessedNames.All(member => HasMember(declared, member))) continue;
                if (variable.Initializer is not InvocationExpression init) continue;
                var receiver = init.Target switch
                {
                    MemberReferenceExpression mr => CompileFixups.UnwrapParens(mr.Target),
                    PointerReferenceExpression pr => CompileFixups.UnwrapParens(pr.Target),
                    _ => null,
                };
                // A bare call (`IEnumerator routine = Build(); routine.__4__this`)
                // is an implicit-this call: the machine is nested in the
                // enclosing type, exactly as for `this.Build()`. Prove that
                // spelling before treating it as one: the name must be an
                // instance method of the enclosing type (matching arity, not
                // shadowed by a local or parameter delegate), and the local
                // must never be reassigned or passed by reference, so the
                // narrowed declaration only ever holds this call's machine.
                string? bareMethodName = null;
                if (init.Target is IdentifierExpression bare)
                {
                    if (!IsImplicitThisMachineCall(method, bare.Identifier, init.Arguments.Count, name))
                        continue;
                    bareMethodName = bare.Identifier;
                }
                IType? receiverType = null;
                if (bareMethodName is not null)
                    receiverType = method.GetParent<TypeDeclaration>()?.GetSymbol() as IType;
                else if (receiver is CastExpression cast)
                    receiverType = CompileFixups.TypeFromPrinted(cast.Type, compilation, ns);
                else if (receiver is IdentifierExpression rid)
                {
                    var receiverDecl = method.Body.Descendants.OfType<VariableDeclarationStatement>()
                        .FirstOrDefault(v => v.Variables.Any(x => x.Name == rid.Identifier));
                    if (receiverDecl is not null)
                        receiverType = CompileFixups.TypeFromPrinted(receiverDecl.Type, compilation, ns);
                }
                else if (receiver is ThisReferenceExpression or BaseReferenceExpression)
                    receiverType = method.GetParent<TypeDeclaration>()?.GetSymbol() as IType;
                if (receiverType is null) continue;
                var candidates = receiverType.GetNestedTypes(_ => true, GetMemberOptions.IgnoreInheritedMembers)
                    .Select(t => t.GetDefinition())
                    .Where(t => t is not null)
                    .Select(t => t!)
                    .Where(t => t.GetAllBaseTypes().Any(b => b.Equals(declared) || b.FullName == declared.FullName))
                    .Where(t => t.GetFields(f => f.Name is "__4__this" or "<>4__this").Any())
                    .Where(t => accessedNames.All(member => HasMember(t, member)))
                    .ToList();
                var calledName = bareMethodName
                    ?? (init.Target is MemberReferenceExpression targetMr ? targetMr.MemberName : null);
                if (candidates.Count > 1 && calledName is not null)
                    candidates = candidates.Where(t => IsMachineForMethod(t.Name, calledName)).ToList();
                if (candidates.Count != 1) continue;
                var candidateAst = new TypeSystemAstBuilder { AlwaysUseGlobal = true }.ConvertType(candidates[0]);
                foreach (var id in candidateAst.Descendants.OfType<Identifier>())
                    id.Name = IdentifierEscaper.Escape(id.Name);
                decl.Type = candidateAst;
                variable.Initializer = new CastExpression(candidateAst.Clone(), variable.Initializer.Detach());
            }
        }
    }

    /// <summary>
    /// The compiler names an iterator/async machine for method <c>M</c>
    /// <c>&lt;M&gt;d__N</c> (printed <c>_M_d__N</c> after escaping). Matching
    /// that whole prefix, rather than a substring, keeps <c>Get</c> from
    /// claiming the machine of <c>GetDetails</c>.
    /// </summary>
    private static bool IsMachineForMethod(string typeName, string methodName) =>
        typeName.StartsWith($"<{methodName}>d__", StringComparison.Ordinal)
        || typeName.StartsWith($"_{methodName}_d__", StringComparison.Ordinal)
        // Explicit-interface iterators embed the qualified name:
        // `<Ns.IFace.M>d__N` (printed with underscores for the brackets).
        || typeName.Contains($".{methodName}>d__", StringComparison.Ordinal)
        || typeName.Contains($".{methodName}_d__", StringComparison.Ordinal);

    /// <summary>
    /// Proof for the bare-call spelling in
    /// <see cref="RetargetStateMachineInterfaceLocals"/>: an instance method
    /// of that name and arity is declared on the enclosing type, no local or
    /// parameter shadows the name (a delegate variable would make the call
    /// someone else's), and the interface local is never reassigned or
    /// passed by reference after its initializer.
    /// </summary>
    private static bool IsImplicitThisMachineCall(
        MethodDeclaration method, string calledName, int argumentCount, string localName)
    {
        if (method.Body is null) return false;
        if (method.Parameters.Any(p => p.Name == calledName)) return false;
        if (method.Body.Descendants.OfType<VariableDeclarationStatement>()
            .Any(v => v.Variables.Any(x => x.Name == calledName))) return false;
        if (method.Body.Descendants.OfType<AssignmentExpression>()
            .Any(a => a.Left is IdentifierExpression id && id.Identifier == localName)) return false;
        if (method.Body.Descendants.OfType<DirectionExpression>()
            .Any(d => d.Expression is IdentifierExpression id && id.Identifier == localName)) return false;
        var owner = method.GetParent<TypeDeclaration>();
        if (owner is null) return false;
        return owner.Members.OfType<MethodDeclaration>().Any(m =>
            m.Name == calledName
            && m.Parameters.Count == argumentCount
            && (m.Modifiers & Modifiers.Static) == 0);
    }

    /// <summary>
    /// A local delegate declared with a narrower return type than the display-class field it is
    /// initialized from and assigned back to. The field is the only value the local ever holds,
    /// so retarget the declaration to the field's delegate type when the shape proves exactly that.
    /// </summary>
    private static void RetargetDelegateLocalsFromField(MethodDeclaration method)
    {
        if (method.Body is null) return;
        foreach (var decl in method.Body.Descendants.OfType<VariableDeclarationStatement>())
        {
            if (decl.Variables.Count != 1) continue;
            var variable = decl.Variables.Single();
            if (variable.Initializer is not MemberReferenceExpression fieldAccess) continue;
            var fieldType = FindNestedFieldType(method, fieldAccess);
            if (fieldType is null) continue;
            if (!TryDelegateParts(decl.Type, out var delegateName, out var parameterTypes, out var returnType)
                || !TryDelegateParts(fieldType, out var fieldDelegateName, out var fieldParameterTypes, out var fieldReturnType)
                || delegateName != fieldDelegateName || returnType == fieldReturnType
                || !parameterTypes.SequenceEqual(fieldParameterTypes))
                continue;
            var writes = method.Body.Descendants.OfType<AssignmentExpression>()
                .Where(a => a.Operator == AssignmentOperatorType.Assign
                    && a.Left is IdentifierExpression id && id.Identifier == variable.Name).ToList();
            if (writes.Count == 0 || writes.Any(a => !IsAssignmentToSameMember(a.Right, fieldAccess))) continue;
            decl.Type = fieldType.Clone();
        }
    }

    private static AstType? FindNestedFieldType(MethodDeclaration method, MemberReferenceExpression fieldAccess)
    {
        var targetName = fieldAccess.Target switch
        {
            IdentifierExpression id => id.Identifier,
            TypeReferenceExpression tre => TypeName(tre.Type),
            _ => null,
        };
        if (string.IsNullOrEmpty(targetName)) return null;
        var owner = method.Ancestors.OfType<TypeDeclaration>().FirstOrDefault();
        if (owner is null) return null;
        foreach (var nested in owner.Descendants.OfType<TypeDeclaration>().Where(t => t.Name == targetName))
            foreach (var field in nested.Members.OfType<FieldDeclaration>())
                if (field.Variables.Any(v => v.Name == fieldAccess.MemberName) && field.Variables.Count == 1)
                    return field.ReturnType;
        return null;
    }

    private static bool IsAssignmentToSameMember(Expression rhs, MemberReferenceExpression fieldAccess)
    {
        return UnwrapLocal(rhs) is AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: var left }
            && UnwrapLocal(left) is MemberReferenceExpression leftMember
            && leftMember.MemberName == fieldAccess.MemberName
            && leftMember.Target.ToString() == fieldAccess.Target.ToString();
    }

    private static bool TryDelegateParts(AstType type, out string? delegateName, out List<string> parameterTypes, out string? returnType)
    {
        delegateName = null;
        parameterTypes = [];
        returnType = null;
        string? name;
        AstNodeCollection<AstType> typeArgs;
        switch (type)
        {
            case SimpleType { TypeArguments.Count: > 0 } st:
                name = st.Identifier;
                typeArgs = st.TypeArguments;
                break;
            case MemberType { TypeArguments.Count: > 0 } mt:
                name = mt.MemberName;
                typeArgs = mt.TypeArguments;
                break;
            default:
                return false;
        }
        var args = typeArgs.Select(a => a.ToString()).ToList();
        switch (name)
        {
            case "Action":
                delegateName = name;
                parameterTypes = args;
                returnType = "void";
                return true;
            case "Func" when args.Count >= 2:
                delegateName = name;
                parameterTypes = args.GetRange(0, args.Count - 1);
                returnType = args[^1];
                return true;
            case "Predicate" when args.Count == 1:
                delegateName = name;
                parameterTypes = [args[0]];
                returnType = "bool";
                return true;
            case "Comparison" when args.Count == 1:
                delegateName = name;
                parameterTypes = [args[0], args[0]];
                returnType = "int";
                return true;
            case "Converter" when args.Count == 2:
                delegateName = name;
                parameterTypes = [args[0]];
                returnType = args[1];
                return true;
            default:
                return false;
        }
    }

    /// <summary>
    /// An explicit downcast from an interface/base-typed element initializer to a class local is
    /// legal C# only with a cast; the erased source loses it and leaves CS0266.
    /// </summary>
    private static void RetargetDowncastInitializers(MethodDeclaration method, ICompilation compilation, string ns)
    {
        if (method.Body is null) return;
        foreach (var decl in method.Body.Descendants.OfType<VariableDeclarationStatement>())
        {
            if (decl.Variables.Count != 1) continue;
            var variable = decl.Variables.Single();
            if (variable.Initializer is null || variable.Initializer is NullReferenceExpression) continue;
            var declared = CompileFixups.TypeFromPrinted(decl.Type, compilation, ns);
            if (declared is null || declared.Kind != TypeKind.Class || declared.IsKnownType(KnownTypeCode.Object)) continue;
            if (variable.Initializer is CastExpression existingCast
                && (existingCast.Type.Annotation<TypeResolveResult>()?.Type
                    ?? CompileFixups.TypeFromPrinted(existingCast.Type, compilation, ns)) is { } existingTarget
                && existingTarget.Equals(declared))
                continue;
            var source = DowncastSourceType(variable.Initializer, method, compilation, ns);
            if (source is null || source.Equals(declared)) continue;
            if (!CompilePatterns.IsStrictDerivedType(declared, source)) continue;
            variable.Initializer = new CastExpression(decl.Type.Clone(), variable.Initializer.Detach());
        }
    }

    private static IType? DowncastSourceType(Expression init, MethodDeclaration method, ICompilation compilation, string ns)
    {
        if (init.Annotation<ResolveResult>()?.Type is { Kind: not TypeKind.Unknown } annotated) return annotated;
        if (init.Annotation<LocalResolveResult>()?.Type is { Kind: not TypeKind.Unknown } localAnnotated) return localAnnotated;
        if (init is IndexerExpression access)
        {
            var targetType = access.Target?.Annotation<ResolveResult>()?.Type
                ?? access.Target?.Annotation<LocalResolveResult>()?.Type;
            if (targetType is null && access.Target is IdentifierExpression id)
            {
                var targetDecl = method.Body?.Descendants.OfType<VariableDeclarationStatement>()
                    .FirstOrDefault(v => v.Variables.Any(x => x.Name == id.Identifier));
                if (targetDecl is not null) targetType = CompileFixups.TypeFromPrinted(targetDecl.Type, compilation, ns);
            }
            if (targetType is ArrayType array) return array.ElementType;
            if (targetType is not null)
            {
                var indexer = targetType.GetProperties(p => (p.IsIndexer || p.Name == "Item") && p.Parameters.Count == 1).FirstOrDefault();
                if (indexer is not null)
                {
                    var result = indexer.ReturnType;
                    if (result is ITypeParameter tp && targetType is ParameterizedType pt && tp.Index < pt.TypeArguments.Count)
                        result = pt.TypeArguments[tp.Index];
                    return result;
                }
            }
        }
        if (init is MemberReferenceExpression mr)
        {
            var field = (mr.Annotation<MemberResolveResult>()?.Member ?? mr.GetSymbol()) as IField;
            if (field is not null) return field.ReturnType;
        }
        if (init is InvocationExpression invocation)
        {
            var invoked = (invocation.Annotation<InvocationResolveResult>()?.Member ?? invocation.Target.GetSymbol()) as IMethod;
            if (invoked is not null) return invoked.ReturnType;
        }
        return null;
    }

    private static Expression UnwrapLocal(Expression e) => e is ParenthesizedExpression p ? UnwrapLocal(p.Expression) : e;

    internal static void RewriteStateMachineBackPointerReads(SyntaxTree tree, ICompilation? compilation)
    {
        AstWalk.ForEachNode(tree, n =>
        {
            if (n is not MemberReferenceExpression { MemberName: "<>4__this" or "__4__this" } mr) return;
            if (mr.Parent is AssignmentExpression { Left: var left } && left == mr) return;
            if (mr.Target is ThisReferenceExpression or BaseReferenceExpression) return;
            if (mr.GetParent<TypeDeclaration>() is not { } owner) return;
            if (!owner.Members.OfType<FieldDeclaration>().Any(f => f.Variables.Any(v => v.Name == mr.MemberName))) return;
            if (!CompileFixups.IsInterfaceTypedLocal(mr.Target, compilation)) return;
            mr.Target = new ThisReferenceExpression();
        });
    }

    private static string? TypeName(AstType type) => type switch
    {
        SimpleType st => st.Identifier,
        MemberType mt => mt.MemberName,
        PrimitiveType pt => pt.Keyword,
        _ => null,
    };
}
