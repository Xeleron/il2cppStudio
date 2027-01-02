using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;

using Il2CppStudio.Core.Decompilation.Transforms.Hygiene;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>
/// Compile hygiene for the exported project:
/// <list type="bullet">
/// <item>members whose bodies use pointer syntax (native fallbacks such as <c>out *(T*)…</c>) get the <c>unsafe</c> modifier;</item>
/// <item>a type name that exists in more than one imported namespace (<c>Random</c>: UnityEngine and System) is fully
/// qualified, using the decompiler's own resolution of which type was meant.</item>
/// </list>
/// </summary>
public static class CompileHygiene
{
    public static void Apply(SyntaxTree tree) => Apply(tree, AstWalk.ScanFlags(tree));

    internal static void Apply(SyntaxTree tree, in TreeFlags flags,
        LanguageVersion languageVersion = LanguageVersion.Latest)
    {
        InteropTypeRepair.Apply(tree);
        PrimaryConstructorMerge.Apply(tree, languageVersion);
        DuplicateSignatureRemoval.Apply(tree);
        if (flags.HasBodies)
            CleanSelfAssignsAndParentheses(tree);
        MarkUnsafe(tree, flags, languageVersion);
        if (flags.HasUsingDeclarations)
            QualifyAmbiguous(tree);
    }

    private static void CleanSelfAssignsAndParentheses(SyntaxTree tree)
    {
        var parens = new List<ParenthesizedExpression>();
        var selfAssignStmts = new List<ExpressionStatement>();
        var selfInitDecls = new List<VariableDeclarationStatement>();

        AstWalk.ForEachNode(tree, n =>
        {
            switch (n)
            {
                case ParenthesizedExpression p when p.Parent is IfElseStatement or WhileStatement or DoWhileStatement && p.Slot == Slots.Condition:
                    parens.Add(p);
                    break;
                case ExpressionStatement { Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign } a } s
                    when a.Left is ThisReferenceExpression && a.Right is ThisReferenceExpression
                        || a.Left is IdentifierExpression l && a.Right is IdentifierExpression r && l.Identifier == r.Identifier
                        || a.Left is IdentifierExpression l2 && a.Right is DirectionExpression { Expression: IdentifierExpression r2 } && l2.Identifier == r2.Identifier:
                    selfAssignStmts.Add(s);
                    break;
                case VariableDeclarationStatement { Variables.Count: 1 } decl:
                {
                    var v = decl.Variables.Single();
                    if (v.Initializer is IdentifierExpression id && id.Identifier == v.Name)
                        selfInitDecls.Add(decl);
                    break;
                }
            }
        });

        foreach (var p in parens)
            p.ReplaceWith(p.Expression.Detach());
        foreach (var s in selfAssignStmts)
            s.Remove();
        foreach (var decl in selfInitDecls)
        {
            var v = decl.Variables.Single();
            TypeDeclaration? owner = null;
            for (AstNode? a = decl.Parent; a is not null; a = a.Parent)
                if (a is TypeDeclaration td) { owner = td; break; }
            var hasMember = false;
            if (owner is not null)
            {
                foreach (var m in owner.Members)
                {
                    if (m is FieldDeclaration f && f.Variables.Any(fv => fv.Name == v.Name)
                        || m is PropertyDeclaration prop && prop.Name == v.Name)
                    {
                        hasMember = true;
                        break;
                    }
                }
            }
            v.Initializer = hasMember
                ? new MemberReferenceExpression(new ThisReferenceExpression(), v.Name)
                : new DefaultValueExpression(decl.Type.Clone());
        }
    }

    private static void MarkUnsafe(SyntaxTree tree, in TreeFlags flags,
        LanguageVersion languageVersion = LanguageVersion.Latest)
    {
        var members = AstWalk.Collect<EntityDeclaration>(tree);
        if (members.Count == 0) return;

        Dictionary<TypeDeclaration, HashSet<string>>? ptrFieldsByType = null;
        if (flags.HasPointerField)
        {
            ptrFieldsByType = [];
            foreach (var member in members)
            {
                // Pointer fields and fixed-size buffers both make a use of the
                // field require an unsafe context; the buffer declaration is a
                // distinct node whose element type is not a pointer type, so
                // collecting only pointer fields missed every buffer use.
                if (member.Parent is not TypeDeclaration owner)
                    continue;
                IEnumerable<string>? names = member switch
                {
                    FieldDeclaration f when f.ReturnType is ComposedType { PointerRank: > 0 } =>
                        f.Variables.Select(v => v.Name),
                    FixedFieldDeclaration ff => ff.Variables.Select(v => v.Name),
                    _ => null,
                };
                if (names is null)
                    continue;
                if (!ptrFieldsByType.TryGetValue(owner, out var set))
                    ptrFieldsByType[owner] = set = new HashSet<string>(StringComparer.Ordinal);
                foreach (var name in names) set.Add(name);
            }
        }

        foreach (var member in members)
        {
            if (member is not (MethodDeclaration or ConstructorDeclaration or PropertyDeclaration or OperatorDeclaration or IndexerDeclaration or DestructorDeclaration))
                continue;

            var hasUnsafeMod = member.Modifiers.HasFlag(Modifiers.Unsafe);
            if (!flags.HasPointerSyntax && !flags.HasYield && !hasUnsafeMod)
                continue;

            if (flags.HasYield && AstWalk.HasAny(member, static n => n is YieldReturnStatement or YieldBreakStatement))
            {
                SafeIteratorReads(member, CSharpLanguageVersions.Normalize(languageVersion) < LanguageVersion.CSharp13_0
                    && !EnvSwitches.IsOn(EnvSwitches.NoIteratorLangVersionGate));
                continue;
            }

            HashSet<string>? ptrFields = null;
            if (ptrFieldsByType is not null && member.Parent is TypeDeclaration ownerTd)
                ptrFieldsByType.TryGetValue(ownerTd, out ptrFields);

            var usesPointers = UsesPointers(member, ptrFields);
            if (usesPointers && member.Parent is not TypeDeclaration { } owner2)
                member.Modifiers |= Modifiers.Unsafe;
            else if (usesPointers && !member.GetParent<TypeDeclaration>()!.Modifiers.HasFlag(Modifiers.Unsafe))
                member.Modifiers |= Modifiers.Unsafe;
            else if (!usesPointers && hasUnsafeMod)
                member.Modifiers &= ~Modifiers.Unsafe;
        }
    }

    public static void RefreshUnsafe(SyntaxTree tree, LanguageVersion languageVersion = LanguageVersion.Latest) =>
        MarkUnsafe(tree, AstWalk.ScanFlags(tree), languageVersion);

    private static bool UsesPointers(AstNode member, HashSet<string>? ptrFields)
    {
        return AstWalk.HasAny(member, n =>
            n is PointerReferenceExpression || n is ComposedType { PointerRank: > 0 } || n is FixedStatement
            || n is InvocationExpression { Target: MemberReferenceExpression { MemberName: "AsPointer" } }
            || n is UnaryOperatorExpression { Operator: UnaryOperatorType.Dereference or UnaryOperatorType.AddressOf }
            || (n is Expression e && e.Annotation<ResolveResult>()?.Type.Kind == TypeKind.Pointer)
            || (ptrFields is not null && (n is IdentifierExpression id && ptrFields.Contains(id.Identifier)
                                          || n is MemberReferenceExpression mr && ptrFields.Contains(mr.MemberName))));
    }

    /// <summary><c>((T*)a)-&gt;f</c> → <c>NativeIntrinsics.Reinterpret&lt;T&gt;(a).f</c>; <c>*(T*)a</c> (read) → <c>NativeIntrinsics.Reinterpret&lt;T&gt;(a)</c>.</summary>
    private static void SafeIteratorReads(EntityDeclaration member, bool belowCSharp13 = false)
    {
        member.Modifiers &= ~Modifiers.Unsafe;
        if (belowCSharp13)
        {
            // An unsafe block whose body uses no pointer syntax is redundant
            // and illegal in an iterator below C# 13; unwrap it. Blocks that
            // do use pointers stay visible for the compiler to report.
            foreach (var unsafeBlock in AstWalk.Collect<UnsafeStatement>(member))
            {
                if (unsafeBlock.Parent is not BlockStatement parent
                    || unsafeBlock.GetParent<LambdaExpression>() is not null
                    || unsafeBlock.GetParent<LocalFunctionDeclarationStatement>() is not null
                    || UsesPointers(unsafeBlock.Body, null))
                    continue;
                foreach (var statement in unsafeBlock.Body.Statements.ToList())
                {
                    statement.Remove();
                    parent.Statements.InsertBefore(unsafeBlock, statement);
                }
                unsafeBlock.Remove();
                Diagnostics.ShapeCounters.Hit("iterator-langversion:respell:redundant-unsafe-late");
            }
        }
        var ptrRefs = AstWalk.Collect<PointerReferenceExpression>(member);
        foreach (var p in ptrRefs)
            if (Unwrap(p.Target) is CastExpression { Type: ComposedType { PointerRank: 1 } ct } cast)
                p.ReplaceWith(new MemberReferenceExpression(Reinterpret(ct, cast.Expression.Detach()), p.MemberName));
        var derefs = new List<UnaryOperatorExpression>();
        AstWalk.Collect<UnaryOperatorExpression>(member, static u => u.Operator == UnaryOperatorType.Dereference, derefs);
        foreach (var u in derefs)
            if (Unwrap(u.Expression) is CastExpression { Type: ComposedType { PointerRank: 1 } ct } cast
                && u.Parent is not DirectionExpression && !(u.Parent is AssignmentExpression a && a.Left == u))
                u.ReplaceWith(Reinterpret(ct, cast.Expression.Detach()));
        foreach (var statement in AstWalk.Collect<Statement>(member, s => s is ExpressionStatement or ReturnStatement or VariableDeclarationStatement))
        {
            // Unsafe blocks in iterators are C# 13; below that wrapping only
            // trades one compile error for another. Leave the shape visible.
            if (belowCSharp13) break;
            if (statement.Parent is not BlockStatement block || statement.GetParent<UnsafeStatement>() is not null
                || !UsesPointers(statement, null))
                continue;
            if (statement is VariableDeclarationStatement vds)
            {
                // A local must keep its scope: declare it outside the unsafe block and assign its
                // pointer-using initializer inside. A pointer-typed local or multi-variable
                // declaration cannot be split without changing its meaning.
                if (vds.Variables.Count != 1 || vds.Type is ComposedType { PointerRank: > 0 }
                    || UsesPointers(vds.Type, null))
                    continue;
                var variable = vds.Variables.Single();
                if (variable.Initializer is null || !UsesPointers(variable.Initializer, null)) continue;
                var outer = new VariableDeclarationStatement(vds.Type.Clone(), variable.Name);
                var assignment = new UnsafeStatement
                {
                    Body = new BlockStatement
                    {
                        new ExpressionStatement(new AssignmentExpression(
                            new IdentifierExpression(variable.Name), variable.Initializer.Detach()))
                    }
                };
                block.Statements.InsertBefore(statement, outer);
                block.Statements.InsertBefore(statement, assignment);
                statement.Remove();
                continue;
            }
            // C# 13 allows isolated unsafe blocks in iterators. Keep the pointer operation within the
            // statement, with any yields and locals referenced by a resume arm in their existing scope.
            var unsafeBlock = new UnsafeStatement { Body = new BlockStatement() };
            block.Statements.InsertBefore(statement, unsafeBlock);
            unsafeBlock.Body.Add(statement.Detach());
        }
        if (AstWalk.HasAny(member, static n => n is ComposedType { PointerRank: > 0 }))
        {
            if (belowCSharp13)
                Diagnostics.ShapeCounters.Hit("iterator-langversion:late-mint");
            else
                member.Modifiers |= Modifiers.Unsafe;   // remaining pointer syntax (writes / out args): report via the compiler, unchanged
        }
    }

    private static Expression Unwrap(Expression e) => e is ParenthesizedExpression p ? Unwrap(p.Expression) : e;

    private static Expression Reinterpret(ComposedType pointerType, Expression address) =>
        NativeIntrinsicsAst.Reinterpret(pointerType.BaseType.Clone(), address);

    private static void QualifyAmbiguous(SyntaxTree tree)
    {
        var nsList = AstWalk.Collect<UsingDeclaration>(tree);
        if (nsList.Count < 2) return;
        var nsSet = new HashSet<string>(nsList.Count, StringComparer.Ordinal);
        foreach (var u in nsList) nsSet.Add(u.Namespace);
        if (nsSet.Count < 2) return;

        var hasVideoClash = nsSet.Contains("UnityEngine.Video") && nsSet.Contains("UnityEngine.Switch");
        var hasIoLinq = nsSet.Contains("System.IO") && nsSet.Contains("System.Linq");

        var ids = new List<IdentifierExpression>();
        var simpleTypes = new List<SimpleType>();
        var toArrayCalls = hasIoLinq ? new List<InvocationExpression>() : null;

        AstWalk.ForEachNode(tree, n =>
        {
            switch (n)
            {
                case IdentifierExpression id when id.Parent is MemberReferenceExpression mr && mr.Target == id:
                    ids.Add(id);
                    break;
                case SimpleType st:
                    simpleTypes.Add(st);
                    break;
                case InvocationExpression inv when toArrayCalls is not null && inv.Arguments.Count == 0
                    && inv.Target is MemberReferenceExpression { MemberName: "ToArray" } mr2 && !mr2.TypeArguments.Any()
                    && inv.Annotation<InvocationResolveResult>()?.Member is IMethod
                        { IsExtensionMethod: true, DeclaringType.FullName: "System.Linq.Enumerable" }:
                    toArrayCalls.Add(inv);
                    break;
            }
        });

        Dictionary<NamespaceDeclaration, string>? encNsCache = null;
        string GetEnclosingNamespace(AstNode node)
        {
            for (var p = node.Parent; p is not null; p = p.Parent)
            {
                if (p is not NamespaceDeclaration nsDecl) continue;
                encNsCache ??= [];
                if (encNsCache.TryGetValue(nsDecl, out var cached)) return cached;
                var parts = new List<string>(4);
                for (var cur = (AstNode?)nsDecl; cur is not null; cur = cur.Parent)
                    if (cur is NamespaceDeclaration nd) parts.Add(nd.Name);
                parts.Reverse();
                var full = string.Join('.', parts);
                encNsCache[nsDecl] = full;
                return full;
            }
            return "";
        }

        foreach (var id in ids)
        {
            if (!string.IsNullOrEmpty(id.Identifier) && KnownClashes.TryGetValue(id.Identifier, out var clash)
                && nsSet.Contains(clash.Namespace) && nsSet.Contains(clash.Other)
                && clash.Namespace is var cns
                && (id.Annotation<ICSharpCode.Decompiler.Semantics.ResolveResult>()?.Type is not { } it || it.Namespace == cns))
            {
                id.ReplaceWith(new TypeReferenceExpression(new MemberType(QualifierFor(cns), id.Identifier)));
                continue;
            }
            if (id.Annotation<TypeResolveResult>()?.Type.GetDefinition() is { DeclaringTypeDefinition: null } idDef
                && !string.IsNullOrEmpty(idDef.Namespace)
                && idDef.ParentModule?.Compilation is { } idComp)
            {
                var encNs = GetEnclosingNamespace(id);
                if (encNs != idDef.Namespace && !encNs.EndsWith("." + idDef.Namespace, StringComparison.Ordinal)
                    && TypeSystemCache.For(idComp).HasAmbiguousNamespace(idDef.Name, idDef.TypeParameterCount, idDef.Namespace, nsSet))
                    id.ReplaceWith(new TypeReferenceExpression(new MemberType(QualifierFor(idDef.Namespace), id.Identifier)));
            }
        }

        // Qualified spellings already in the tree (`UnityEngine.Color` on a field)
        // prove which same-named top-level type a bare name means when a nested
        // type of the enclosing type shadows it.
        var qualifiedCandidates = new Dictionary<string, HashSet<string>>(StringComparer.Ordinal);
        foreach (var mt in AstWalk.Collect<MemberType>(tree))
        {
            var segments = new List<string>();
            AstType? cursor = mt;
            while (cursor is MemberType member) { segments.Add(member.MemberName); cursor = member.Target; }
            if (cursor is not SimpleType { Identifier.Length: > 0 } root) continue;
            segments.Add(root.Identifier);
            segments.Reverse();
            if (segments.Count < 2) continue;
            var candidateNs = string.Join('.', segments.Take(segments.Count - 1));
            if (!nsSet.Contains(candidateNs)) continue;
            if (!qualifiedCandidates.TryGetValue(segments[^1], out var set))
                qualifiedCandidates[segments[^1]] = set = new HashSet<string>(StringComparer.Ordinal);
            set.Add(candidateNs);
        }

        foreach (var st in simpleTypes)
        {
            var resolved = st.Annotation<TypeResolveResult>()?.Type
                ?? (st.Parent as TypeReferenceExpression)?.Annotation<ICSharpCode.Decompiler.Semantics.ResolveResult>()?.Type
                ?? (st.Parent is FieldDeclaration fd && fd.ReturnType == st ? (fd.GetSymbol() ?? fd.Variables.FirstOrDefault()?.GetSymbol()) is IField f ? f.Type : null : null)
                ?? (st.Parent is PropertyDeclaration pd && pd.ReturnType == st && pd.GetSymbol() is IProperty p ? p.ReturnType : null)
                ?? (st.Parent is MethodDeclaration md && md.ReturnType == st && md.GetSymbol() is IMethod m ? m.ReturnType : null)
                ?? (st.Parent is ParameterDeclaration prm && prm.Type == st && prm.GetSymbol() is IParameter pr ? pr.Type : null)
                ?? (st.Parent is VariableDeclarationStatement vds && vds.Type == st && vds.Variables.FirstOrDefault()?.GetSymbol() is IVariable vr ? vr.Type : null)
                ?? (st.Parent is ObjectCreateExpression oce && oce.Type == st
                    ? oce.Annotation<ICSharpCode.Decompiler.Semantics.ResolveResult>()?.Type
                        ?? (oce.Parent is VariableInitializer { Parent: VariableDeclarationStatement vds2 }
                            ? vds2.Variables.FirstOrDefault()?.GetSymbol() is IVariable vr2 ? vr2.Type : vds2.Type.Annotation<TypeResolveResult>()?.Type
                            : null)
                        ?? (oce.Parent is AssignmentExpression ae2 && ae2.Right == oce ? ae2.Left.Annotation<ICSharpCode.Decompiler.Semantics.ResolveResult>()?.Type : null)
                    : null)
                ?? (st.Parent is DefaultValueExpression dve && dve.Type == st ? dve.Annotation<ICSharpCode.Decompiler.Semantics.ResolveResult>()?.Type : null)
                ?? (st.Parent is CastExpression ce && ce.Type == st ? ce.Annotation<ICSharpCode.Decompiler.Semantics.ResolveResult>()?.Type : null)
                ?? (st.Parent is TypeOfExpression toe && toe.Type == st ? toe.Type.Annotation<TypeResolveResult>()?.Type : null);
            // A nested type of the enclosing type shadows the top-level type of the
            // same name: `new Color(0f, 0f, 0f, 0.5f)` inside a type declaring a
            // private struct Color binds to the nested type, which has no such
            // constructor (CS1729). Qualify when resolution proves the top-level
            // type, or when the nested type cannot take the constructor arguments
            // and exactly one qualified spelling of the name exists in the tree.
            if (!string.IsNullOrEmpty(st.Identifier)
                && st.Ancestors.OfType<TypeDeclaration>().FirstOrDefault() is { } enclosingType
                && enclosingType.Members.OfType<TypeDeclaration>().FirstOrDefault(n => n.Name == st.Identifier) is { } nestedShadow)
            {
                string? shadowNs = null;
                if (resolved is { } shadowResolved
                    && shadowResolved.GetDefinition() is { DeclaringTypeDefinition: null } shadowDef
                    && shadowDef.Name == st.Identifier
                    && nsSet.Contains(shadowDef.Namespace))
                    shadowNs = shadowDef.Namespace;
                else if (resolved is null
                    && st.Parent is ObjectCreateExpression shadowCreate && shadowCreate.Type == st
                    && !nestedShadow.Members.OfType<ConstructorDeclaration>()
                        .Any(c => c.Parameters.Count == shadowCreate.Arguments.Count)
                    && !(shadowCreate.Arguments.Count == 0
                        && !nestedShadow.Members.OfType<ConstructorDeclaration>().Any())
                    && qualifiedCandidates.TryGetValue(st.Identifier, out var shadowCandidates)
                    && shadowCandidates.Count == 1)
                    shadowNs = shadowCandidates.Single();
                if (shadowNs is not null)
                {
                    var shadowQualified = new MemberType(QualifierFor(shadowNs), st.Identifier);
                    foreach (var arg in st.TypeArguments.ToList()) shadowQualified.TypeArguments.Add(arg.Detach());
                    st.ReplaceWith(shadowQualified);
                    continue;
                }
            }
            if (!string.IsNullOrEmpty(st.Identifier) && KnownClashes.TryGetValue(st.Identifier, out var clash)
                && nsSet.Contains(clash.Namespace) && nsSet.Contains(clash.Other)
                && (resolved is null || resolved.Namespace == clash.Namespace))
            {
                st.ReplaceWith(new MemberType(QualifierFor(clash.Namespace), st.Identifier));
                continue;
            }
            if (hasVideoClash && st.Identifier == "VideoPlayer")
            {
                var vns = resolved?.Namespace is { Length: > 0 } rns ? rns : "UnityEngine.Video";
                st.ReplaceWith(new MemberType(QualifierFor(vns), st.Identifier));
                continue;
            }
            if (resolved is not { } type || type.GetDefinition() is not { } def || def.DeclaringTypeDefinition is not null) continue;
            var compilation = def.ParentModule?.Compilation;
            if (compilation is null || string.IsNullOrEmpty(def.Namespace)) continue;
            var enclosingNs = GetEnclosingNamespace(st);
            if (enclosingNs == def.Namespace || enclosingNs.EndsWith("." + def.Namespace, StringComparison.Ordinal)) continue;
            if (!TypeSystemCache.For(compilation).HasAmbiguousNamespace(def.Name, def.TypeParameterCount, def.Namespace, nsSet)) continue;
            if (st.Identifier is not { } memberName) continue;
            var qualified = new MemberType(QualifierFor(def.Namespace), memberName) { IsDoubleColon = false };
            foreach (var arg in st.TypeArguments.ToList()) qualified.TypeArguments.Add(arg.Detach());
            st.ReplaceWith(qualified);
        }

        if (toArrayCalls is not null)
        {
            foreach (var inv in toArrayCalls)
            {
                if (inv.Parent is not null && inv.Target is MemberReferenceExpression mr)
                {
                    var linqEnum = new TypeReferenceExpression(new MemberType(new MemberType(new SimpleType("System"), "Linq"), "Enumerable"));
                    inv.ReplaceWith(new InvocationExpression(new MemberReferenceExpression(linqEnum, "ToArray"), mr.Target.Detach()));
                }
            }
        }
    }

    // Names declared by both an engine namespace and a BCL namespace that a
    // placeholder type can drag into the usings (an erased type spelled as a
    // numerics placeholder imports System.Numerics beside UnityEngine, making
    // every bare Vector3 ambiguous, CS0104). The engine type is the intended
    // binding unless resolution proves the BCL one.
    private static readonly Dictionary<string, (string Namespace, string Other)> KnownClashes = new()
    {
        ["Random"] = ("UnityEngine", "System"),
        ["ThreadPriority"] = ("UnityEngine", "System.Threading"),
        ["Vector2"] = ("UnityEngine", "System.Numerics"),
        ["Vector3"] = ("UnityEngine", "System.Numerics"),
        ["Vector4"] = ("UnityEngine", "System.Numerics"),
        ["Quaternion"] = ("UnityEngine", "System.Numerics"),
        ["Matrix4x4"] = ("UnityEngine", "System.Numerics"),
        ["Plane"] = ("UnityEngine", "System.Numerics"),
    };

    private static AstType QualifierFor(string ns)
    {
        var parts = ns.Split('.');
        AstType t = new SimpleType(parts[0]);
        foreach (var p in parts.Skip(1)) t = new MemberType(t, p);
        return t;
    }

    public static void PruneUnusedNativeUsing(SyntaxTree tree)
    {
        var nativeUsings = AstWalk.Collect<UsingDeclaration>(tree, static u => u.Namespace == "Il2CppStudio.Native");
        if (nativeUsings.Count == 0) return;

        var stack = new Stack<AstNode>(64);
        stack.Push(tree);
        while (stack.Count > 0)
        {
            var n = stack.Pop();
            if (n is UsingDeclaration) continue;

            if (n is IdentifierExpression { Identifier: "NativeIntrinsics" }
                || n is SimpleType { Identifier: "NativeIntrinsics" }
                || n is MemberType { MemberName: "NativeIntrinsics" }
                || n is MemberReferenceExpression { MemberName: "NativeIntrinsics" }
                || n.Annotation<ResolveResult>()?.Type.Namespace == "Il2CppStudio.Native")
            {
                return;
            }

            var ch = n.LastChild;
            while (ch is not null)
            {
                stack.Push(ch);
                ch = ch.PrevSibling;
            }
        }

        foreach (var u in nativeUsings)
            u.Remove();
    }
}
