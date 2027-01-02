using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Decompilation.Transforms;
using Il2CppStudio.Core.Diagnostics;

namespace Il2CppStudio.Core.Decompilation.Coroutines;

/// <summary>
/// Reconstructs C# iterator methods (Unity coroutines) from their compiler-generated state machines: the factory
/// (<c>return new &lt;BootTimer&gt;d__14(0) { &lt;&gt;4__this = this };</c>) gets a <c>yield</c>-based body rebuilt from
/// <c>MoveNext</c>, and the state machine class — with its <c>&lt;&gt;1__state</c>, <c>&lt;&gt;2__current</c>,
/// explicit <c>IEnumerator.Current</c>/<c>Reset</c>/<c>Dispose</c> — is hidden. User locals keep their names.
/// Any shape that is not understood is left exactly as decompiled, and the reason is reported.
/// </summary>
public static class CoroutineTransform
{
    public static int Apply(SyntaxTree tree, Action<string, string>? report = null) =>
        Apply(tree, AstWalk.ScanFlags(tree), report);

    public static int Apply(SyntaxTree tree, LanguageVersion languageVersion, Action<string, string>? report = null) =>
        Apply(tree, AstWalk.ScanFlags(tree), report, null, languageVersion);

    internal static int Apply(SyntaxTree tree, in TreeFlags flags, Action<string, string>? report = null,
        IReadOnlySet<string>? referencedElsewhere = null,
        LanguageVersion languageVersion = LanguageVersion.Latest)
    {
        if (!flags.HasCompilerGeneratedTypes) return 0;
        var rebuilt = 0;
        foreach (var type in AstWalk.Collect<TypeDeclaration>(tree))
        {
            if (StateMachineInfo.TryCreate(type) is not { } info || type.Parent is not TypeDeclaration outer) continue;
            var factory = SelectFactory(outer, info.MethodName, type, StateMachineInfo.IsPlumbing);
            if (factory is null) { report?.Invoke(type.Name, "factory method not found"); continue; }

            if (info.MoveNext.Body is not { } moveNextBody) { report?.Invoke(type.Name, "MoveNext body not found"); continue; }
            var body = (BlockStatement)moveNextBody.Clone();
            var machineType = type.GetSymbol();
            if (machineType is not null)
            {
                NormalizeThisAliases(body, type, machineType);
                EraseRegisterReuseMachineTemps(body, type.Name, machineType);
            }
            // Capture MoveNext's declared locals after register-reuse erasure (so erased machine temps keep `object`
            // instead of the state-machine class) and before normalization passes mutate or detach statements from `body`.
            var known = ScopeRepair.KnownLocals(body, info.HoistedLocals.Values);
            RemovePureDiscards(body);
            YieldRewriter.NormalizeBoolResultReturn(body);
            YieldRewriter.InlineSharedStateReturns(body);
            var labels = new Dictionary<long, string>();
            var layout = DispatchLayout.Build(body, YieldRewriter.ResumeStates(body), labels);
            if (layout is null) { report?.Invoke(type.Name, "state dispatch at the top of MoveNext not recognized"); continue; }
            var newBody = new BlockStatement();
            foreach (var s in layout) newBody.Statements.Add(s);

            var parameters = factory.Parameters.Select(p => p.Name).OfType<string>().ToHashSet();
            AvoidHoistedLocalCollisions(newBody, info, parameters);
            LocalCleanup.Run(newBody);
            if (!YieldRewriter.Rewrite(newBody, info, labels, parameters, out var failure))
            {
                report?.Invoke(type.Name, failure!);
                continue;
            }
            if (machineType is not null)
            {
                EraseRegisterReuseMachineTemps(newBody, type.Name, machineType);
                if (newBody.Descendants.OfType<ThisReferenceExpression>()
                    .Any(self => Equals(self.Annotation<ResolveResult>()?.Type.GetDefinition(), machineType)))
                {
                    report?.Invoke(type.Name, "iterator body still uses the state machine instance");
                    continue;
                }
            }
            LocalCleanup.Run(newBody);
            GotoSimplifier.Simplify(newBody);
            LocalCleanup.Run(newBody);
            LocalCleanup.MergeDeclarations(newBody, info.HoistedLocals.Values);
            RemovePureDiscards(newBody);
            TempInliner.Run(newBody);
            foreach (var (n, t) in info.ClosureLocals) known.TryAdd(n, t);
            // A state-machine copy of a parameter is that parameter: declaring it again would shadow the argument the
            // reconstructed method already takes (CS0136).
            foreach (var p in factory.Parameters) if (p.Name is { } paramName) known.Remove(paramName);
            ScopeRepair.Run(newBody, known, parameters);
            if (!newBody.Descendants.OfType<YieldReturnStatement>().Any())
            {
                report?.Invoke(type.Name, "no 'yield return' recovered - the lifted MoveNext body is incomplete");
                continue;
            }

            if (CSharpLanguageVersions.Normalize(languageVersion) < LanguageVersion.CSharp13_0
                && !EnvSwitches.IsOn(EnvSwitches.NoIteratorLangVersionGate))
                RespellIteratorShapes(newBody);
            if (CSharpLanguageVersions.Normalize(languageVersion) < LanguageVersion.CSharp13_0
                && !EnvSwitches.IsOn(EnvSwitches.NoIteratorLangVersionGate)
                && !EnvSwitches.IsOn(EnvSwitches.NoIteratorExtraction))
                ExtractIteratorUnsafeSegments(outer, factory, newBody);
            // Ref/unsafe in an iterator is C# 13. Below that, reconstructing would
            // emit source that cannot compile at the resolved version; keeping the
            // state machine is honest and its MoveNext may use unsafe freely.
            if (CSharpLanguageVersions.Normalize(languageVersion) < LanguageVersion.CSharp13_0
                && !EnvSwitches.IsOn(EnvSwitches.NoIteratorLangVersionGate))
            {
                if (IteratorRefUnsafeShape(factory, newBody) is { } shape)
                {
                    ShapeCounters.Hit($"iterator-langversion:declined:{shape}");
                    report?.Invoke(type.Name, $"iterator body needs C# 13 ref/unsafe ({shape})");
                    continue;
                }
                ShapeCounters.Hit("iterator-langversion:applied");
            }

            factory.Body = newBody;
            ThisQualifier.Simplify(factory);
            foreach (var m in outer.Members.OfType<MethodDeclaration>().Where(m => m != factory && m.Body is not null))
                TempInliner.Run(m.Body);
            FactoryCallSites.Collapse(outer, type.Name, factory);
            var keepMachine = StillReferenced(tree, type)
                || (referencedElsewhere is not null && referencedElsewhere.Contains($"{outer.Name}/{type.Name}"));
            if (keepMachine)
                report?.Invoke(type.Name, "body reconstructed, but a call site still constructs the state machine directly - class kept so the code compiles");
            else RemoveWithComments(type);
            var disposition = keepMachine ? "retained" : "hidden";
            var comment = new Comment($" Il2CppStudio: coroutine reconstructed from {type.Name}.MoveNext (state machine class {disposition}).", CommentType.SingleLine);
            if (newBody.Statements.FirstOrDefault() is { } first) first.AddLeadingTrivia(comment);
            rebuilt++;
        }
        return rebuilt;
    }

    /// <summary>First ref/unsafe shape in the iterator's own scope, or null. Nested
    /// lambda/local-function bodies are excluded: unsafe/ref is legal there below C# 13.</summary>
    internal static string? IteratorRefUnsafeShape(MethodDeclaration factory, BlockStatement body)
    {
        if (factory.Modifiers.HasFlag(Modifiers.Unsafe)
            || factory.Parameters.Any(p => p.Type is ComposedType { PointerRank: > 0 } or ComposedType { HasRefSpecifier: true }))
            return "unsafe-signature";
        // A byref-like (ref struct) parameter or local cannot live across
        // a yield below C# 13 (CS4007), even with no pointer syntax.
        if (factory.Parameters.Any(p => p.Type is not null && IsByRefLikeType(p.Type)))
            return "byref-like-local";
        foreach (var node in OwnScope(body))
        {
            switch (node)
            {
                case UnsafeStatement: return "unsafe-block";
                case FixedStatement: return "fixed";
                case ComposedType { PointerRank: > 0 }: return "pointer-type";
                case ComposedType { HasRefSpecifier: true }: return "ref-local";
                case VariableDeclarationStatement decl when IsByRefLikeType(decl.Type):
                    return "byref-like-local";
                case PointerReferenceExpression: return "pointer-type";
                case UnaryOperatorExpression { Operator: UnaryOperatorType.Dereference or UnaryOperatorType.AddressOf }:
                    return "pointer-type";
                // Accessing a pointer-typed field needs an unsafe context even
                // when no pointer syntax is spelled in the body.
                case Expression expression
                    when expression.Annotation<ResolveResult>()?.Type.Kind == TypeKind.Pointer:
                    return "pointer-field";
            }
        }
        return null;
    }

    // Move a simple statement carrying a ref/unsafe shape into a private
    // non-iterator helper so the factory can reconstruct below C# 13.
    // Locals cross by ref with their declared types; anything whose
    // capture or control flow cannot be proven declines and the gate
    // below keeps the state machine.
    private static void ExtractIteratorUnsafeSegments(
        TypeDeclaration outer, MethodDeclaration factory, BlockStatement body)
    {
        if (outer.TypeParameters.Count > 0 || factory.TypeParameters.Count > 0) return;
        for (var round = 0; round < 16; round++)
        {
            if (IteratorRefUnsafeShape(factory, body) is null) return;
            var candidate = OwnScope(body).OfType<Statement>()
                .Where(st => st.Parent is BlockStatement
                    && st is ExpressionStatement or VariableDeclarationStatement
                    && StatementHasRefUnsafeShape(st)
                    && !OwnScope(st).Any(n => n is YieldReturnStatement or YieldBreakStatement
                        or ReturnStatement or GotoStatement or BreakStatement or ContinueStatement
                        or LambdaExpression or AnonymousMethodExpression
                        or LocalFunctionDeclarationStatement))
                .OrderBy(st => OwnScope(st).Count())
                .FirstOrDefault();
            if (candidate is null)
            {
                ShapeCounters.Hit("iterator-langversion:extract:declined=no-simple-segment");
                return;
            }
            if (!TryExtractSegment(outer, factory, body, candidate))
            {
                ShapeCounters.Hit("iterator-langversion:extract:declined=capture");
                return;
            }
            ShapeCounters.Hit("iterator-langversion:extract:applied");
        }
    }

    private static bool StatementHasRefUnsafeShape(Statement st) =>
        OwnScope(st).Any(n => n is UnsafeStatement or FixedStatement
            or ComposedType { PointerRank: > 0 } or ComposedType { HasRefSpecifier: true }
            or PointerReferenceExpression
            || n is UnaryOperatorExpression { Operator: UnaryOperatorType.Dereference or UnaryOperatorType.AddressOf }
            || n is Expression e && e.Annotation<ResolveResult>()?.Type.Kind == TypeKind.Pointer
            || n is VariableDeclarationStatement decl && IsByRefLikeType(decl.Type));

    private static bool TryExtractSegment(
        TypeDeclaration outer, MethodDeclaration factory, BlockStatement body, Statement segment)
    {
        var usesThis = OwnScope(segment).Any(n => n is ThisReferenceExpression or BaseReferenceExpression);
        if (usesThis && factory.Modifiers.HasFlag(Modifiers.Static)) return false;

        var declaredInSegment = OwnScope(segment).OfType<VariableDeclarationStatement>()
            .SelectMany(d => d.Variables.Select(v => v.Name)).ToHashSet(StringComparer.Ordinal);
        // A declaration moved into the helper can strand later uses that
        // scope repair would otherwise have declared in the iterator.
        if (segment is VariableDeclarationStatement || declaredInSegment.Count > 0) return false;
        var usedNames = OwnScope(segment).OfType<IdentifierExpression>()
            .Select(id => id.Identifier).Distinct(StringComparer.Ordinal).ToList();
        // A local declared in the segment and used outside it cannot
        // cross the helper boundary in this slice.
        foreach (var name in declaredInSegment)
            if (OwnScope(body).OfType<IdentifierExpression>()
                    .Any(id => id.Identifier == name && !segment.Ancestors.Contains(id)
                        && !OwnScope(segment).Contains(id)))
                return false;

        var captures = new List<(string Name, AstType Type)>();
        foreach (var name in usedNames)
        {
            if (declaredInSegment.Contains(name)) continue;
            var decl = OwnScope(body).OfType<VariableDeclarationStatement>()
                .Where(d => d.Variables.Any(v => v.Name == name)).ToList();
            if (decl.Count == 1)
            {
                if (IsByRefLikeType(decl[0].Type)) return false;
                captures.Add((name, decl[0].Type.Clone()));
                continue;
            }
            if (decl.Count > 1) return false;
            var param = factory.Parameters.FirstOrDefault(p => p.Name == name);
            if (param is not null)
            {
                if (param.Type is null
                    || param.Type is ComposedType { HasRefSpecifier: true } or ComposedType { PointerRank: > 0 })
                    return false;
                captures.Add((name, param.Type.Clone()));
            }
            // Otherwise the name is a member or type name, resolved the
            // same inside a helper on the same outer type.
        }

        var ordinal = 0;
        string helperName;
        do { helperName = $"IteratorUnsafeSegment{ordinal++}"; }
        while (outer.Members.Any(m => m.Name == helperName));

        var helper = new MethodDeclaration
        {
            Name = helperName,
            ReturnType = new PrimitiveType("void"),
            Modifiers = Modifiers.Private | Modifiers.Unsafe
                | (factory.Modifiers.HasFlag(Modifiers.Static) ? Modifiers.Static : Modifiers.None),
            Body = new BlockStatement(),
        };
        foreach (var (name, type) in captures)
            helper.Parameters.Add(new ParameterDeclaration
            {
                Name = name,
                Type = type,
                ParameterModifier = ReferenceKind.Ref,
            });
        var parent = (BlockStatement)segment.Parent!;
        var index = parent.Statements.ToList().IndexOf(segment);
        segment.Remove();
        helper.Body.Statements.Add(segment);
        outer.Members.Add(helper);

        var call = new InvocationExpression(new IdentifierExpression(helperName));
        foreach (var (name, _) in captures)
            call.Arguments.Add(new DirectionExpression(FieldDirection.Ref, new IdentifierExpression(name)));
        var callStatement = new ExpressionStatement(call);
        if (index >= parent.Statements.Count) parent.Statements.Add(callStatement);
        else parent.Statements.InsertBefore(parent.Statements.ElementAt(index), callStatement);
        return true;
    }

    private static bool IsByRefLikeType(AstType type)
    {
        if (type.Annotation<TypeResolveResult>()?.Type.GetDefinition()?.IsByRefLike == true)
            return true;
        var name = type switch
        {
            SimpleType simple => simple.Identifier,
            MemberType member => member.MemberName,
            ComposedType composed => composed.BaseType switch
            {
                SimpleType simple => simple.Identifier,
                MemberType member => member.MemberName,
                _ => null,
            },
            _ => null,
        };
        return name is "Span" or "ReadOnlySpan" or "ByReference";
    }

    private static IEnumerable<AstNode> OwnScope(AstNode root)
    {
        foreach (var child in root.Children)
        {
            if (child is LambdaExpression or AnonymousMethodExpression or LocalFunctionDeclarationStatement)
                continue;
            yield return child;
            foreach (var descendant in OwnScope(child))
                yield return descendant;
        }
    }


    /// <summary>Exact respells that keep a reconstructed iterator legal below C# 13:
    /// managed-only unsafe blocks unwrap, and a write-only ref alias becomes direct
    /// assignment to its target. Anything else is left for the gate to decline.</summary>
    private static void RespellIteratorShapes(BlockStatement body)
    {
        foreach (var unsafeBlock in OwnScope(body).OfType<UnsafeStatement>().ToList())
        {
            if (unsafeBlock.Parent is not BlockStatement parent) continue;
            if (OwnScope(unsafeBlock).Any(n => n is ComposedType { PointerRank: > 0 } or ComposedType { HasRefSpecifier: true }
                    or PointerReferenceExpression or FixedStatement
                    || n is UnaryOperatorExpression { Operator: UnaryOperatorType.Dereference or UnaryOperatorType.AddressOf }
                    || n is Expression e && e.Annotation<ResolveResult>()?.Type.Kind == TypeKind.Pointer))
                continue;
            foreach (var statement in unsafeBlock.Body.Statements.ToList())
            {
                statement.Remove();
                parent.Statements.InsertBefore(unsafeBlock, statement);
            }
            unsafeBlock.Remove();
            ShapeCounters.Hit("iterator-langversion:respell:redundant-unsafe");
        }
        foreach (var decl in OwnScope(body).OfType<VariableDeclarationStatement>().ToList())
        {
            if (decl.Type is not ComposedType { HasRefSpecifier: true } || decl.Variables.Count != 1) continue;
            var variable = decl.Variables.Single();
            if (variable.Initializer is not DirectionExpression { FieldDirection: FieldDirection.Ref } direction) continue;
            if (direction.Expression is not (IdentifierExpression or MemberReferenceExpression or IndexerExpression)) continue;
            var uses = OwnScope(body).OfType<IdentifierExpression>()
                .Where(id => id.Identifier == variable.Name).ToList();
            if (uses.Count == 0 || uses.Any(id => id.Parent is not AssignmentExpression assign || assign.Left != id
                    || assign.Operator != AssignmentOperatorType.Assign))
                continue;
            foreach (var use in uses)
                use.ReplaceWith(direction.Expression.Clone());
            decl.Remove();
            ShapeCounters.Hit("iterator-langversion:respell:ref-alias");
        }
    }

    private static void NormalizeThisAliases(BlockStatement body, TypeDeclaration type, ICSharpCode.Decompiler.TypeSystem.ISymbol machineType)
    {
        var machineFields = type.Members.OfType<FieldDeclaration>()
            .SelectMany(f => f.Variables.Select(v => v.Name))
            .ToHashSet(StringComparer.Ordinal);
        if (machineFields.Count == 0) return;

        var machineLocals = new HashSet<string>(StringComparer.Ordinal);
        foreach (var decl in body.Descendants.OfType<VariableDeclarationStatement>().Where(d => d.Variables.Count == 1))
        {
            var dt = decl.Type.Annotation<TypeResolveResult>()?.Type.GetDefinition();
            if (Equals(dt, machineType) || decl.Type.ToString().EndsWith(type.Name, StringComparison.Ordinal))
                machineLocals.Add(decl.Variables.Single().Name);
        }
        if (machineLocals.Count == 0) return;

        var directThis = new HashSet<string>(StringComparer.Ordinal);
        var copyEdges = new Dictionary<string, HashSet<string>>(StringComparer.Ordinal);
        var disqualified = new HashSet<string>(StringComparer.Ordinal);

        foreach (var decl in body.Descendants.OfType<VariableDeclarationStatement>().Where(d => d.Variables.Count == 1))
        {
            var v = decl.Variables.Single();
            if (!machineLocals.Contains(v.Name) || v.Initializer is null) continue;
            ClassifyRhs(v.Name, v.Initializer);
        }

        foreach (var id in body.Descendants.OfType<IdentifierExpression>())
        {
            if (!machineLocals.Contains(id.Identifier)) continue;
            if (id.Parent is DirectionExpression)
            {
                disqualified.Add(id.Identifier);
                continue;
            }
            if (id.Parent is AssignmentExpression ae && ae.Left == id)
            {
                if (ae.Operator != AssignmentOperatorType.Assign)
                    disqualified.Add(id.Identifier);
                else
                    ClassifyRhs(id.Identifier, ae.Right);
            }
        }

        var aliases = new HashSet<string>(directThis.Where(x => !disqualified.Contains(x)), StringComparer.Ordinal);
        bool added;
        do
        {
            added = false;
            foreach (var name in machineLocals)
            {
                if (aliases.Contains(name) || disqualified.Contains(name)) continue;
                if (copyEdges.TryGetValue(name, out var srcs) && srcs.Any(aliases.Contains))
                    added |= aliases.Add(name);
            }
        }
        while (added);

        if (aliases.Count == 0) return;

        foreach (var m in body.Descendants.OfType<MemberReferenceExpression>().ToList())
        {
            if (m.Target is IdentifierExpression id && aliases.Contains(id.Identifier) && machineFields.Contains(m.MemberName))
                m.Target = new ThisReferenceExpression();
        }

        // Remove `alias = this;` / `alias2 = alias;` stores if the alias has no remaining non-store reads.
        bool changed;
        do
        {
            changed = false;
            var liveReads = body.Descendants.OfType<IdentifierExpression>()
                .Where(i => aliases.Contains(i.Identifier) && !(i.Parent is AssignmentExpression ae && ae.Left == i && ae.Operator == AssignmentOperatorType.Assign))
                .Select(i => i.Identifier)
                .ToHashSet(StringComparer.Ordinal);

            foreach (var es in body.Descendants.OfType<ExpressionStatement>().ToList())
            {
                if (es.Parent is null) continue;
                if (es.Expression is not AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: IdentifierExpression lhs } ae)
                    continue;
                if (!aliases.Contains(lhs.Identifier)) continue;
                var isPureAliasStore = ae.Right is ThisReferenceExpression or NullReferenceExpression or DefaultValueExpression
                    || (ae.Right is IdentifierExpression rhsId && aliases.Contains(rhsId.Identifier));
                if (isPureAliasStore && !liveReads.Contains(lhs.Identifier))
                {
                    es.Remove();
                    changed = true;
                }
            }
        }
        while (changed);

        var remaining = body.Descendants.OfType<IdentifierExpression>()
            .Select(i => i.Identifier)
            .ToHashSet(StringComparer.Ordinal);
        foreach (var decl in body.Descendants.OfType<VariableDeclarationStatement>().Where(d => d.Variables.Count == 1).ToList())
        {
            if (decl.Parent is not null && aliases.Contains(decl.Variables.Single().Name) && !remaining.Contains(decl.Variables.Single().Name))
                decl.Remove();
        }

        void ClassifyRhs(string target, Expression rhs)
        {
            if (rhs is ThisReferenceExpression tr
                && (tr.Annotation<ResolveResult>() is null
                    || Equals(tr.Annotation<ResolveResult>()?.Type.GetDefinition(), machineType))
                && !tr.Ancestors.TakeWhile(a => a != body).Any(a => a is LambdaExpression or AnonymousMethodExpression or LocalFunctionDeclarationStatement))
            {
                directThis.Add(target);
            }
            else if (rhs is IdentifierExpression rhsId && machineLocals.Contains(rhsId.Identifier))
            {
                if (!copyEdges.TryGetValue(target, out var set))
                    copyEdges[target] = set = new HashSet<string>(StringComparer.Ordinal);
                set.Add(rhsId.Identifier);
            }
            else if (rhs is DefaultValueExpression or NullReferenceExpression)
            {
                // Register-reuse zero-init before real `alias = this;` does not introduce a foreign instance.
            }
            else if (rhs is InvocationExpression { Target: MemberReferenceExpression { MemberName: "Reinterpret" or "Asm", Target: var nt } }
                     && nt.ToString().EndsWith("NativeIntrinsics", StringComparison.Ordinal))
            {
                // Register-reuse slot from unrelated native code does not introduce a second managed state machine.
            }
            else if (rhs is CastExpression ce && (ce.Type.ToString().EndsWith(type.Name, StringComparison.Ordinal)
                || Equals(ce.Type.Annotation<TypeResolveResult>()?.Type.GetDefinition(), machineType)))
            {
                if (ce.Expression is IdentifierExpression srcId && machineLocals.Contains(srcId.Identifier))
                {
                    if (!copyEdges.TryGetValue(target, out var set))
                        copyEdges[target] = set = new HashSet<string>(StringComparer.Ordinal);
                    set.Add(srcId.Identifier);
                }
            }
            else
            {
                disqualified.Add(target);
            }
        }
    }

    private static void EraseRegisterReuseMachineTemps(BlockStatement body, string machineName, ICSharpCode.Decompiler.TypeSystem.ISymbol machineType)
    {
        foreach (var decl in body.Descendants.OfType<VariableDeclarationStatement>().Where(d => d.Variables.Count == 1).ToList())
        {
            if (decl.Parent is null) continue;
            var dt = decl.Type.Annotation<TypeResolveResult>()?.Type.GetDefinition();
            if (!Equals(dt, machineType) && !decl.Type.ToString().EndsWith(machineName, StringComparison.Ordinal))
                continue;
            var v = decl.Variables.Single();
            var uses = body.Descendants.OfType<IdentifierExpression>().Where(i => i.Identifier == v.Name).ToList();

            var valid = true;
            foreach (var u in uses)
            {
                if (u.Parent is AssignmentExpression ae && ae.Left == u && ae.Operator == AssignmentOperatorType.Assign)
                {
                    if (ae.Right is ThisReferenceExpression tr && Equals(tr.Annotation<ResolveResult>()?.Type.GetDefinition(), machineType))
                        continue;
                    if (ae.Right is NullReferenceExpression or DefaultValueExpression)
                        continue;
                    if (ae.Right is CastExpression ce && (ce.Type.ToString().EndsWith(machineName, StringComparison.Ordinal) || Equals(ce.Type.Annotation<TypeResolveResult>()?.Type.GetDefinition(), machineType)))
                        continue;
                    if (ae.Right is InvocationExpression { Target: MemberReferenceExpression { MemberName: "Reinterpret" } nt, Arguments.Count: 1 }
                        && nt.Target.ToString().EndsWith("NativeIntrinsics", StringComparison.Ordinal))
                        continue;
                    valid = false;
                    break;
                }
                if (u.Parent is CastExpression readCast && readCast.Expression == u
                    && (readCast.Type is PrimitiveType { Keyword: "object" } || readCast.Parent is CastExpression or ParenthesizedExpression { Parent: CastExpression }))
                    continue;
                if (u.Parent is AssignmentExpression { Left: IdentifierExpression { Identifier: "_" } })
                    continue;
                valid = false;
                break;
            }
            if (!valid) continue;

            if (v.Initializer is (ThisReferenceExpression or DefaultValueExpression))
                v.Initializer = new NullReferenceExpression();
            decl.Type = new PrimitiveType("object");
            foreach (var u in uses)
            {
                if (u.Parent is AssignmentExpression ae && ae.Left == u)
                {
                    if (ae.Right is ThisReferenceExpression rtr && Equals(rtr.Annotation<ResolveResult>()?.Type.GetDefinition(), machineType))
                    {
                        if (ae.Parent is ExpressionStatement es)
                            es.Remove();
                        else
                            ae.Right.ReplaceWith(new NullReferenceExpression());
                    }
                    else if (ae.Right is DefaultValueExpression)
                    {
                        ae.Right.ReplaceWith(new NullReferenceExpression());
                    }
                    else if (ae.Right is CastExpression ce)
                    {
                        ae.Right = ce.Expression.Detach();
                    }
                    else if (ae.Right is InvocationExpression { Target: MemberReferenceExpression { MemberName: "Reinterpret" } mt, Arguments.Count: 1 }
                             && mt.Target.ToString().EndsWith("NativeIntrinsics", StringComparison.Ordinal))
                    {
                        mt.TypeArguments.Clear();
                        mt.TypeArguments.Add(new PrimitiveType("object"));
                    }
                }
            }
        }
    }

    private static void AvoidHoistedLocalCollisions(BlockStatement body, StateMachineInfo info, HashSet<string> parameters)
    {
        var bound = body.Descendants.OfType<VariableInitializer>().Select(v => v.Name)
            .Concat(parameters).ToHashSet(StringComparer.Ordinal);
        var taken = body.Descendants.OfType<IdentifierExpression>().Select(i => i.Identifier)
            .Concat(bound).Concat(info.HoistedLocals.Values.Select(local => local.Name))
            .ToHashSet(StringComparer.Ordinal);
        foreach (var (field, local) in info.HoistedLocals.ToArray())
        {
            if (bound.Add(local.Name)) continue;
            var suffix = 2;
            string name;
            do { name = local.Name + suffix++; } while (!taken.Add(name));
            info.HoistedLocals[field] = (name, local.Type);
            if (info.ClosureLocals.Remove(local.Name))
                info.ClosureLocals[name] = local.Type;
        }
    }

    /// <summary>
    /// Picks the factory method that constructs this machine. A method name can be overloaded, and only one overload
    /// copies this machine's parameters, so a plain first-match attaches the body to a signature that does not own its
    /// fields (every parameter the machine stored then reads as an undefined name). Candidates are scored by how many
    /// of the machine's parameter copies the candidate actually receives; ties keep the earlier candidate.
    /// </summary>
    internal static MethodDeclaration? SelectFactory(TypeDeclaration outer, string methodName, TypeDeclaration machine,
        Func<string, bool> isPlumbing, Func<Expression, bool>? allocation = null)
    {
        // Explicit interface implementations name the machine after the full interface method
        // (dashes) while the factory's name is the dotted short form: compare trailing
        // segments, scoring disambiguates overloads.
        static string LastSegment(string s) => s.Split('.', ':', '-').LastOrDefault(x => x.Length > 0) ?? s;
        var shortName = LastSegment(methodName);
        var candidates = outer.Members.OfType<MethodDeclaration>()
            .Where(m => (m.Name == methodName || LastSegment(m.Name) == shortName) && m.Body is not null
                        && m.Body.Descendants.OfType<Expression>().Any(allocation ?? (e =>
                            (e is ObjectCreateExpression o && o.Type.ToString().Contains(machine.Name, StringComparison.Ordinal))
                            || FactoryCallSites.TryMatchStateMachineAlloc(e, machine.Name, 0, out _, out _))))
            .ToList();
        if (candidates.Count <= 1) return candidates.FirstOrDefault();

        var copies = ParameterCopyFields(machine, isPlumbing);
        var best = candidates[0];
        var bestScore = int.MinValue;
        foreach (var candidate in candidates)
        {
            var parameters = candidate.Parameters.Select(p => p.Name).ToHashSet(StringComparer.Ordinal);
            var matched = copies.Count(c => parameters.Contains(c));
            var score = 3 * matched - 10 * (copies.Count - matched);
            if (score > bestScore) { bestScore = score; best = candidate; }
        }
        return best;
    }

    /// <summary>
    /// The machine fields that are copies of the factory's parameters: plain-named fields, and the
    /// <c>&lt;&gt;3__x</c> / <c>__3__x</c> form. Hoisted user locals (<c>&lt;x&gt;5__N</c>), display classes
    /// (<c>&lt;&gt;8__N</c>, <c>&lt;&gt;7__wrapN</c>) and the plumbing fields are not parameter copies.
    /// </summary>
    internal static List<string> ParameterCopyFields(TypeDeclaration machine, Func<string, bool> isPlumbing)
    {
        var names = new List<string>();
        foreach (var name in machine.Members.OfType<FieldDeclaration>().SelectMany(f => f.Variables.Select(v => v.Name)))
        {
            if (isPlumbing(name) || name.StartsWith("<>", StringComparison.Ordinal) && !IsParameterCopyPrefix(name))
                continue;
            if (name.StartsWith("__", StringComparison.Ordinal) && !IsParameterCopyPrefix(name)) continue;
            names.Add(IsParameterCopyPrefix(name) ? name[(name.IndexOf("3__", StringComparison.Ordinal) + 3)..] : name);
        }
        return names;
    }

    private static bool IsParameterCopyPrefix(string name) =>
        name.StartsWith("<>3__", StringComparison.Ordinal) || name.StartsWith("__3__", StringComparison.Ordinal);

    /// <summary><c>_ = this;</c> / <c>_ = local;</c> / <c>_ = ref &lt;&gt;2__current;</c> have no effect.</summary>
    private static void RemovePureDiscards(BlockStatement body)
    {
        foreach (var s in body.Descendants.OfType<ExpressionStatement>().ToList())
        {
            if (s.Expression is not AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: IdentifierExpression { Identifier: "_" }, Right: var rhs })
                continue;
            if (rhs is ThisReferenceExpression or IdentifierExpression)
                s.Remove();
            else if (rhs is DirectionExpression { Expression: ThisReferenceExpression or IdentifierExpression or MemberReferenceExpression { Target: ThisReferenceExpression } } dir
                     && dir.Expression.DescendantsAndSelf.OfType<IdentifierExpression>().Any(id => StateMachineInfo.IsPlumbing(id.Identifier)))
                s.Remove();
        }
    }

    /// <summary>True when any type in the tree still names this machine (qualified references are MemberTypes).</summary>
    internal static bool StillReferenced(AstNode root, TypeDeclaration machine) =>
        root.Descendants.Any(n => !n.Ancestors.Contains(machine) && n != machine
            && (n is SimpleType { Identifier: var id } && id == machine.Name
                || n is MemberType { MemberName: var memberName } && memberName == machine.Name
                || n is IdentifierExpression { Identifier: var ident } && ident == machine.Name
                || n is MemberReferenceExpression { MemberName: var memberRef } && memberRef == machine.Name));

    internal static void RemoveWithComments(AstNode node)
    {
        while (node.PrevSibling is Comment c) c.Remove();
        node.Remove();
    }
}
