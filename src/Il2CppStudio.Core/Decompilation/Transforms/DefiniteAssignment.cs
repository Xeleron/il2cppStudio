using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Diagnostics;


namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>
/// Satisfies C# definite-assignment rules where lifted control flow is correct but not provably so to the compiler:
/// locals declared without an initializer get <c>= default</c>, and every <c>out</c> parameter is set to
/// <c>default</c> on entry. Both only add a store the original code overwrites before any read.
/// </summary>
public static class DefiniteAssignment
{
    public static void Apply(SyntaxTree tree) => Apply(tree, AstWalk.ScanFlags(tree));

    internal static void Apply(SyntaxTree tree, in TreeFlags flags, LanguageVersion languageVersion = LanguageVersion.CSharp9_0)
    {
        if (!flags.HasBodies) return;
        var decls = new List<VariableDeclarationStatement>();
        var blocks = new List<BlockStatement>();
        var methods = new List<MethodDeclaration>();
        var structCtors = new List<ConstructorDeclaration>();
        AstWalk.ForEachNode(tree, n =>
        {
            switch (n)
            {
                case VariableDeclarationStatement vds: decls.Add(vds); break;
                case BlockStatement bs: blocks.Add(bs); break;
                case MethodDeclaration md: methods.Add(md); break;
                case ConstructorDeclaration cd when cd.Parent is TypeDeclaration { ClassType: ClassType.Struct }: structCtors.Add(cd); break;
            }
        });

        // Struct auto-default is C# 11: below it, a constructor that does
        // not assign every field needs explicit this = default first,
        // which is exactly the auto-default semantics.
        if (CSharpLanguageVersions.Normalize(languageVersion) < LanguageVersion.CSharp11_0)
        {
            foreach (var ctor in structCtors)
            {
                if (ctor.Initializer is not null || ctor.Body is null) continue;
                if (ctor.Modifiers.HasFlag(Modifiers.Static)) continue;
                // Instance field initializers run before the body; this = default
                // would wipe them. Const/static initializers are not instance
                // state and must not suppress the auto-default.
                if (ctor.Parent is TypeDeclaration structType
                    && structType.Members.OfType<FieldDeclaration>()
                        .Any(f => !f.Modifiers.HasFlag(Modifiers.Static)
                            && !f.Modifiers.HasFlag(Modifiers.Const)
                            && f.Variables.Any(v => v.Initializer is not null)))
                    continue;
                if (ctor.Body.Statements.FirstOrDefault() is ExpressionStatement
                    { Expression: AssignmentExpression { Left: ThisReferenceExpression, Right: DefaultValueExpression } })
                    continue;
                var autoDefault = new ExpressionStatement(new AssignmentExpression(
                    new ThisReferenceExpression(), new DefaultValueExpression()));
                if (ctor.Body.Statements.FirstOrDefault() is { } firstStatement)
                    ctor.Body.Statements.InsertBefore(firstStatement, autoDefault);
                else
                    ctor.Body.Statements.Add(autoDefault);
                ShapeCounters.Hit("langversion-emission:struct-auto-default");
            }
        }

        foreach (var decl in decls)
        {
            if (decl.Type is ComposedType { HasRefSpecifier: true } ct)
            {
                foreach (var v in decl.Variables)
                {
                    if (v.Initializer is not null && v.Initializer is not DefaultValueExpression) continue;
                    v.Initializer = MakeDefaultRefExpr(ct);
                }
                continue;
            }
            if (decl.Modifiers.HasFlag(Modifiers.Const) || decl.Type is SimpleType { Identifier: "var" }) continue;
            // Self-referencing initializers (`int n = F(n);` or `string s = a + s;`) trigger CS0165 when
            // lifted control flow leaves the local declared at its first write. Split into default init + assign.
            if (decl.Parent is BlockStatement parentBlock
                && decl.Variables.Count == 1
                && decl.Variables.Single() is { Initializer: not null and not IdentifierExpression } sv
                && AstWalk.HasAny(sv.Initializer, n =>
                    n is IdentifierExpression id
                    && id.Identifier == sv.Name
                    && !(id.Parent is MemberReferenceExpression mr && !ReferenceEquals(mr.Target, id))
                    && id.Parent is not NamedArgumentExpression { Expression: not IdentifierExpression }))
            {
                var initExpr = sv.Initializer.Detach();
                sv.Initializer = new DefaultValueExpression(decl.Type.Clone());
                parentBlock.Statements.InsertAfter(decl,
                    new ExpressionStatement(new AssignmentExpression(new IdentifierExpression(sv.Name), initExpr)));
                continue;
            }
            foreach (var v in decl.Variables)
                if (v.Initializer is null) v.Initializer = new DefaultValueExpression(decl.Type.Clone());
            if (decl.Variables.Count == 1 && decl.Variables.Single() is { Initializer: DefaultValueExpression } dv
                && decl.NextSibling is ExpressionStatement { Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: IdentifierExpression id, Right: DefaultValueExpression } } next
                && id.Identifier == dv.Name)
                next.Remove();
        }

        foreach (var block in blocks)
        {
            if (!AstWalk.HasAny<LabelStatement>(block)) continue;
            HoistBypassedDeconstructionsInBlock(block);
            var toHoist = new List<VariableDeclarationStatement>();
            var earlierVarsByStmt = new HashSet<string>(StringComparer.Ordinal);
            var shadowedStmts = new HashSet<VariableDeclarationStatement>();

            foreach (var stmt in block.Statements)
            {
                if (stmt is VariableDeclarationStatement d && !d.Modifiers.HasFlag(Modifiers.Const) && d.Type is not SimpleType { Identifier: "var" } && d.Variables.Count > 0
                    // A visible native placeholder initializer is already
                    // the hoisted form; splitting it would add a dead
                    // default store in front of the residue.
                    && !(d.Variables.Count == 1
                        && d.Variables.Single().Initializer is InvocationExpression
                            { Target: MemberReferenceExpression { MemberName: "Reinterpret" } reinterpret }
                        && NativeIntrinsicsAst.IsTarget(reinterpret.Target)
                        && !IsBypassedByGoto(block, d)))
                {
                    var hasShadow = false;
                    foreach (var dv in d.Variables)
                        if (earlierVarsByStmt.Contains(dv.Name)) { hasShadow = true; break; }
                    if (hasShadow) shadowedStmts.Add(d);
                    toHoist.Add(d);
                }
                AstWalk.Visit<VariableInitializer>(stmt, vi => earlierVarsByStmt.Add(vi.Name));
            }

            for (var hi = toHoist.Count - 1; hi >= 0; hi--)
            {
                var decl = toHoist[hi];
                if (shadowedStmts.Contains(decl)) continue;
                if (decl.Type is ComposedType { HasRefSpecifier: true } rct)
                {
                    if (decl.Variables.Count == 1 && decl.Variables.Single() is var rv)
                    {
                        if (IsDummyRefInit(rv.Initializer))
                        {
                            if (block.Statements.FirstOrDefault() == decl) continue;
                            decl.Remove();
                            block.Statements.InsertBefore(block.Statements.FirstOrDefault(), decl);
                        }
                        else if (rv.Initializer is not null)
                        {
                            var rhs = rv.Initializer is DirectionExpression ? rv.Initializer.Detach() : new DirectionExpression(FieldDirection.Ref, rv.Initializer.Detach());
                            var hoisted = new VariableDeclarationStatement(rct.Clone(), rv.Name, MakeDefaultRefExpr(rct));
                            decl.ReplaceWith(new ExpressionStatement(new AssignmentExpression(new IdentifierExpression(rv.Name), rhs)));
                            block.Statements.InsertBefore(block.Statements.FirstOrDefault(), hoisted);
                        }
                    }
                    continue;
                }
                if (decl.Variables.All(v => v.Initializer is DefaultValueExpression))
                {
                    if (block.Statements.FirstOrDefault() == decl) continue;
                    decl.Remove();
                    block.Statements.InsertBefore(block.Statements.FirstOrDefault(), decl);
                }
                else if (decl.Variables.Count == 1
                    && decl.Variables.Single() is { Initializer: {} init } v
                    && init is not ArrayInitializerExpression)
                {
                    var hoisted = new VariableDeclarationStatement(decl.Type.Clone(), v.Name, new DefaultValueExpression(decl.Type.Clone()));
                    decl.ReplaceWith(new ExpressionStatement(new AssignmentExpression(new IdentifierExpression(v.Name), init.Detach())));
                    block.Statements.InsertBefore(block.Statements.FirstOrDefault(), hoisted);
                }
            }
        }

        BindDummyRefInitsToLocalTargets(blocks);

        foreach (var method in methods)
        {
            if (method.Body is null) continue;
            var outs = method.Parameters.Where(p => p.ParameterModifier == ICSharpCode.Decompiler.TypeSystem.ReferenceKind.Out).ToList();
            for (var pi = outs.Count - 1; pi >= 0; pi--)
            {
                var p = outs[pi];
                if (p.Name is not { } outName || p.Type is not { } outType) continue;
                var init = new ExpressionStatement(new AssignmentExpression(new IdentifierExpression(outName), new DefaultValueExpression(outType.Clone())));
                if (method.Body.Statements.FirstOrDefault() is { } first) method.Body.Statements.InsertBefore(first, init);
                else method.Body.Statements.Add(init);
            }
        }
    }

    /// <summary>
    /// A tuple deconstruction that a <c>goto</c> jumps over, landing on a
    /// label whose following code reads a deconstructed local: the local is
    /// in scope there but not definitely assigned (CS0165). This is the
    /// async state-machine shape where two resume paths converge and only
    /// one path's deconstruction survived lifting; the other path's value
    /// is lost, not default. Hoist each named element to the top of the
    /// block with a visible native placeholder initializer and spell the
    /// deconstruction as element assignments, so the surviving path keeps
    /// its real values and the bypassed path reads visible residue instead
    /// of a fabricated default. Declines unless the right side is a plain
    /// local of proven tuple type (element assignments then re-read the
    /// same storage the deconstruction read) and every element is a plain
    /// name or discard.
    /// </summary>
    /// <summary>
    /// Late entry point: coroutine reconstruction runs after
    /// <see cref="Apply"/> and can mint the bypass shape on the printed
    /// tree, so late cleanups re-run the same repair there.
    /// </summary>
    internal static void HoistBypassedDeconstructions(SyntaxTree tree)
    {
        foreach (var block in AstWalk.Collect<BlockStatement>(tree))
            if (AstWalk.HasAny<LabelStatement>(block))
            {
                HoistBypassedDeconstructionsInBlock(block);
                HoistBypassedPlaceholderDeclarationsInBlock(block);
            }
    }

    /// <summary>
    /// Proof that a declaration is bypassed: a <c>goto</c> before it targets a
    /// label after it, and the declared local is read after that label. The
    /// local is then in scope but not definitely assigned (CS0165); IL locals
    /// are default-initialized, so hoisting a default declaration is exact.
    /// </summary>
    private static bool IsBypassedByGoto(BlockStatement block, VariableDeclarationStatement decl)
    {
        var statements = block.Statements.ToList();
        var index = statements.IndexOf(decl);
        if (index < 0 || decl.Variables.Count != 1) return false;
        var name = decl.Variables.Single().Name;
        for (var j = index + 1; j < statements.Count; j++)
        {
            if (statements[j] is not LabelStatement label) continue;
            var targeted = statements.Take(index)
                .Any(s => s is GotoStatement direct && direct.Label == label.Label
                    || AstWalk.HasAny(s, n => n is GotoStatement g && g.Label == label.Label));
            if (!targeted) continue;
            var readAfter = statements.Skip(j + 1)
                .Any(s => AstWalk.HasAny(s, n =>
                    n is IdentifierExpression id && id.Identifier == name));
            if (readAfter) return true;
        }
        return false;
    }

    /// <summary>
    /// Late form of the bypass repair for a plain declaration whose initializer
    /// is a visible native placeholder: coroutine reconstruction can mint the
    /// bypass after <see cref="Apply"/> ran. Hoist a default declaration (the
    /// IL local's initial value) and keep the placeholder as an assignment at
    /// the original site, so the surviving path keeps its real value.
    /// </summary>
    private static void HoistBypassedPlaceholderDeclarationsInBlock(BlockStatement block)
    {
        foreach (var decl in block.Statements.OfType<VariableDeclarationStatement>().ToList())
        {
            if (decl.Parent is null || decl.Variables.Count != 1
                || decl.Modifiers.HasFlag(Modifiers.Const)
                || decl.Type is SimpleType { Identifier: "var" }
                || decl.Type is ComposedType { HasRefSpecifier: true })
                continue;
            var variable = decl.Variables.Single();
            if (variable.Initializer is not InvocationExpression
                    { Target: MemberReferenceExpression { MemberName: "Reinterpret" } reinterpret }
                || !NativeIntrinsicsAst.IsTarget(reinterpret.Target))
                continue;
            if (!IsBypassedByGoto(block, decl)) continue;
            var init = variable.Initializer.Detach();
            var hoisted = new VariableDeclarationStatement(
                decl.Type.Clone(), variable.Name, new DefaultValueExpression(decl.Type.Clone()));
            decl.ReplaceWith(new ExpressionStatement(
                new AssignmentExpression(new IdentifierExpression(variable.Name), init)));
            block.Statements.InsertBefore(block.Statements.First(), hoisted);
        }
    }

    private static void HoistBypassedDeconstructionsInBlock(BlockStatement block)
    {
        var statements = block.Statements.ToList();
        for (var i = 0; i < statements.Count; i++)
        {
            if (statements[i] is not ExpressionStatement
                {
                    Expression: AssignmentExpression
                    {
                        Operator: AssignmentOperatorType.Assign,
                        Left: DeclarationExpression
                        {
                            Designation: ParenthesizedVariableDesignation tuple,
                        },
                        Right: IdentifierExpression rhs,
                    },
                } statement) continue;
            var elements = tuple.VariableDesignations.ToList();
            if (elements.Count is 0 or > 7) continue;
            if (elements.Any(e => e is not SingleVariableDesignation)) continue;
            var named = elements
                .Select((e, index) => (Name: ((SingleVariableDesignation)e).Identifier, Index: index))
                .Where(e => e.Name != "_")
                .ToList();
            if (named.Count == 0) continue;

            // Proof of bypass: a goto before the deconstruction targets a
            // label after it, and a named element is read after that label.
            var labelIndex = -1;
            for (var j = i + 1; j < statements.Count && labelIndex < 0; j++)
            {
                if (statements[j] is not LabelStatement label) continue;
                var targeted = statements.Take(i)
                    .Any(s => s is GotoStatement direct && direct.Label == label.Label
                        || AstWalk.HasAny(s, n => n is GotoStatement g && g.Label == label.Label));
                if (!targeted) continue;
                var readAfter = statements.Skip(j + 1)
                    .Any(s => AstWalk.HasAny(s, n =>
                        n is IdentifierExpression id && named.Any(e => e.Name == id.Identifier)));
                if (readAfter) labelIndex = j;
            }
            if (labelIndex < 0) continue;

            var rhsType = rhs.Annotation<ResolveResult>()?.Type
                ?? rhs.Annotation<LocalResolveResult>()?.Type;
            // A tuple-typed local annotates as TupleType (element types
            // directly), a ValueTuple-typed one as the parameterized type.
            IReadOnlyList<IType>? elementTypes = rhsType switch
            {
                TupleType tupleType => tupleType.ElementTypes,
                _ when rhsType?.GetDefinition() is { Namespace: "System", Name: "ValueTuple" or "Tuple" }
                    => rhsType.TypeArguments,
                _ => null,
            };
            if (elementTypes is null || elementTypes.Count != elements.Count) continue;
            if (named.Any(e => elementTypes[e.Index].Kind == TypeKind.Unknown)) continue;
            // A same-named declaration elsewhere in the block would collide
            // with the hoisted one.
            if (named.Any(e => AstWalk.Collect<VariableInitializer>(block, v => v.Name == e.Name).Count > 0))
                continue;

            var hoisted = named.Select(e =>
            {
                var elementType = new TypeSystemAstBuilder { AlwaysUseGlobal = true }
                    .ConvertType(elementTypes[e.Index]);
                return new VariableDeclarationStatement(elementType, e.Name,
                    NativeIntrinsicsAst.Reinterpret(elementType.Clone(),
                        new InvocationExpression(NativeIntrinsicsAst.Member("Asm"),
                            new PrimitiveExpression(e.Name))));
            }).ToList();
            var assignments = named.Select(e => (Statement)new ExpressionStatement(
                new AssignmentExpression(
                    new IdentifierExpression(e.Name),
                    new MemberReferenceExpression(
                        new IdentifierExpression(rhs.Identifier), "Item" + (e.Index + 1))))).ToList();

            statement.ReplaceWith(assignments[0]);
            for (var a = assignments.Count - 1; a >= 1; a--)
                block.Statements.InsertAfter(assignments[0], assignments[a]);
            for (var h = hoisted.Count - 1; h >= 0; h--)
                block.Statements.InsertBefore(block.Statements.First(), hoisted[h]);
            statements = block.Statements.ToList();
            i = statements.IndexOf(assignments[^1]);
        }
    }

    private static bool IsDummyRefInit(Expression? expr) =>
        expr is DirectionExpression { FieldDirection: FieldDirection.Ref, Expression: IndexerExpression { Target: ArrayCreateExpression } };

    private static DirectionExpression MakeDefaultRefExpr(ComposedType ct)
    {
        AstType baseElem = ct.BaseType.Clone();
        if (ct.PointerRank > 0 || ct.HasNullableSpecifier)
            baseElem = new ComposedType { BaseType = baseElem, PointerRank = ct.PointerRank, HasNullableSpecifier = ct.HasNullableSpecifier };
        var arrCreate = new ArrayCreateExpression { Type = baseElem };
        arrCreate.Arguments.Add(new PrimitiveExpression(1));
        foreach (var spec in ct.ArraySpecifiers) arrCreate.AdditionalArraySpecifiers.Add((ArraySpecifier)spec.Clone());
        return new DirectionExpression(FieldDirection.Ref, new IndexerExpression(arrCreate, new PrimitiveExpression(0)));
    }

    private static bool SameElementType(ComposedType refType, AstType targetType)
    {
        var element = refType.BaseType.Annotation<TypeResolveResult>()?.Type;
        var target = targetType.Annotation<TypeResolveResult>()?.Type;
        if (element is not null && target is not null)
            return string.Equals(element.FullName, target.FullName, StringComparison.Ordinal);

        return TypeKey(refType.BaseType) is { Length: > 0 } a && a == TypeKey(targetType);
    }

    private static string? TypeKey(AstType? type) => type switch
    {
        PrimitiveType p => p.Keyword,
        SimpleType s => s.Identifier,
        MemberType m => TypeKey(m.Target) + "." + m.MemberName,
        ComposedType c => TypeKey(c.BaseType) + new string('*', c.PointerRank)
            + (c.HasNullableSpecifier ? "?" : "")
            + string.Concat(c.ArraySpecifiers.Select(_ => "[]")),
        _ => "",
    };

    private static void BindDummyRefInitsToLocalTargets(List<BlockStatement> blocks)
    {
        foreach (var block in blocks)
        {
            if (block.Ancestors.Any(a => a is MethodDeclaration { ReturnType: ComposedType { HasRefSpecifier: true } }
                or PropertyDeclaration { ReturnType: ComposedType { HasRefSpecifier: true } }
                or IndexerDeclaration { ReturnType: ComposedType { HasRefSpecifier: true } }))
                continue;

            var refDecls = block.Statements.OfType<VariableDeclarationStatement>()
                .Where(d => d.Type is ComposedType { HasRefSpecifier: true } && d.Variables.Count == 1
                    && IsDummyRefInit(d.Variables.Single().Initializer))
                .ToList();
            if (refDecls.Count == 0) continue;

            foreach (var refDecl in refDecls)
            {
                var rv = refDecl.Variables.Single();
                foreach (var assign in block.Descendants.OfType<AssignmentExpression>())
                {
                    if (assign.Operator != AssignmentOperatorType.Assign
                        || assign.Left is not IdentifierExpression lid || lid.Identifier != rv.Name
                        || assign.Right is not DirectionExpression { FieldDirection: FieldDirection.Ref, Expression: var rhs })
                        continue;

                    var cur = rhs;
                    while (cur is ParenthesizedExpression pe) cur = pe.Expression;
                    while (cur is MemberReferenceExpression mr)
                    {
                        cur = mr.Target;
                        while (cur is ParenthesizedExpression pe2) cur = pe2.Expression;
                    }
                    if (cur is not IdentifierExpression targetId) continue;

                    var stmts = block.Statements.ToList();
                    var refIdx = stmts.IndexOf(refDecl);
                    var targetIdx = stmts.FindIndex(s => s is VariableDeclarationStatement { Type: not ComposedType { HasRefSpecifier: true } } td
                        && td.Variables.Any(v => v.Name == targetId.Identifier));
                    if (targetIdx < 0) continue;

                    var targetDecl = (VariableDeclarationStatement)stmts[targetIdx];

                    // The chain's root local is only a stand-in for the real target. When its type is not the ref
                    // local's element type, binding it would print `ref T x = ref other` (CS8173); keep the dummy ref.
                    if (!SameElementType((ComposedType)refDecl.Type, targetDecl.Type)) continue;

                    if (targetIdx > refIdx)
                    {
                        targetDecl.Remove();
                        block.Statements.InsertBefore(refDecl, targetDecl);
                    }
                    rv.Initializer = new DirectionExpression(FieldDirection.Ref, new IdentifierExpression(targetId.Identifier));
                    break;
                }
            }
        }
    }
}
