using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>
/// Shape-based compile repairs for erased generic collection locals and wide native integrals.
/// Kept separate from <see cref="CompileFixups"/> so these later additions do not grow the god file.
/// </summary>
internal static class ErasedCollectionRepairs
{
    private sealed class NodeScan
    {
        public List<MemberReferenceExpression> Members { get; } = [];
        public List<AssignmentExpression> Assignments { get; } = [];
        public List<VariableDeclarationStatement> Declarations { get; } = [];
        public List<ReturnStatement> Returns { get; } = [];
        public List<InvocationExpression> Invocations { get; } = [];
    }

    private sealed class IntegralScan
    {
        public List<AssignmentExpression> Assignments { get; } = [];
        public List<VariableDeclarationStatement> Declarations { get; } = [];
    }

    // One pre-order walk collects every node kind these repairs match. The rewrites only wrap
    // expressions inside the collected nodes; they never add or remove assignments, declarations
    // or returns. One walk is therefore equivalent to separate Collect calls, without rescans.
    private static NodeScan ScanNodes(SyntaxTree tree)
    {
        var scan = new NodeScan();
        AstWalk.ForEachNode(tree, node =>
        {
            switch (node)
            {
                case MemberReferenceExpression member: scan.Members.Add(member); break;
                case AssignmentExpression assignment: scan.Assignments.Add(assignment); break;
                case VariableDeclarationStatement declaration: scan.Declarations.Add(declaration); break;
                case ReturnStatement ret: scan.Returns.Add(ret); break;
                case InvocationExpression invocation: scan.Invocations.Add(invocation); break;
            }
        });
        return scan;
    }

    private static IntegralScan ScanIntegralNodes(SyntaxTree tree)
    {
        var scan = new IntegralScan();
        AstWalk.ForEachNode(tree, node =>
        {
            switch (node)
            {
                case AssignmentExpression assignment: scan.Assignments.Add(assignment); break;
                case VariableDeclarationStatement declaration: scan.Declarations.Add(declaration); break;
            }
        });
        return scan;
    }

    /// <summary>
    /// Runs the adjacent dictionary-member and incompatible-collection repairs on one shared tree
    /// walk. The later narrow-integral repair stays a separate walk because intervening passes can
    /// still rewrite assignments before it runs.
    /// </summary>
    internal static void ApplyEarly(SyntaxTree tree)
    {
        var scan = ScanNodes(tree);
        FixDictionaryMembers(scan.Members);
        CastIncompatibleCollections(scan.Assignments, scan.Declarations, scan.Returns);
        NarrowErasedPackableLists(scan.Invocations);
    }

    /// <summary>
    /// A MemoryPack-generated <c>Deserialize</c> method declares one <c>List&lt;T&gt;</c> local per
    /// serialized list field, in field order. Shared generic code erased some locals to
    /// <c>List&lt;object&gt;</c>, which does not satisfy <c>ListFormatter.DeserializePackable&lt;T&gt;</c>'s
    /// constraint (CS0311). The erased locals are the contiguous suffix of the field sequence: the
    /// typed locals before them cover the preceding fields. Recover each suffix element from that
    /// order and retarget its declaration and default initializer.
    /// </summary>
    private static void NarrowErasedPackableLists(List<InvocationExpression> invocations)
    {
        var byMethod = new Dictionary<MethodDeclaration, List<InvocationExpression>>();
        foreach (var inv in invocations)
        {
            if (inv.Target is not MemberReferenceExpression { MemberName: "DeserializePackable" }) continue;
            var method = inv.GetParent<MethodDeclaration>();
            if (method?.Body is null || method.Body.IsNull) continue;
            if (!byMethod.TryGetValue(method, out var calls)) byMethod[method] = calls = [];
            calls.Add(inv);
        }
        foreach (var (method, calls) in byMethod)
        {
            var declarations = method.Body.Descendants.OfType<VariableDeclarationStatement>()
                .Where(d => d.Variables.Count == 1).ToList();
            static bool IsListType(AstType type, string? elementName = null) => type switch
            {
                SimpleType st when st.Identifier == "List" && st.TypeArguments.Count == 1 =>
                    elementName is null || st.TypeArguments.First().ToString() == elementName,
                MemberType mt when mt.MemberName == "List" && mt.TypeArguments.Count == 1 =>
                    elementName is null || mt.TypeArguments.First().ToString() == elementName,
                _ => false,
            };
            static AstType? ListElement(AstType type) => type switch
            {
                SimpleType st when st.Identifier == "List" && st.TypeArguments.Count == 1 => st.TypeArguments.First(),
                MemberType mt when mt.MemberName == "List" && mt.TypeArguments.Count == 1 => mt.TypeArguments.First(),
                _ => null,
            };
            var erasedCalls = new List<(InvocationExpression Call, string Name)>();
            foreach (var call in calls)
            {
                foreach (var arg in call.Arguments)
                {
                    if (arg is not DirectionExpression { FieldDirection: FieldDirection.Ref, Expression: IdentifierExpression id }) continue;
                    var decl = declarations.FirstOrDefault(d => d.Variables.Single().Name == id.Identifier);
                    if (decl is null || !IsListType(decl.Type, "object")) continue;
                    erasedCalls.Add((call, id.Identifier));
                    break;
                }
            }
            if (erasedCalls.Count == 0) continue;

            var fieldTypes = new List<AstType>();
            foreach (var stmt in method.Body.Statements)
            {
                if (stmt is not VariableDeclarationStatement { Variables.Count: 1 } top) continue;
                if (ListElement(top.Type) is { } element && !IsObjectElementAst(element))
                    fieldTypes.Add(element.Clone());
            }
            if (fieldTypes.Count == 0)
            {
                var typeDecl = method.GetParent<TypeDeclaration>();
                if (typeDecl is not null)
                {
                    foreach (var field in typeDecl.Members.OfType<FieldDeclaration>())
                        if (ListElement(field.ReturnType) is { } element)
                            fieldTypes.Add(element.Clone());
                }
            }
            if (fieldTypes.Count < erasedCalls.Count) continue;

            // The method declares each serialized list field again in every branch, so the
            // declaration series is periodic with the field list as its period.
            var period = fieldTypes.Count;
            for (var p = 1; p <= fieldTypes.Count / 2; p++)
            {
                var repeats = true;
                for (var i = p; i < fieldTypes.Count; i++)
                {
                    if (fieldTypes[i].ToString() == fieldTypes[i % p].ToString()) continue;
                    repeats = false;
                    break;
                }
                if (repeats) { period = p; break; }
            }
            var prefix = fieldTypes.Take(period).ToList();
            if (prefix.Count < erasedCalls.Count) continue;
            var suffix = prefix.Skip(prefix.Count - erasedCalls.Count).ToList();
            if (suffix.Any(t => !IsConcreteListElementType(t)))
                continue;

            static bool IsObjectElementAst(AstType type) => type.ToString() is "object" or "System.Object";

            var replacements = new List<(VariableDeclarationStatement Decl, AstType Element)>();
            var valid = true;
            for (var i = 0; i < erasedCalls.Count; i++)
            {
                var name = erasedCalls[i].Name;
                var decl = declarations.FirstOrDefault(d => d.Variables.Single().Name == name);
                var variable = decl?.Variables.Single();
                if (decl is null || variable is null || !IsListType(decl.Type, "object")
                    || variable.Initializer is not DefaultValueExpression defaultInit
                    || !IsListType(defaultInit.Type, "object"))
                {
                    valid = false;
                    break;
                }
                var useCount = method.Body.Descendants.OfType<IdentifierExpression>()
                    .Count(id => id.Identifier == name);
                var refUseCount = erasedCalls.Count(e => e.Name == name);
                if (useCount != refUseCount)
                {
                    valid = false;
                    break;
                }
                replacements.Add((decl, suffix[i]));
            }
            if (!valid) continue;
            foreach (var (decl, element) in replacements)
            {
                AstType NewList()
                {
                    var list = new SimpleType("List");
                    list.TypeArguments.Add(element.Clone());
                    return list;
                }
                decl.Type = NewList();
                var variable = decl.Variables.Single();
                variable.Initializer = new DefaultValueExpression(NewList());
            }
        }

        static bool IsConcreteListElementType(AstType type)
        {
            var text = type.ToString();
            if (text is "object" or "System.Object") return false;
            var bare = type is SimpleType { TypeArguments.Count: 0 } st ? st.Identifier
                : type is PrimitiveType pt ? pt.Keyword : text;
            return bare is not ("bool" or "byte" or "sbyte" or "short" or "ushort" or "int" or "uint"
                or "long" or "ulong" or "float" or "double" or "decimal" or "char" or "string" or "nint" or "nuint");
        }
    }

    /// <summary>
    /// A dictionary <c>Values</c>/<c>Keys</c> member access whose receiver was erased to <c>object</c> does
    /// not bind (CS1061). When the surrounding cast already names <c>Dictionary&lt;K,V&gt;.KeyCollection</c> or
    /// <c>ValueCollection</c>, that cast's dictionary type is the concrete receiver the member belongs to.
    /// </summary>
    internal static void FixErasedDictionaryMemberAccess(SyntaxTree tree) =>
        FixDictionaryMembers(ScanNodes(tree).Members);

    private static void FixDictionaryMembers(List<MemberReferenceExpression> members)
    {
        static bool IsDictionaryType(AstType type) => type switch
        {
            SimpleType simple => simple.Identifier == "Dictionary" && simple.TypeArguments.Count == 2,
            MemberType member => member.MemberName == "Dictionary" && member.TypeArguments.Count == 2,
            _ => false,
        };
        foreach (var member in members)
        {
            if (member.Parent is null || member.Target is null) continue;
            if (member.MemberName is not ("Values" or "Keys")) continue;
            var receiverType = member.Target.Annotation<ResolveResult>()?.Type
                ?? member.Target.Annotation<LocalResolveResult>()?.Type;
            if (receiverType is not null && !receiverType.IsKnownType(KnownTypeCode.Object)) continue;
            // Follow only wrapper casts/parentheses from the member expression itself. A member nested
            // inside another call or binary expression is not the operand of this collection cast.
            AstNode current = member;
            for (var parent = member.Parent; parent is not null; parent = parent.Parent)
            {
                if (parent is ParenthesizedExpression) { current = parent; continue; }
                if (parent is CastExpression cast && ReferenceEquals(cast.Expression, current))
                {
                    if (cast.Type is MemberType { Target: AstType dictionaryType } collectionType
                        && collectionType.MemberName is ("KeyCollection" or "ValueCollection")
                        && IsDictionaryType(dictionaryType))
                    {
                        var receiver = member.Target.Detach();
                        member.Target = new ParenthesizedExpression(new CastExpression((AstType)dictionaryType.Clone(), receiver));
                        break;
                    }
                    current = cast;
                    continue;
                }
                break;
            }
        }
    }

    /// <summary>
    /// A dictionary/local or return expression whose erased generic body moves between the two lifted
    /// collection shapes (<c>Dictionary&lt;K,V&gt;</c> and <c>List&lt;T&gt;</c>) does not bind implicitly
    /// (CS0029). An explicit object-mediated cast preserves the runtime identity the native code had.
    /// </summary>
    internal static void CastIncompatibleCollectionMismatches(SyntaxTree tree)
    {
        var scan = ScanNodes(tree);
        CastIncompatibleCollections(scan.Assignments, scan.Declarations, scan.Returns);
    }

    private static void CastIncompatibleCollections(
        List<AssignmentExpression> assignments,
        List<VariableDeclarationStatement> declarations,
        List<ReturnStatement> returns)
    {
        foreach (var assign in assignments)
        {
            if (assign.Operator != AssignmentOperatorType.Assign) continue;
            if (UnwrapParens(assign.Left) is not IdentifierExpression left) continue;
            var targetAst = DeclaredTypeAst(assign, left.Identifier);
            if (targetAst is null) continue;
            var targetKind = ShapeOfAst(targetAst);
            if (targetKind is not (CollectionShape.List or CollectionShape.Dictionary)) continue;
            var sourceKind = ExpressionShape(assign.Right, assign);
            if (sourceKind is not (CollectionShape.List or CollectionShape.Dictionary)) continue;
            if (sourceKind == targetKind) continue;
            assign.Right = ObjectMediatedCast(targetAst, assign.Right);
        }
        foreach (var vds in declarations)
        {
            var targetKind = ShapeOfAst(vds.Type);
            if (targetKind is not (CollectionShape.List or CollectionShape.Dictionary)) continue;
            foreach (var variable in vds.Variables)
            {
                if (variable.Initializer.IsNull) continue;
                var sourceKind = ExpressionShape(variable.Initializer, vds);
                if (sourceKind is not (CollectionShape.List or CollectionShape.Dictionary)) continue;
                if (sourceKind == targetKind) continue;
                variable.Initializer = ObjectMediatedCast(vds.Type, variable.Initializer);
            }
        }
        foreach (var ret in returns)
        {
            if (ret.Expression.IsNull) continue;
            var owner = EnclosingReturnType(ret);
            if (owner is null) continue;
            var targetKind = ShapeOfAst(owner);
            if (targetKind is not (CollectionShape.List or CollectionShape.Dictionary)) continue;
            var sourceKind = ExpressionShape(ret.Expression, ret);
            if (sourceKind is not (CollectionShape.List or CollectionShape.Dictionary)) continue;
            if (sourceKind == targetKind) continue;
            ret.Expression = ObjectMediatedCast(owner, ret.Expression);
        }

        static Expression ObjectMediatedCast(AstType target, Expression source)
        {
            var value = source.Detach();
            return new CastExpression(target.Clone(),
                new ParenthesizedExpression(new CastExpression(new PrimitiveType("object"), value)));
        }

        static AstType? DeclaredTypeAst(AstNode site, string name)
        {
            for (var anc = site.Parent; anc is not null; anc = anc.Parent)
            {
                switch (anc)
                {
                    case BlockStatement block:
                        foreach (var statement in block.Statements)
                        {
                            if (statement is not VariableDeclarationStatement declaration) continue;
                            if (declaration.Variables.Any(v => v.Name == name)) return declaration.Type;
                        }
                        break;
                    case MethodDeclaration method:
                        return method.Parameters.FirstOrDefault(p => p.Name == name)?.Type;
                    case ConstructorDeclaration ctor:
                        return ctor.Parameters.FirstOrDefault(p => p.Name == name)?.Type;
                    case LambdaExpression lambda:
                        if (lambda.Parameters.FirstOrDefault(p => p.Name == name) is { } lp) return lp.Type;
                        break;
                    case AnonymousMethodExpression anon:
                        if (anon.Parameters.FirstOrDefault(p => p.Name == name) is { } amp) return amp.Type;
                        break;
                    case TypeDeclaration:
                        return null;
                }
            }
            return null;
        }

        static AstType? EnclosingReturnType(ReturnStatement ret)
        {
            for (var anc = ret.Parent; anc is not null; anc = anc.Parent)
            {
                switch (anc)
                {
                    case MethodDeclaration method: return method.ReturnType;
                    case PropertyDeclaration property: return property.ReturnType;
                    case Accessor { Parent: PropertyDeclaration parent }: return parent.ReturnType;
                    // A lambda/anonymous/local-function return belongs to its own target, not the
                    // enclosing member's return type.
                    case LambdaExpression or AnonymousMethodExpression or LocalFunctionDeclarationStatement:
                    case TypeDeclaration:
                        return null;
                }
            }
            return null;
        }

        static CollectionShape ExpressionShape(Expression expr, AstNode site)
        {
            var annotationType = expr.Annotation<ResolveResult>()?.Type ?? expr.Annotation<LocalResolveResult>()?.Type;
            if (annotationType is not null)
            {
                var kind = ShapeOf(annotationType);
                if (kind != CollectionShape.None) return kind;
            }
            expr = UnwrapParens(expr);
            if (expr is IdentifierExpression id)
                return ShapeOfAst(DeclaredTypeAst(site, id.Identifier));
            if (expr is CastExpression cast)
                return ShapeOfAst(cast.Type);
            if (expr is ObjectCreateExpression create)
                return ShapeOfAst(create.Type);
            return CollectionShape.None;
        }

        static CollectionShape ShapeOf(IType type)
        {
            if (type.Namespace == "System.Collections.Generic")
            {
                var def = type.Name;
                if (def == "List" || def.StartsWith("List`", StringComparison.Ordinal)) return CollectionShape.List;
                if (def == "Dictionary" || def.StartsWith("Dictionary`", StringComparison.Ordinal)) return CollectionShape.Dictionary;
            }
            return CollectionShape.None;
        }

        static CollectionShape ShapeOfAst(AstType? type)
        {
            var (name, genericArgs) = type switch
            {
                SimpleType simple => (simple.Identifier, simple.TypeArguments.Count),
                MemberType member => (member.MemberName, member.TypeArguments.Count),
                _ => (null, 0),
            };
            if (genericArgs == 0) return CollectionShape.None;
            if (name == "List") return CollectionShape.List;
            if (name == "Dictionary") return CollectionShape.Dictionary;
            return CollectionShape.None;
        }
    }

    private enum CollectionShape { None, List, Dictionary }

    /// <summary>
    /// A narrow integral local assigned a <c>long</c>/<c>ulong</c> value (native intrinsic result, long local or
    /// long literal) does not bind implicitly (CS0266). The lifted arithmetic kept the 64-bit width; an explicit
    /// cast spells the native truncation where the assignment already had to convert.
    /// </summary>
    internal static void CastNarrowIntegralAssignments(SyntaxTree tree)
    {
        var scan = ScanIntegralNodes(tree);
        foreach (var assign in scan.Assignments)
        {
            if (assign.Operator != AssignmentOperatorType.Assign) continue;
            if (UnwrapParens(assign.Left) is not IdentifierExpression leftId) continue;
            if (NarrowLeftKeyword(assign.Left, leftId.Identifier) is not { } narrow) continue;
            if (WideRightKeyword(assign.Right, assign) is not { } wide) continue;
            assign.Right = NarrowCast(narrow, wide, assign.Right);
        }
        foreach (var vds in scan.Declarations)
        {
            foreach (var variable in vds.Variables)
            {
                if (variable.Initializer.IsNull) continue;
                var narrow = PrimitiveKeyword(vds.Type) is { } kw && IsNarrowIntegral(kw) ? kw : null;
                if (narrow is null && vds.Type.Annotation<TypeResolveResult>()?.Type is { } leftType)
                    narrow = NarrowIntegral(leftType);
                if (narrow is null) continue;
                if (WideRightKeyword(variable.Initializer, vds) is not { } wide) continue;
                variable.Initializer = NarrowCast(narrow, wide, variable.Initializer);
            }
        }

        static Expression NarrowCast(string narrow, string wide, Expression right)
        {
            var operand = right.Clone();
            Expression cast = new CastExpression(new PrimitiveType(narrow), operand);
            if (operand is PrimitiveExpression { Value: long lv } && !FitsNarrow(narrow, lv)
                || operand is PrimitiveExpression { Value: ulong uv } && !FitsNarrowUnsigned(narrow, uv))
                cast = new UncheckedExpression(cast);
            return cast;
        }

        static bool FitsNarrow(string keyword, long value) => keyword switch
        {
            "int" => value is >= int.MinValue and <= int.MaxValue,
            "uint" => value is >= 0 and <= uint.MaxValue,
            "short" => value is >= short.MinValue and <= short.MaxValue,
            "ushort" => value is >= 0 and <= ushort.MaxValue,
            "sbyte" => value is >= sbyte.MinValue and <= sbyte.MaxValue,
            "byte" => value is >= 0 and <= byte.MaxValue,
            "char" => value is >= char.MinValue and <= char.MaxValue,
            _ => true,
        };

        static bool FitsNarrowUnsigned(string keyword, ulong value) => keyword switch
        {
            "int" => value <= (ulong)int.MaxValue,
            "uint" => value <= uint.MaxValue,
            "short" => value <= (ulong)short.MaxValue,
            "ushort" => value <= ushort.MaxValue,
            "sbyte" => value <= (ulong)sbyte.MaxValue,
            "byte" => value <= byte.MaxValue,
            "char" => value <= char.MaxValue,
            _ => true,
        };

        static string? NarrowLeftKeyword(Expression left, string name)
        {
            var type = left.Annotation<ResolveResult>()?.Type ?? left.Annotation<LocalResolveResult>()?.Type;
            if (type is not null && NarrowIntegral(type) is { } fromType) return fromType;
            // A stale annotation (for example a wide native type on a node whose emitted declaration
            // is int) must not mask the declared narrow local the C# compiler will bind.
            return DeclaredKeyword(left, name) is { } declared && IsNarrowIntegral(declared) ? declared : null;
        }

        static string? WideRightKeyword(Expression right, AstNode site)
        {
            right = UnwrapParens(right);
            if (right is UncheckedExpression ue) right = UnwrapParens(ue.Expression);
            if (right is CastExpression ce)
            {
                if (PrimitiveKeyword(ce.Type) is { } castKw && castKw is "long" or "ulong") return castKw;
                return null;
            }
            var type = right.Annotation<ResolveResult>()?.Type ?? right.Annotation<LocalResolveResult>()?.Type;
            if (type is not null)
            {
                if (type.IsKnownType(KnownTypeCode.Int64)) return "long";
                if (type.IsKnownType(KnownTypeCode.UInt64)) return "ulong";
            }
            switch (right)
            {
                case PrimitiveExpression { Value: long }: return "long";
                case PrimitiveExpression { Value: ulong }: return "ulong";
                case IdentifierExpression id:
                {
                    var declared = DeclaredKeyword(right, id.Identifier);
                    return declared is "long" or "ulong" ? declared : null;
                }
                case InvocationExpression { Target: MemberReferenceExpression mr }:
                    if (mr.MemberName is "CallNative" or "Asm") return "long";
                    if (mr.MemberName is "Reinterpret" && mr.TypeArguments.Count == 1
                        && PrimitiveKeyword(mr.TypeArguments.First()) is { } kw && kw is "long" or "ulong")
                        return kw;
                    break;
            }
            return null;
        }

        static string? DeclaredKeyword(AstNode site, string name)
        {
            for (var anc = site.Parent; anc is not null; anc = anc.Parent)
            {
                switch (anc)
                {
                    case BlockStatement block:
                        foreach (var statement in block.Statements)
                        {
                            if (statement is not VariableDeclarationStatement declaration) continue;
                            if (declaration.Variables.Any(v => v.Name == name))
                                return PrimitiveKeyword(declaration.Type);
                        }
                        break;
                    case MethodDeclaration method:
                        return method.Parameters.FirstOrDefault(p => p.Name == name) is { } mp
                            ? PrimitiveKeyword(mp.Type) : null;
                    case ConstructorDeclaration ctor:
                        return ctor.Parameters.FirstOrDefault(p => p.Name == name) is { } cp
                            ? PrimitiveKeyword(cp.Type) : null;
                    case LambdaExpression lambda:
                        if (lambda.Parameters.FirstOrDefault(p => p.Name == name) is { } lp)
                            return PrimitiveKeyword(lp.Type);
                        break;
                    case AnonymousMethodExpression anon:
                        if (anon.Parameters.FirstOrDefault(p => p.Name == name) is { } amp)
                            return PrimitiveKeyword(amp.Type);
                        break;
                    case TypeDeclaration:
                        return null;
                }
            }
            return null;
        }

        static string? PrimitiveKeyword(AstType type) => type switch
        {
            PrimitiveType p => p.Keyword,
            SimpleType { Identifier: var id } when IsNarrowOrWide(id) => id,
            _ => null,
        };

        static bool IsNarrowOrWide(string keyword) => keyword is
            "int" or "uint" or "short" or "ushort" or "sbyte" or "byte" or "char" or "long" or "ulong";

        static bool IsNarrowIntegral(string keyword) => keyword is
            "int" or "uint" or "short" or "ushort" or "sbyte" or "byte" or "char";

        static string? NarrowIntegral(IType type) =>
            type.IsKnownType(KnownTypeCode.Int32) ? "int"
            : type.IsKnownType(KnownTypeCode.UInt32) ? "uint"
            : type.IsKnownType(KnownTypeCode.Int16) ? "short"
            : type.IsKnownType(KnownTypeCode.UInt16) ? "ushort"
            : type.IsKnownType(KnownTypeCode.SByte) ? "sbyte"
            : type.IsKnownType(KnownTypeCode.Byte) ? "byte"
            : type.IsKnownType(KnownTypeCode.Char) ? "char"
            : null;
    }

    internal static void RepairErasedGenericInference(IEnumerable<InvocationExpression> invocations)
    {
        foreach (var inv in invocations)
        {
            if (inv.Parent is null || inv.Arguments.Count < 2) continue;
            if (inv.Target is not MemberReferenceExpression target) continue;
            if (target.TypeArguments.Count > 1
                || target.TypeArguments.Count == 1 && target.TypeArguments.First().ToString() is not ("object" or "System.Object")) continue;
            var erased = -1;
            Expression? inner = null;
            for (var i = 0; i < inv.Arguments.Count; i++)
            {
                var arg = UnwrapParens(inv.Arguments.ElementAt(i));
                if (arg is CastExpression { Type: PrimitiveType { Keyword: "object" }, Expression: var castInner }
                    && UnwrapParens(castInner) is InvocationExpression { Target: MemberReferenceExpression { MemberName: "Asm" or "CallNative" or "Reinterpret" } })
                {
                    erased = i;
                    inner = castInner;
                    break;
                }
            }
            if (erased < 0 || inner is null) continue;
            AstType? candidate = null;
            var erasedArg = inv.Arguments.ElementAt(erased);
            for (var i = 0; i < inv.Arguments.Count && candidate is null; i++)
            {
                if (i == erased) continue;
                var arg = UnwrapParens(inv.Arguments.ElementAt(i));
                if (arg is not CastExpression cast) continue;
                var castType = cast.Type is ComposedType composed ? composed.BaseType : cast.Type;
                var typeArg = castType switch
                {
                    SimpleType { TypeArguments.Count: > 0 } st => st.TypeArguments.FirstOrDefault()?.Clone(),
                    MemberType { TypeArguments.Count: > 0 } mt => mt.TypeArguments.FirstOrDefault()?.Clone(),
                    _ => null,
                };
                if (typeArg is null || typeArg.ToString() is "object" or "System.Object") continue;
                candidate = typeArg;
            }
            if (candidate is null) continue;
            erasedArg.ReplaceWith(NativeIntrinsicsAst.Reinterpret(candidate.Clone(), inner.Detach()));
        }
    }

    private static Expression UnwrapParens(Expression e) =>
        e is ParenthesizedExpression p ? UnwrapParens(p.Expression) : e;
}
