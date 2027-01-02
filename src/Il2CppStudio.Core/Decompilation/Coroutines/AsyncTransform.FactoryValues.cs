using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Decompilation.Transforms;
using Il2CppStudio.Core.Diagnostics;
using ILVariable = ICSharpCode.Decompiler.IL.ILVariable;
using VariableKind = ICSharpCode.Decompiler.IL.VariableKind;
using static Il2CppStudio.Core.Decompilation.Coroutines.AsyncStateMachineInfo;

namespace Il2CppStudio.Core.Decompilation.Coroutines;

public static partial class AsyncTransform
{
    private sealed partial class FactoryProof
    {
        private readonly HashSet<string> variants = [];
        private readonly HashSet<string> zeroBuilders = [];
        private readonly Dictionary<string, ILVariable?> bindings = [];
        private readonly Dictionary<string, Origin> origins = [];
        // Null denotes the enclosing instance. An absent Origin means no proof.
        private sealed record Origin(string? Parameter, AstType Type);

        private string? CheckCapture(TypeDeclaration outer)
        {
            if (factory.Modifiers.HasFlag(Modifiers.Static))
                return info.OuterThis is null ? null : CopyMismatch + "outer-this";

            if (info.OuterThis is null)
            {
                // A renamed capture must be an unambiguous surplus field. The
                // write proof still has to bind this precise field to 'this'.
                if (info.Copies.Count != parameters.Count + 1
                    || info.Copies.Where(p => !parameters.ContainsKey(p.Value) && OwnerType(info.Fields[p.Key], outer))
                        .ToArray() is not [var capture]) return CopyMismatch + "outer-this";
                info.OuterThis = capture.Key;
                info.Copies.Remove(capture.Key);
                variants.Add("outer-renamed");
            }
            var type = info.Fields[info.OuterThis];
            if (!OwnerType(type, outer)) return CopyMismatch + "outer-type";
            if (type is not SimpleType simple || simple.Identifier != outer.Name) variants.Add("outer-qualified");
            return null;
        }

        private bool OwnerType(AstType type, TypeDeclaration outer)
        {
            var owner = outer.GetSymbol() as ITypeDefinition ?? (factory.GetSymbol() as IMethod)?.DeclaringTypeDefinition
                ?? (info.Type.GetSymbol() as ITypeDefinition)?.DeclaringTypeDefinition;
            if (type.Annotation<TypeResolveResult>()?.Type is { } resolved)
                return owner is not null && owner.Equals(resolved.GetDefinition())
                    && resolved.TypeArguments.SequenceEqual(owner.TypeParameters);
            // Unbound syntax has to spell the enclosing declaration in this
            // scope or provide its full path, including any enclosing types.
            if (type is not (SimpleType or MemberType)) return false;
            if (outer.TypeParameters.Count != 0 || outer.Ancestors.OfType<TypeDeclaration>().Any(t => t.TypeParameters.Count != 0))
                return false;
            if (type is SimpleType { TypeArguments.Count: 0 } s && s.Identifier == outer.Name) return true;
            var path = string.Join(".", outer.Ancestors.Reverse().Select(n => n switch
            {
                NamespaceDeclaration ns => ns.Name,
                TypeDeclaration t => t.Name,
                _ => null,
            }).Where(s => s is not null).Append(outer.Name));
            var name = type.ToString();
            return name == path || name == "global::" + path;
        }

        private void CountMismatch(int count)
        {
            var reason = count < info.Copies.Count ? "extra" : "missing";
            bool Missing(string name, AstType type) => parameters.TryGetValue(name, out var p)
                && p.Parameter.Type is { } parameterType && SameType(parameterType, type) && !info.Copies.ContainsValue(name);
            if (count > info.Copies.Count && (info.HoistedLocals.Values.Any(h => Missing(h.Name, h.Type))
                || factory.Body!.Statements.Any(s => Store(s) is { Left: MemberReferenceExpression field,
                    Right: IdentifierExpression id } && info.HoistedLocals.TryGetValue(field.MemberName, out var h)
                    && Missing(id.Identifier, h.Type)))) reason = "hoisted-not-copy";
            ShapeCounters.Hit("async:factory:copies:count:" + reason);
        }

        private void CountExtra(Statement statement, string kind)
        {
            var store = (statement as ExpressionStatement)?.Expression as AssignmentExpression;
            var value = store?.Right ?? (statement is VariableDeclarationStatement { Variables.Count: 1 } d ? d.Variables.Single().Initializer : null);
            var destination = store?.Left;
            while (destination is MemberReferenceExpression member && !Known(member.Target, machine)) destination = member.Target;
            var field = destination is MemberReferenceExpression access ? access.MemberName : null;
            var role = kind == "discard" && store?.Left is IdentifierExpression discard && CompileFixups.IsDiscard(discard)
                    && !names.Contains("_") ? "discard"
                : kind == "local-declaration" || store?.Left is IdentifierExpression id && Known(id, names)
                    && !parameters.ContainsKey(id.Identifier) ? "local-alias"
                : field is null ? "unknown" : field == info.State ? "state" : field == info.Builder ? "builder"
                : info.Awaiters.Contains(field) ? "awaiter" : info.HoistedLocals.ContainsKey(field) ? "hoisted"
                : info.Copies.ContainsKey(field) ? "copy" : field == info.OuterThis ? "outer" : "unknown";
            var rhs = value switch
            {
                null => "none",
                DefaultValueExpression => "default",
                PrimitiveExpression or NullReferenceExpression or UnaryOperatorExpression
                    { Operator: UnaryOperatorType.Minus, Expression: PrimitiveExpression } => "literal",
                IdentifierExpression x when parameters.ContainsKey(x.Identifier) && x.GetSymbol() is not IMember => "parameter",
                IdentifierExpression x when Known(x, names) => "local-alias",
                ThisReferenceExpression => "this",
                ObjectCreateExpression or InvocationExpression { Target: MemberReferenceExpression { MemberName: "Create" } } => "create",
                InvocationExpression => "call",
                MemberReferenceExpression or IdentifierExpression => "member",
                _ => "other",
            };
            if (role == "builder" && started != Slot.None) ShapeCounters.Hit("async:factory:clear:declined:after-start");
            var prefix = "async:factory:extra:" + kind;
            ShapeCounters.Hit(prefix + ":destination:" + role);
            ShapeCounters.Hit(prefix + ":rhs:" + rhs);
            ShapeCounters.Hit(prefix + ":pair:" + role + ":" + rhs);
        }

        private bool Local(IdentifierExpression id, AstType type)
        {
            var slot = id.Annotation<ILVariableResolveResult>()?.Variable;
            return id.TypeArguments.Count == 0 && id.GetSymbol() is not (IMember or IParameter)
                && bindings.TryGetValue(id.Identifier, out var binding) && ReferenceEquals(slot, binding)
                && MatchesResolved(id, type);
        }

        private Origin? Source(Expression value)
        {
            if (value is IdentifierExpression { TypeArguments.Count: 0 } id && id.GetSymbol() is not IMember)
            {
                if (origins.TryGetValue(id.Identifier, out var origin))
                    return Local(id, scratch[id.Identifier]) ? origin : null;
                if (!parameters.TryGetValue(id.Identifier, out var p) || p.Parameter.Type is not { } type) return null;
                var slot = id.Annotation<ILVariableResolveResult>()?.Variable;
                var binding = p.Parameter.Annotation<ILVariableResolveResult>()?.Variable;
                if (slot is not null && (slot.Kind != VariableKind.Parameter || slot.Index != p.Index)
                    || binding is not null && !ReferenceEquals(binding, slot)
                    || id.GetSymbol() is IParameter symbol && !Equals(symbol, p.Parameter.GetSymbol())
                    || !MatchesResolved(id, type)) return null;
                return new(id.Identifier, type);
            }
            if (info.OuterThis is not { } self) return null;
            var owner = info.Fields[self];
            if (value is ThisReferenceExpression && MatchesResolved(value, owner)) return new(null, owner);
            if (Reinterpret(value, owner, e => e is ThisReferenceExpression && MatchesResolved(e, owner)
                || e is IdentifierExpression local && origins.TryGetValue(local.Identifier, out var alias)
                    && alias.Parameter is null && Local(local, scratch[local.Identifier]), out _))
            {
                variants.Add("outer-unsafe-as");
                return new(null, owner);
            }
            return null;
        }

        private bool Scratch(AstType type, VariableInitializer local)
        {
            if (names.Contains(local.Name) || type is ComposedType { HasRefSpecifier: true }) return false;
            Origin? source = null;
            if (local.Initializer is { } init)
            {
                if (!SimpleValue(init, type, out source) && !(AliasType(type) && Default(init, type))) return false;
                if (IsVar(type)) type = source!.Type;
            }
            else if (type is not PrimitiveType { Keyword: "bool" or "int" or "long" }
                && !AliasType(type)) return false;
            var binding = local.Annotation<ILVariableResolveResult>()?.Variable;
            if (binding?.Kind == VariableKind.Parameter) return false;
            names.Add(local.Name);
            scratch.Add(local.Name, type);
            bindings.Add(local.Name, binding);
            if (local.Initializer is null) unassigned.Add(local.Name);
            else Remember(local.Name, source);
            return true;
        }

        private bool AliasType(AstType type) => !IsVar(type) && !SameType(type, info.BuilderType)
            && !info.MachineType(type) && (parameters.Values.Any(p => p.Parameter.Type is { } t && SameType(t, type))
                || info.OuterThis is { } self && SameType(type, info.Fields[self]));

        private void Remember(string name, Origin? source)
        {
            unassigned.Remove(name);
            if (source is null) origins.Remove(name);
            else origins[name] = source;
        }

        private bool SimpleValue(Expression value, AstType type, out Origin? source)
        {
            source = Source(value);
            if (source is not null) return IsVar(type) || SameType(type, source.Type);
            if (type is not PrimitiveType { Keyword: "bool" or "int" or "long" }) return false;
            return Initializer(value, type) is not null
                || value is IdentifierExpression id && scratch.TryGetValue(id.Identifier, out var known)
                    && !unassigned.Contains(id.Identifier) && SameType(known, type) && Local(id, known);
        }

        internal static Expression? Initializer(Expression value, AstType type)
        {
            // Re-emit default(T) even for a target-typed default in the lift.
            if (Default(value, type)) return new DefaultValueExpression(type.Clone());
            if (value is NullReferenceExpression && (type.Annotation<TypeResolveResult>()?.Type.IsReferenceType == true
                || type is PrimitiveType { Keyword: "object" or "string" })) return value.Clone();
            var literal = value is UnaryOperatorExpression { Operator: UnaryOperatorType.Minus,
                Expression: PrimitiveExpression { Value: int or long } operand } ? operand : value as PrimitiveExpression;
            var keyword = literal?.Value switch
            {
                bool => "bool", int => "int", long => "long", uint => "uint", ulong => "ulong",
                string => "string", char => "char", float => "float", double => "double", decimal => "decimal",
                _ => null,
            };
            if (keyword is null || !(type is PrimitiveType primitive && primitive.Keyword == keyword
                || IsBcl(type, literal!.Value!.GetType().FullName!))) return null;
            return MatchesResolved(value, type) ? value.Clone() : null;
        }

        private bool OuterStorage(Expression left, string capture)
        {
            if (!Reinterpret(left, info.Fields[capture], e => MachineField(e, out var f) && f == capture, out _))
                return false;
            variants.Add("outer-unsafe-as");
            return true;
        }

        // A custom Create may install a non-null runner. Only clears of
        // fresh storage before the mandatory whole-builder write are dead.
        private bool ClearRunner(Expression left, Expression right)
        {
            if (left is not MemberReferenceExpression access) return false;
            var path = new Stack<MemberReferenceExpression>();
            Expression root = access;
            while (root is MemberReferenceExpression part)
            {
                path.Push(part);
                root = part.Target;
                if (MachineField(root, out var field) && field == info.Builder
                    || Known(root, zeroBuilders) && Known(root, pending)) break;
            }
            if (!(MachineField(root, out var name) && name == info.Builder
                || Known(root, zeroBuilders) && Known(root, pending))) return false;

            static bool Decline(string reason)
            {
                if (ShapeCounters.Enabled) ShapeCounters.Hit("async:factory:clear:declined:" + reason);
                return false;
            }
            if (written.Contains(info.Builder)) return Decline("after-write");
            var declared = info.BuilderType.Annotation<TypeResolveResult>()?.Type;
            var storage = root.Annotation<ResolveResult>()?.Type;
            if (declared is not null && storage is not null && !declared.Equals(storage)) return Decline("root-type");
            if ((declared ?? storage) is not { Kind: TypeKind.Struct } owner) return Decline("builder-type");
            var nested = path.Count > 1;
            while (path.TryPop(out var member))
            {
                if (owner.Kind != TypeKind.Struct || member.TypeArguments.Count != 0) return Decline("indirect");
                var symbol = member.GetSymbol();
                // A lost member binding can be recovered from an independently
                // bound receiver, with one unambiguous field on that struct.
                if (symbol is null && member.Annotation<ResolveResult>() is null
                    && member.Target.Annotation<ResolveResult>() is { } target && target.Type.Equals(owner)
                    && owner.GetMembers(m => m.Name == member.MemberName).Take(2).ToArray() is [IField unique])
                {
                    symbol = unique;
                    variants.Add("builder-clear-resolved");
                }
                if (symbol is null) return Decline("missing-symbol");
                if (symbol is not IField { IsStatic: false, IsReadOnly: false, IsVolatile: false, IsConst: false } field
                    || field.Name != member.MemberName || !owner.Equals(field.DeclaringType)
                    || member.Annotation<ResolveResult>() is { } resolution && !field.ReturnType.Equals(resolution.Type))
                    return Decline("field-identity");
                owner = field.ReturnType;
            }
            if (right is NullReferenceExpression)
            {
                if (owner.IsReferenceType != true) return Decline("null-value-type");
            }
            else if (right is DefaultValueExpression d)
            {
                if (d.Type is not null && !(d.Type.Annotation<TypeResolveResult>() is { } t ? owner.Equals(t.Type)
                    : SameType(new TypeSystemAstBuilder().ConvertType(owner), d.Type))) return Decline("default-type");
            }
            else if (right is PrimitiveExpression literal)
            {
                if (literal.Value is not (false or 0 or 0L or 0u or 0UL or '\0')) return Decline("nonzero");
                if (literal.Value.GetType().FullName != owner.FullName
                    || literal.Annotation<ResolveResult>() is { } value && !owner.Equals(value.Type))
                    return Decline("literal-type");
                variants.Add("builder-clear-literal");
            }
            else return Decline("value");
            if (nested) variants.Add("builder-clear-nested");
            variants.Add("builder-field-clear");
            return true;
        }
    }

    // Each interior link must be an actual offset-zero field of the
    // previous value type. No reference dereference or property access.
    private static bool Reinterpret(Expression value, AstType expected, Func<Expression, bool> isRoot, out Expression root)
    {
        root = value;
        if (value is not InvocationExpression { Arguments.Count: 1, Target: MemberReferenceExpression
                { MemberName: "As", TypeArguments.Count: 2 } cast } call
            || call.Arguments.Single() is not DirectionExpression { FieldDirection: FieldDirection.Ref } reference
            || !RuntimeUnsafe(call, cast) || !SameType(cast.TypeArguments.Last(), expected)) return false;

        root = reference.Expression;
        var from = cast.TypeArguments.First();
        if (isRoot(root)) return SameType(from, expected);
        return OffsetZeroStorage(expected, isRoot, ref root, from.Annotation<TypeResolveResult>()?.Type);
    }

    private static bool OffsetZeroStorage(AstType expected, Func<Expression, bool> isRoot, ref Expression root, IType? type)
    {
        if (type is null || expected.Annotation<TypeResolveResult>()?.Type is not { } owner) return false;
        do
        {
            if (root is not MemberReferenceExpression { TypeArguments.Count: 0 } member
                || member.GetSymbol() is not IField { DeclaringType: { } parent, IsVolatile: false } field
                || field.Name != member.MemberName || !type.Equals(field.ReturnType)
                || member.Target.Annotation<ResolveResult>() is { } target && !parent.Equals(target.Type)
                || !CompileFixups.IsOffsetZeroField(field, parent)) return false;
            root = member.Target;
            type = parent;
        } while (!isRoot(root));
        return type.Equals(owner);
    }
}
