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
    private static bool IsIntMinValueConstant(Expression e) => UnwrapParens(e) switch
    {
        PrimitiveExpression { Value: int.MinValue } => true,
        MemberReferenceExpression mr => mr.MemberName == "MinValue"
            && mr.Target is TypeReferenceExpression tre
            && (tre.Type is PrimitiveType { Keyword: "int" } || DottedName(tre.Type) == "int"),
        BinaryOperatorExpression { Operator: BinaryOperatorType.BitwiseOr } b =>
            (IsIntMinValueConstant(b.Left) && IsZeroConstant(b.Right))
            || (IsZeroConstant(b.Left) && IsIntMinValueConstant(b.Right)),
        _ => false,
    };

    private static bool IsZeroConstant(Expression e) =>
        UnwrapParens(e) is PrimitiveExpression { Value: 0 };

    private static bool IsTypeParameterAst(AstType type, AstNode context)
    {
        if (type is not SimpleType { TypeArguments.Count: 0 } st) return false;
        for (var p = context.Parent; p is not null; p = p.Parent)
        {
            if (p is MethodDeclaration md && md.TypeParameters.Any(tp => tp.Name == st.Identifier)) return true;
            if (p is TypeDeclaration td && td.TypeParameters.Any(tp => tp.Name == st.Identifier)) return true;
        }
        return false;
    }

    private static bool TypeParameterHasMember(AstNode context, AstType type, string memberName, ICompilation? compilation)
    {
        if (compilation is null || type is not SimpleType { TypeArguments.Count: 0 } st) return false;
        var method = context.GetParent<MethodDeclaration>()?.GetSymbol() as IMethod;
        var tp = method?.TypeParameters.FirstOrDefault(p => p.Name == st.Identifier);
        return tp is not null && tp.GetMembers(m => m.Name == memberName).Any();
    }

    internal static bool IsInterfaceTypedLocal(Expression target, ICompilation? compilation)
    {
        if (target is not IdentifierExpression id) return false;
        static bool IsLoose(IType type) =>
            type.Kind is TypeKind.Interface or TypeKind.TypeParameter
            || type.IsKnownType(KnownTypeCode.Object);
        var decl = target.GetParent<MethodDeclaration>()?.Descendants.OfType<VariableDeclarationStatement>()
            .FirstOrDefault(v => v.Variables.Any(x => x.Name == id.Identifier));
        if (decl?.Type is not null)
        {
            var last = decl.Type.ToString().Split('.', '+', ':', '/').Last();
            if (last.Length > 1 && last[0] == 'I' && char.IsUpper(last[1])) return true;
            var declType = TypeFromPrinted(decl.Type, compilation, "");
            if (declType is not null) return IsLoose(declType);
        }
        var type = target.Annotation<ResolveResult>()?.Type ?? target.Annotation<LocalResolveResult>()?.Type;
        return type is not null && IsLoose(type);
    }

    internal static IType? TypeFromPrintedText(string text, ICompilation? compilation, string enclosingNs)
    {
        if (string.IsNullOrWhiteSpace(text) || compilation is null) return null;
        var trimmed = text.Trim();
        if (trimmed.StartsWith("global::")) trimmed = trimmed["global::".Length..];
        if (PrimitiveKnownTypeCode(trimmed) is { } primitiveCode && primitiveCode != KnownTypeCode.None)
            return compilation.FindType(primitiveCode);
        // Generic form: Name<Arg1, Arg2>
        var lt = trimmed.IndexOf('<');
        if (lt >= 0 && trimmed.EndsWith(">"))
        {
            var head = trimmed[..lt];
            var inner = trimmed[(lt + 1)..^1];
            var argTexts = SplitTopLevelCommas(inner);
            if (argTexts is { } args && args.Length > 0)
            {
                var def = FindSimpleForText(head, args.Length, compilation, enclosingNs);
                if (def is ITypeDefinition typeDef && typeDef.TypeParameterCount == args.Length)
                {
                    var resolved = new List<IType>(args.Length);
                    foreach (var argText in args)
                    {
                        var argType = TypeFromPrintedText(argText, compilation, enclosingNs);
                        if (argType is null || argType.Kind == TypeKind.Unknown) return null;
                        resolved.Add(argType);
                    }
                    return new ParameterizedType(typeDef, resolved.ToArray());
                }
                return def;
            }
            return null;
        }
        return FindSimpleForText(trimmed, 0, compilation, enclosingNs);
    }

    private static string[]? SplitTopLevelCommas(string inner)
    {
        var parts = new List<string>();
        var depth = 0;
        var start = 0;
        for (var i = 0; i < inner.Length; i++)
        {
            var c = inner[i];
            if (c == '<') depth++;
            else if (c == '>') depth--;
            else if (c == ',' && depth == 0)
            {
                parts.Add(inner[start..i]);
                start = i + 1;
            }
        }
        parts.Add(inner[start..]);
        return parts.Select(p => p.Trim()).Where(p => p.Length > 0).ToArray();
    }

    private static IType? FindSimpleForText(string name, int arity, ICompilation compilation, string enclosingNs)
    {
        var dotted = name.StartsWith("global::") ? name["global::".Length..] : name;
        var segments = dotted.Split('.');
        IType? TryNs(string ns, string typeName)
        {
            if (arity > 0)
            {
                var generic = compilation.FindType(new TopLevelTypeName(ns, typeName, arity));
                if (generic.Kind != TypeKind.Unknown) return generic;
            }
            var plain = compilation.FindType(new TopLevelTypeName(ns, typeName));
            return plain.Kind == TypeKind.Unknown ? null : plain;
        }
        for (var split = segments.Length - 1; split >= 1; split--)
        {
            if (TryNs(string.Join(".", segments.Take(split)), segments[^1]) is { } found) return found;
        }
        if (TryNs(enclosingNs, dotted) is { } inNs) return inNs;
        if (segments.Length == 1)
        {
            for (var ns = enclosingNs; ns.Length > 0;)
            {
                var cut = ns.LastIndexOf('.');
                ns = cut < 0 ? "" : ns[..cut];
                if (ns.Length > 0 && TryNs(ns, dotted) is { } found) return found;
            }
        }
        return TryNs("", dotted);
    }

    internal static IType? TypeFromPrinted(AstType printed, ICompilation? compilation, string enclosingNs)
    {
        if (compilation is null) return null;
        if (printed.Annotation<TypeResolveResult>()?.Type is { Kind: not TypeKind.Unknown } ann
            && !IsUnusableTypeCandidate(ann)) return ann;
        if (printed is PrimitiveType prim && PrimitiveKnownTypeCode(prim.Keyword) is { } primitiveCode
            && primitiveCode != KnownTypeCode.None)
            return compilation.FindType(primitiveCode);
        var printedArgs = printed switch
        {
            SimpleType { TypeArguments.Count: > 0 } st => st.TypeArguments.ToList(),
            MemberType { TypeArguments.Count: > 0 } mt => mt.TypeArguments.ToList(),
            _ => null,
        };
        var arity = printedArgs?.Count ?? 0;
        IType? CompleteGeneric(IType? found)
        {
            if (found is null || found.Kind == TypeKind.Unknown || arity == 0) return found;
            if (found is ITypeDefinition def && def.TypeParameterCount == arity)
            {
                var args = new List<IType>(arity);
                foreach (var argAst in printedArgs!)
                {
                    var argType = TypeFromPrinted(argAst, compilation, enclosingNs);
                    if (argType is null || argType.Kind == TypeKind.Unknown) return found;
                    args.Add(argType);
                }
                return new ParameterizedType(def, args.ToArray());
            }
            return found;
        }
        IType? FindSimple(string ns, string name)
        {
            IType? found = null;
            if (arity > 0)
            {
                var generic = compilation.FindType(new TopLevelTypeName(ns, name, arity));
                if (generic.Kind != TypeKind.Unknown) found = generic;
            }
            found ??= compilation.FindType(new TopLevelTypeName(ns, name));
            return found is null || found.Kind == TypeKind.Unknown ? null : CompleteGeneric(found);
        }
        var dotted = DottedName(printed);
        if (dotted is null) return null;
        if (dotted.StartsWith("global::", StringComparison.Ordinal))
            dotted = dotted["global::".Length..];
        else if (dotted.StartsWith("global.", StringComparison.Ordinal))
            dotted = dotted["global.".Length..];
        var segments = dotted.Split('.');
        for (var split = segments.Length - 1; split >= 1; split--)
        {
            if (FindSimple(string.Join(".", segments.Take(split)), segments[^1]) is { } found)
                return found;
        }
        // Nested types print with dots; the metadata reflection name separates nested segments with '+'.
        for (var split = segments.Length - 2; split >= 1; split--)
        {
            var nsPrefix = string.Join(".", segments.Take(split));
            var reflectionName = (nsPrefix.Length == 0 ? "" : nsPrefix + ".")
                + segments[split] + (arity > 0 ? $"`{arity}" : "")
                + "+" + string.Join("+", segments.Skip(split + 1));
            if (compilation.FindType(new FullTypeName(reflectionName)) is { Kind: not TypeKind.Unknown } nested)
                return CompleteGeneric(nested);
        }
        if (FindSimple(enclosingNs, dotted) is { } inNs) return inNs;
        if (segments.Length == 1)
        {
            // An unqualified type usually arrives through a using directive.
            foreach (var uns in AstWalk.UsingNamespaces(printed))
            {
                if (FindSimple(uns, dotted) is { } found) return found;
            }
            for (var ns = enclosingNs; ns.Length > 0;)
            {
                var cut = ns.LastIndexOf('.');
                ns = cut < 0 ? "" : ns[..cut];
                if (ns.Length > 0 && FindSimple(ns, dotted) is { } found) return found;
            }
        }
        return FindSimple("", dotted);
    }

    private static KnownTypeCode PrimitiveKnownTypeCode(string keyword) => keyword switch
    {
        "bool" => KnownTypeCode.Boolean,
        "char" => KnownTypeCode.Char,
        "sbyte" => KnownTypeCode.SByte,
        "byte" => KnownTypeCode.Byte,
        "short" => KnownTypeCode.Int16,
        "ushort" => KnownTypeCode.UInt16,
        "int" => KnownTypeCode.Int32,
        "uint" => KnownTypeCode.UInt32,
        "long" => KnownTypeCode.Int64,
        "ulong" => KnownTypeCode.UInt64,
        "float" => KnownTypeCode.Single,
        "double" => KnownTypeCode.Double,
        "decimal" => KnownTypeCode.Decimal,
        "object" => KnownTypeCode.Object,
        "string" => KnownTypeCode.String,
        "void" => KnownTypeCode.Void,
        "nint" => KnownTypeCode.IntPtr,
        "nuint" => KnownTypeCode.UIntPtr,
        _ => KnownTypeCode.None,
    };

}
