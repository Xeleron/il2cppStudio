using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Decompilation.Transforms;

namespace Il2CppStudio.Core.Decompilation.Transforms.Hygiene;

/// <summary>Repairs declarations C# forbids on an interop type.</summary>
internal static class InteropTypeRepair
{
    /// <summary>
    /// A type marked <c>[ComImport]</c> is a declaration the runtime is supposed to supply: C# forbids it a base type,
    /// a constructor and a destructor (CS0424/CS0669/CS0423). A reconstructed type has lifted bodies instead, so the
    /// interop contract is dropped and the type becomes an ordinary class; the IL2CPP COM base is a runtime-only type
    /// that no reference assembly declares, so it becomes <c>object</c>.
    /// Only the base class is dropped: implemented interfaces stay, since clearing the whole list also removes
    /// interface members other code binds through (a lost <c>Clear()</c> is a compile error, not hygiene).
    /// A <c>: base(...)</c> initializer stranded by the dropped base is removed with it; impure argument
    /// evaluations are hoisted into the body head so their effects survive, with the lost base call marked.
    /// </summary>
    public static void Apply(SyntaxTree tree)
    {
        foreach (var type in AstWalk.Collect<TypeDeclaration>(tree))
        {
            var sections = type.Attributes
                .Where(s => s.Attributes.Any(a => IsNamed(a.Type, "ComImport")))
                .ToList();
            if (sections.Count == 0) continue;
            foreach (var section in sections)
            {
                foreach (var attr in section.Attributes.Where(a => IsNamed(a.Type, "ComImport")).ToList())
                    attr.Remove();
                if (section.Attributes.Count == 0) section.Remove();
            }
            if (DropBaseClass(type))
                DropStrandedBaseInitializers(type);
        }
    }

    /// <summary>
    /// Removes the base-class entry, keeping interfaces. A resolved non-interface entry is the base class;
    /// when nothing resolves, grammar position decides: a base class, if present, is first, and every later
    /// entry is an interface. Returns whether a base class was dropped.
    /// </summary>
    private static bool DropBaseClass(TypeDeclaration type)
    {
        var entries = type.BaseTypes.ToList();
        if (entries.Count == 0) return false;
        var resolvedBase = entries.FirstOrDefault(e =>
            e.Annotation<TypeResolveResult>()?.Type is { Kind: not TypeKind.Interface });
        if (resolvedBase is not null)
        {
            resolvedBase.Remove();
            return true;
        }
        if (entries[0].Annotation<TypeResolveResult>()?.Type is { Kind: TypeKind.Interface })
            return false;
        entries[0].Remove();
        return true;
    }

    private static void DropStrandedBaseInitializers(TypeDeclaration type)
    {
        foreach (var ctor in type.Members.OfType<ConstructorDeclaration>())
        {
            if (ctor.Initializer is not { ConstructorInitializerType: ConstructorInitializerType.Base } init)
                continue;
            var hoisted = init.Arguments
                .Where(a => !ConditionTools.IsPure(a))
                .Select(a => (Statement)new ExpressionStatement(a.Clone()))
                .ToList();
            init.Remove();
            if (hoisted.Count == 0 || ctor.Body is null) continue;
            hoisted[0].AddLeadingTrivia(new Comment(
                " Il2CppStudio: base constructor call not recovered; its argument evaluations are kept.",
                CommentType.SingleLine));
            var first = ctor.Body.Statements.FirstOrDefault();
            foreach (var statement in hoisted)
            {
                if (first is null) ctor.Body.Statements.Add(statement);
                else ctor.Body.Statements.InsertBefore(first, statement);
            }
        }
    }

    private static bool IsNamed(AstType type, string name)
    {
        var s = type.ToString();
        return s == name || s == name + "Attribute"
            || s.EndsWith("." + name, StringComparison.Ordinal) || s.EndsWith("." + name + "Attribute", StringComparison.Ordinal);
    }
}
