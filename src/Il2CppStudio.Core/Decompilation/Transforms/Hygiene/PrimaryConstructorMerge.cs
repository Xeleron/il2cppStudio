using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Resolver;
using ICSharpCode.Decompiler.IL;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Config;
using Il2CppStudio.Core.Decompilation.Transforms;
using Il2CppStudio.Core.Diagnostics;

namespace Il2CppStudio.Core.Decompilation.Transforms.Hygiene;

/// <summary>Restores a constructor that ILSpy split into a primary constructor plus an explicit one.</summary>
internal static class PrimaryConstructorMerge
{
    /// <summary>
    /// ILSpy may express a constructor as a primary constructor on the type header, splitting its field assignments
    /// into initializers while an explicit constructor with the same parameters survives in the body (CS0111, and the
    /// assignments would then also run for every instance). When no other member captures the header parameters, the
    /// split assignments are moved back into that constructor and the header form is dropped, restoring one constructor.
    /// </summary>
    public static void Apply(SyntaxTree tree, LanguageVersion languageVersion = LanguageVersion.Latest)
    {
        var below12 = CSharpLanguageVersions.Normalize(languageVersion) < LanguageVersion.CSharp12_0;
        foreach (var type in AstWalk.Collect<TypeDeclaration>(tree))
        {
            if (type.PrimaryConstructorParameters.Count == 0)
            {
                RestoreParameterInitializers(type);
                continue;
            }
            if (EnvSwitches.IsOn(EnvSwitches.NoPrimaryCtorMerge)) continue;
            var signature = HygieneNodes.JoinTypes(type.PrimaryConstructorParameters);
            var matches = type.Members.OfType<ConstructorDeclaration>()
                .Where(c => !c.Modifiers.HasFlag(Modifiers.Static) && HygieneNodes.JoinTypes(c.Parameters) == signature)
                .ToList();
            if (matches.Count == 0)
            {
                // At C# 12+ a header with no duplicate is legal output;
                // below that it stays visible as counted residue.
                ShapeCounters.Hit(below12 ? "primary-ctor:decline=no-ctor" : "primary-ctor:latest-kept");
                continue;
            }
            if (matches.Count != 1 || matches[0].Body is not BlockStatement body)
            {
                ShapeCounters.Hit("primary-ctor:decline=signature");
                continue;
            }
            var ctor = matches[0];
            var headerParams = type.PrimaryConstructorParameters.ToList();
            var ctorParams = ctor.Parameters.ToList();
            if (headerParams.Count != ctorParams.Count
                || headerParams.Zip(ctorParams).Any(pair => pair.First.Name != pair.Second.Name
                    || pair.First.ParameterModifier != pair.Second.ParameterModifier))
            {
                ShapeCounters.Hit("primary-ctor:decline=signature");
                continue;
            }
            var paramNames = headerParams.Select(p => p.Name)
                .Where(n => !string.IsNullOrEmpty(n)).ToHashSet(StringComparer.Ordinal);
            if (paramNames.Count == 0)
            {
                ShapeCounters.Hit("primary-ctor:decline=signature");
                continue;
            }
            // Base-call arguments on the header would be lost by clearing it.
            if (type.BaseTypes.Any(bt => AstWalk.Collect<IdentifierExpression>(bt)
                    .Any(id => paramNames.Contains(id.Identifier))))
            {
                ShapeCounters.Hit("primary-ctor:decline=base-call");
                continue;
            }
            // Another ctor without a this(...) initializer would implicitly
            // call a parameterless ctor the merge removes.
            var required = ctorParams.Count > 0;
            if (required && type.Members.OfType<ConstructorDeclaration>()
                    .Any(c => c != ctor && !c.Modifiers.HasFlag(Modifiers.Static)
                        && c.Initializer is null))
            {
                ShapeCounters.Hit("primary-ctor:decline=ctor-chain");
                continue;
            }

            var splits = new List<(FieldDeclaration Field, VariableInitializer Variable)>();
            var initializerDecline = false;
            foreach (var field in type.Members.OfType<FieldDeclaration>())
            {
                foreach (var v in field.Variables)
                {
                    if (v.Initializer is null) continue;
                    var usesParam = AstWalk.Collect<IdentifierExpression>(v)
                        .Any(id => paramNames.Contains(id.Identifier));
                    if (!usesParam) continue;
                    if (field.Modifiers.HasFlag(Modifiers.Static) || field.Modifiers.HasFlag(Modifiers.Const))
                        initializerDecline = true;
                    else splits.Add((field, v));
                }
            }
            if (initializerDecline)
            {
                ShapeCounters.Hit("primary-ctor:decline=initializer-this");
                continue;
            }
            // A readonly split field already assigned in the ctor body
            // would be assigned twice.
            if (splits.Any(s => s.Field.Modifiers.HasFlag(Modifiers.Readonly)
                    && AstWalk.Collect<AssignmentExpression>(body).Any(a =>
                        a.Left is MemberReferenceExpression { Target: ThisReferenceExpression } mr
                        && mr.MemberName == s.Variable.Name)))
            {
                ShapeCounters.Hit("primary-ctor:decline=readonly-duplicate");
                continue;
            }

            // Captured uses rebind only from instance member bodies; a use
            // in a static member, initializer or nested type declines the
            // whole type before any mutation.
            var capturedUses = new List<IdentifierExpression>();
            var captureDecline = false;
            foreach (var member in type.Members)
            {
                if (member is FieldDeclaration field && splits.Any(s => s.Field == field)) continue;
                var shadowed = new HashSet<string>(member switch
                {
                    MethodDeclaration m => m.Parameters.Select(p => p.Name).OfType<string>(),
                    ConstructorDeclaration c => c.Parameters.Select(p => p.Name).OfType<string>(),
                    OperatorDeclaration o => o.Parameters.Select(p => p.Name).OfType<string>(),
                    IndexerDeclaration i => i.Parameters.Select(p => p.Name).OfType<string>(),
                    _ => Enumerable.Empty<string>(),
                }, StringComparer.Ordinal);
                foreach (var v in AstWalk.Collect<VariableInitializer>(member)) shadowed.Add(v.Name);
                var uses = AstWalk.Collect<IdentifierExpression>(member)
                    .Where(id => paramNames.Contains(id.Identifier) && !shadowed.Contains(id.Identifier))
                    .ToList();
                if (uses.Count == 0) continue;
                var instanceBody = member switch
                {
                    MethodDeclaration m => !m.Modifiers.HasFlag(Modifiers.Static) && m.Body is not null,
                    ConstructorDeclaration c => c != ctor && !c.Modifiers.HasFlag(Modifiers.Static),
                    OperatorDeclaration o => o.Body is not null,
                    IndexerDeclaration => true,
                    PropertyDeclaration => true,
                    EventDeclaration => true,
                    _ => false,
                };
                // The duplicate ctor itself reads its own parameters.
                if (member == ctor) continue;
                if (!instanceBody) { captureDecline = true; break; }
                capturedUses.AddRange(uses);
            }
            if (captureDecline)
            {
                ShapeCounters.Hit("primary-ctor:decline=capture-context");
                continue;
            }
            if (capturedUses.Count > 0 && !RebindCapturedParameters(type, capturedUses))
            {
                ShapeCounters.Hit("primary-ctor:decline=capture-ambiguous");
                continue;
            }

            var hoisted = new List<Statement>(splits.Count);
            foreach (var (_, v) in splits)
            {
                if (v.Initializer is not { } splitInit) continue;
                hoisted.Add(new ExpressionStatement(new AssignmentExpression(
                    new MemberReferenceExpression(new ThisReferenceExpression(), v.Name),
                    splitInit.Detach())));
                v.Initializer = null;
            }
            var original = body.Statements.ToList();
            body.Statements.Clear();
            foreach (var statement in hoisted.Concat(original)) body.Statements.Add(statement);
            type.PrimaryConstructorParameters.Clear();
            ShapeCounters.Hit("primary-ctor:merged");
        }
    }

    // A field initializer cannot refer to an ordinary constructor parameter.
    // ILSpy may have lifted the assignment out of the sole instance constructor.
    // Move the initializer and its successors together to preserve evaluation order.
    private static void RestoreParameterInitializers(TypeDeclaration type)
    {
        var constructors = type.Members.OfType<ConstructorDeclaration>().Where(c => !c.Modifiers.HasFlag(Modifiers.Static)).ToArray();
        if (constructors is not [var ctor] || ctor.Body is null || ctor.Parameters.Count == 0) return;
        var variables = type.Members.OfType<FieldDeclaration>()
            .Where(f => !f.Modifiers.HasFlag(Modifiers.Static) && !f.Modifiers.HasFlag(Modifiers.Const))
            .SelectMany(f => f.Variables).Where(v => v.Initializer is not null).ToArray();
        var first = Array.FindIndex(variables, v => AstWalk.Collect<IdentifierExpression>(v).Any(id =>
            id.Annotation<ILVariableResolveResult>()?.Variable is { Kind: VariableKind.Parameter }
            && ctor.Parameters.Any(p => p.Name == id.Identifier)));
        if (first < 0) return;
        for (var i = variables.Length - 1; i >= first; i--)
        {
            var v = variables[i];
            if (v.Initializer is not { } paramInit) continue;
            var store = new AssignmentExpression(new MemberReferenceExpression(new ThisReferenceExpression(), v.Name), paramInit.Detach());
            ctor.Body.Statements.InsertAfter(null, new ExpressionStatement(store));
        }
    }

    /// <summary>
    /// Replaces header-parameter uses in member bodies with the field they name (<c>itemDefaultSize</c> for a
    /// <c>mItemDefaultSize</c> field). Returns false when any use has no single matching field, so the caller leaves the
    /// type in its original shape rather than guessing.
    /// </summary>
    private static bool RebindCapturedParameters(TypeDeclaration type, List<IdentifierExpression> uses)
    {
        var fields = type.Members.OfType<FieldDeclaration>()
            .SelectMany(f => f.Variables.Select(v => (Name: v.Name, Static: f.Modifiers.HasFlag(Modifiers.Static))))
            .ToList();

        string? FieldFor(string parameter)
        {
            string? match = null;
            foreach (var (name, isStatic) in fields)
            {
                if (isStatic) continue;
                var trimmed = name.StartsWith('m') && name.Length > 1 && char.IsUpper(name[1]) ? name[1..]
                    : name.TrimStart('_');
                if (!string.Equals(trimmed, parameter, StringComparison.OrdinalIgnoreCase)) continue;
                if (match is not null) return null;   // ambiguous: two fields answer to the same name
                match = name;
            }
            return match;
        }

        var replacement = new Dictionary<IdentifierExpression, string>();
        foreach (var use in uses)
        {
            if (FieldFor(use.Identifier) is not { } field) return false;
            replacement[use] = field;
        }
        foreach (var (use, field) in replacement)
            use.ReplaceWith(new MemberReferenceExpression(new ThisReferenceExpression(), field));
        return true;
    }
}
