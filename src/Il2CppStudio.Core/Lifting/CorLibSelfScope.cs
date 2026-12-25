using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;

namespace Il2CppStudio.Core.Lifting;

/// <summary>
/// Makes a stub core-library module (mscorlib / System.Private.CoreLib) its own
/// corlib scope. AsmResolver's <see cref="ModuleDefinition"/> constructors always
/// scope the corlib type factory to an <see cref="AssemblyReference"/>, so a stub
/// mscorlib built naively references itself: its predefined types' base types are
/// scoped to that self-reference, and csc then refuses the assembly as a corlib
/// (CS0518 predefined type not defined) while the same types duplicate the SDK
/// targeting pack when both are referenced (CS0433). A real corlib scopes its
/// factory to the module itself and carries no self-reference; this restores
/// that shape so an exported reference set binds with exactly one corlib
/// identity — the exported one — matching the generated project's NoStdLib set.
/// </summary>
internal static class CorLibSelfScope
{
    // AsmResolver exposes no public way to scope a module's corlib factory to
    // itself (the CorLibTypeFactory setter is internal); reflection over the
    // pinned dependency is the contained workaround, verified by synthetic
    // tests that compile against the resulting stub corlib.
    private static readonly PropertyInfo? FactoryProperty =
        typeof(ModuleDefinition).GetProperty(nameof(ModuleDefinition.CorLibTypeFactory));

    public static bool IsCorLibName(string? name) =>
        name is not null
        && (name.Equals("mscorlib", StringComparison.OrdinalIgnoreCase)
            || name.Equals("System.Private.CoreLib", StringComparison.OrdinalIgnoreCase));

    /// <summary>
    /// If <paramref name="module"/> is a core library whose corlib factory is
    /// scoped to a self assembly reference, rescope it to the module, rescope
    /// imported type references that pointed at the self-reference, and drop
    /// the self-reference. Returns true when the module was changed (or was
    /// already self-scoped).
    /// </summary>
    public static bool Apply(ModuleDefinition module)
    {
        var assemblyName = module.Assembly?.Name?.Value;
        if (!IsCorLibName(assemblyName)) return false;
        if (module.CorLibTypeFactory.CorLibScope is ModuleDefinition) return true;
        if (FactoryProperty?.SetMethod is null) return false;
        var selfScoped = new CorLibTypeFactory(module);
        try
        {
            // A self-scoped factory resolves predefined types from the module
            // itself; an incomplete corlib (missing System.Void & friends) is
            // not a usable corlib and must be left exactly as it was.
            _ = selfScoped.Object;
            _ = selfScoped.Void;
            _ = selfScoped.String;
            _ = selfScoped.Int32;
        }
        catch (InvalidOperationException)
        {
            return false;
        }
        FactoryProperty.SetValue(module, selfScoped);
        foreach (var typeRef in module.GetImportedTypeReferences()
                     .Where(t => t.Scope is AssemblyReference scope
                         && scope.Name?.Value is { } scopeName
                         && scopeName.Equals(assemblyName, StringComparison.OrdinalIgnoreCase))
                     .ToList())
            typeRef.Scope = module;
        foreach (var selfRef in module.AssemblyReferences
                     .Where(a => a.Name?.Value is { } refName
                         && refName.Equals(assemblyName, StringComparison.OrdinalIgnoreCase))
                     .ToList())
            module.AssemblyReferences.Remove(selfRef);
        return true;
    }
}
