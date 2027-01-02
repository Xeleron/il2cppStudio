using System.Collections.Concurrent;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Il2CppStudio.Core.Diagnostics;

namespace Il2CppStudio.Core.Lifting;

public sealed partial class StubAssemblyBuilder
{
    private readonly ConcurrentDictionary<(int Image, string Owner, string Name), string> _returnOverloads = new();

    internal string? ReturnOverloadOriginal(int image, string owner, string name) =>
        _returnOverloads.GetValueOrDefault((image, owner, name));

    // Run before any MemberRefs are built. The method index and body stay put, and
    // MethodRefFor uses the same name for calls from other types and assemblies.
    internal static void DisambiguateReturnOverloads(TypeDefinition owner, Action<string, string> renamed)
    {
        if (owner.Methods.Count < 2) return;
        HashSet<string>? reserved = null;
        foreach (var group in owner.Methods.Where(m => m.IsStatic && !m.IsVirtual && !m.IsConstructor
                     && !m.IsGetMethod && !m.IsSetMethod && !m.IsAddMethod && !m.IsRemoveMethod)
                 .GroupBy(m => m.Name?.Value, StringComparer.Ordinal))
        {
            if (group.Key is not { } name || group.Count() < 2) continue;
            var seen = new List<MethodSignature>();
            foreach (var method in group)
            {
                if (method.Signature is not { } sig) continue;
                var collision = seen.Any(s => s.GenericParameterCount == sig.GenericParameterCount
                    && s.ParameterTypes.SequenceEqual(sig.ParameterTypes, SignatureComparer.Default)
                    && !SignatureComparer.Default.Equals(s.ReturnType, sig.ReturnType));
                seen.Add(sig);
                if (!collision) continue;

                // Both conversions compile to a call. Even a resolved native
                // call to this exact definition cannot prove which keyword was
                // used. Keep the ECMA names for the decompiler's operator pass.
                var conversion = method.IsPublic && method.IsSpecialName && sig.GenericParameterCount == 0
                    && sig.ParameterTypes is [var arg] && arg is not ByReferenceTypeSignature
                    && sig.ReturnType is not ByReferenceTypeSignature && sig.ReturnType.ElementType != ElementType.Void
                    && IsOwner(arg) != IsOwner(sig.ReturnType);
                if (name is "op_Implicit" or "op_Explicit")
                {
                    ShapeCounters.Hit("stub:return-overload:conversion");
                    continue;
                }
                ShapeCounters.Hit(conversion ? "stub:conversion:declined:unknown-kind" : "stub:conversion:declined:signature");
                reserved ??= owner.Methods.Select(m => m.Name?.Value ?? "")
                    .Concat(owner.Fields.Select(f => f.Name?.Value ?? ""))
                    .Concat(owner.Properties.Select(p => p.Name?.Value ?? ""))
                    .Concat(owner.Events.Select(e => e.Name?.Value ?? ""))
                    .Concat(owner.NestedTypes.Select(t => t.Name?.Value ?? ""))
                    .Append(owner.Name?.Value ?? "").ToHashSet(StringComparer.Ordinal);
                var replacement = $"__il2cpp_return_{owner.Methods.IndexOf(method):X4}";
                while (!reserved.Add(replacement)) replacement += "_";
                method.Name = replacement;
                renamed(replacement, name);
                ShapeCounters.Hit("stub:return-overload:renamed");
            }
        }

        bool IsOwner(TypeSignature type) => type switch
        {
            TypeDefOrRefSignature simple => ReferenceEquals(simple.Type, owner),
            GenericInstanceTypeSignature generic => ReferenceEquals(generic.GenericType, owner),
            _ => false,
        };
    }
}
