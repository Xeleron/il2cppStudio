using System.Collections.Concurrent;
using AsmResolver.DotNet.Signatures;
using Il2CppStudio.Core.Diagnostics;

namespace Il2CppStudio.Core.Lifting;

/// <summary>
/// Implemented-interface lists carried from metadata across stub modules,
/// keyed by definition full name. A struct value whose definition lives in
/// another image reaches the conversion consumer as a bare type reference
/// with no interface list, so exact boxing into an interface it implements
/// used to decline even though the metadata names that interface. The
/// registry is the same declaration the source image's stub module emits
/// on the type definition, transported to the consumer; nothing is
/// inferred from value flow. Templates keep the definition's type
/// parameters as placeholders and are substituted with the source
/// instance's arguments at the consumer, and the closure walk follows
/// interface inheritance the same way. Filled (and reset) by
/// <see cref="StubAssemblyBuilder"/> for each workspace, so a stale entry
/// from another sample never proves a conversion here.
/// </summary>
public static class InterfaceRegistry
{
    private static readonly ConcurrentDictionary<string, TypeSignature[]> Interfaces =
        new(StringComparer.Ordinal);
    private static readonly ConcurrentDictionary<string, byte> Ambiguous =
        new(StringComparer.Ordinal);
    private static readonly Lock Gate = new();

    // Metadata model names join nested types with '+', signature full
    // names with '/'. Registration arrives in model form and lookups
    // in signature form, so both sides normalise to the signature
    // form; without this a nested struct's interface list never
    // matched its own definition at the consumer.
    private static string Normalize(string fullName) => fullName.Replace('+', '/');

    public static void Reset()
    {
        lock (Gate)
        {
            Interfaces.Clear();
            Ambiguous.Clear();
        }
    }

    public static void Register(string definitionFullName, IReadOnlyList<TypeSignature> interfaces)
    {
        if (interfaces.Count == 0) return;
        var key = Normalize(definitionFullName);
        lock (Gate)
        {
            if (Ambiguous.ContainsKey(key)) return;
            if (Interfaces.TryGetValue(key, out var existing)
                && !existing.Select(t => Normalize(t.FullName))
                    .SequenceEqual(interfaces.Select(t => Normalize(t.FullName))))
            {
                // Two distinct definitions normalise to one key with
                // different interface lists: neither may prove a box.
                Interfaces.TryRemove(key, out _);
                Ambiguous[key] = 0;
                return;
            }
            Interfaces[key] = [.. interfaces];
        }
    }

    /// <summary>
    /// True only when the metadata interface closure of <paramref name="src"/>'s
    /// definition contains <paramref name="targetFullName"/> exactly, after
    /// substituting generic arguments at every hop. Unregistered sources,
    /// placeholder templates that cannot substitute, and non-interface
    /// targets (never present in an interface list) all decline.
    /// </summary>
    public static bool Implements(TypeSignature src, string targetFullName)
    {
        targetFullName = Normalize(targetFullName);
        if (ShapeCounters.Enabled)
        {
            var definitionName = Normalize(src is GenericInstanceTypeSignature generic
                ? generic.GenericType.FullName
                : src.FullName);
            ShapeCounters.Hit(
                $"exact-box-registry:registered{(Interfaces.ContainsKey(definitionName) ? "yes" : "no")}"
                + $":templates{(Interfaces.TryGetValue(definitionName, out var t) ? Math.Min(t.Length, 8) : 0)}"
                + $":srcgeneric{(src is GenericInstanceTypeSignature ? "yes" : "no")}"
                + $":targetgeneric{(targetFullName.Contains('<') ? "yes" : "no")}"
                + $":registry{Math.Min(Interfaces.Count / 100, 99)}x100");
            if (!Interfaces.ContainsKey(definitionName))
                ShapeCounters.Hit(
                    $"exact-box-registry-miss:nested{(definitionName.Contains('/') ? "slash" : definitionName.Contains('+') ? "plus" : "no")}"
                    + $":arity{(definitionName.Contains('`') ? "yes" : "no")}"
                    + $":registered-generic{Math.Min(Interfaces.Keys.Count(k => k.Contains('`')) / 100, 99)}x100");
        }
        if (ShapeCounters.Enabled)
        {
            var targetDef = targetFullName.Split('<')[0];
            var defMatch = false;
            var queue0 = new Queue<TypeSignature>();
            EnqueueInterfacesOf(src, queue0);
            var seen0 = new HashSet<string>(StringComparer.Ordinal);
            while (queue0.Count > 0 && !defMatch)
            {
                var iface = queue0.Dequeue();
                if (!seen0.Add(Normalize(iface.FullName))) continue;
                defMatch = Normalize(iface.FullName).Split('<')[0] == targetDef;
                EnqueueInterfacesOf(iface, queue0);
            }
            ShapeCounters.Hit($"exact-box-registry-defmatch:{(defMatch ? "yes" : "no")}");
        }
        var seen = new HashSet<string>(StringComparer.Ordinal);
        var queue = new Queue<TypeSignature>();
        EnqueueInterfacesOf(src, queue);
        while (queue.Count > 0)
        {
            var iface = queue.Dequeue();
            if (!seen.Add(Normalize(iface.FullName))) continue;
            if (Normalize(iface.FullName) == targetFullName) return true;
            EnqueueInterfacesOf(iface, queue);
        }
        return false;
    }

    private static void EnqueueInterfacesOf(TypeSignature type, Queue<TypeSignature> queue)
    {
        var definitionName = Normalize(type is GenericInstanceTypeSignature generic
            ? generic.GenericType.FullName
            : type.FullName);
        if (!Interfaces.TryGetValue(definitionName, out var templates)) return;
        foreach (var template in templates)
            queue.Enqueue(Expr.SubstituteSourceArgs(template, type));
    }
}
