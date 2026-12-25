using Il2CppStudio.Core.Analysis;

namespace Il2CppStudio.Core.Lifting.Runtime;

/// <summary>
/// Every P/Invoke declaration the image contains, keyed by the <c>(module, entry point)</c> pair its marshalling stub
/// hands to the resolver.
///
/// This is what lets a caller that had a stub inlined into it call the recovered declaration: the inlined copy carries
/// no metadata link to the stub method, only the pair it passes to the resolver, and the pair is also what the stub
/// method's own <c>[DllImport]</c> was recovered from. The census is built once, before the first answer, so the
/// result does not depend on which body happens to be lifted first.
///
/// A method qualifies only through <see cref="PInvokeStubReader.TryRead"/>, i.e. as a complete stub body whose only
/// work after the native call is marshalling the result and the epilogue — a wrapper that also writes a field or calls
/// into the managed world is not a declaration and never enters the table.
/// </summary>
internal sealed class PInvokeStubIndex(NativeSymbolizer sym)
{
    private readonly object _gate = new();
    private Dictionary<(string Module, string EntryPoint), int>? _byKey;
    private HashSet<(string Module, string EntryPoint)>? _ambiguous;
    private ulong _resolverVa;

    /// <summary>The method carrying the declaration for <paramref name="module"/>+<paramref name="entryPoint"/>, or -1.</summary>
    public int Find(string module, string entryPoint) =>
        Table().GetValueOrDefault((module, entryPoint), -1);

    /// <summary>As <see cref="Find"/>, but -2 when two different methods carry a declaration for the same pair:
    /// the pair then does not identify one declaration, and a proof that needs identity must decline.</summary>
    public int FindUnique(string module, string entryPoint)
    {
        var method = Find(module, entryPoint);
        return method >= 0 && _ambiguous!.Contains((module, entryPoint)) ? -2 : method;
    }

    /// <summary>
    /// The address of the marshalling resolver every stub calls. A body that calls it has a marshalling stub either
    /// inlined into it or is one itself, which is what makes it worth reading for inlined imports.
    /// </summary>
    public ulong ResolverVa()
    {
        Table();
        return _resolverVa;
    }

    private Dictionary<(string Module, string EntryPoint), int> Table()
    {
        if (_byKey is { } built) return built;
        lock (_gate)
        {
            if (_byKey is { } raced) return raced;
            var table = new Dictionary<(string, string), int>();
            var ambiguous = new HashSet<(string, string)>();
            var md = sym.Metadata;
            var reader = sym.Registration.Reader;
            for (var i = 0; i < md.Methods.Length; i++)
            {
                if (md.Methods[i].GenericContainerIndex >= 0) continue;   // generic methods have no single body to read
                var va = sym.Map.GetMethodVa(i);
                if (va == 0) continue;
                if (PInvokeStubReader.TryRead(reader, va, sym.Describe, out var resolverAddress,
                        PInvokeStubReader.TailArgumentMask(md, sym.Registration, i, ArgumentLocations.Abi, out var stackArrays),
                        stackArrays) is not { } import) continue;
                if (_resolverVa == 0) _resolverVa = resolverAddress;
                if (!table.TryAdd((import.Module, import.EntryPoint), i)
                    && table[(import.Module, import.EntryPoint)] != i)
                    ambiguous.Add((import.Module, import.EntryPoint));
            }
            _ambiguous = ambiguous;
            return _byKey = table;
        }
    }
}
