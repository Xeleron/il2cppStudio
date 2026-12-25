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
    private Dictionary<(string Module, string EntryPoint), List<int>>? _candidates;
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
    /// Generic shape of an ambiguous pair, for sizing attribution evidence:
    /// candidate count, whether every candidate carries the identical
    /// signature (return and parameter type indices and the static flag),
    /// whether they share one declaring type, and whether the caller is a
    /// candidate or shares a declaring type with exactly one candidate.
    /// Identical signatures still do not identify a declaration; this only
    /// measures what registration evidence would have to separate.
    /// </summary>
    public string AmbiguityShape(string module, string entryPoint, int callerMethod)
    {
        Table();
        if (_candidates is null || !_candidates.TryGetValue((module, entryPoint), out var candidates)
            || candidates.Count < 2)
            return "candidates<2";
        var md = sym.Metadata;
        bool SameSignature(int a, int b)
        {
            var ma = md.Methods[a];
            var mb = md.Methods[b];
            if (ma.ReturnType != mb.ReturnType || ma.ParameterCount != mb.ParameterCount
                || (ma.Flags & 0x10) != (mb.Flags & 0x10))
                return false;
            for (var i = 0; i < ma.ParameterCount; i++)
                if (md.Parameters[ma.ParameterStart + i].TypeIndex
                    != md.Parameters[mb.ParameterStart + i].TypeIndex)
                    return false;
            return true;
        }
        var sameSignature = candidates.All(c => SameSignature(candidates[0], c));
        var declaringTypes = candidates.Select(c => md.Methods[c].DeclaringType).Distinct().Count();
        var callerType = (uint)callerMethod < (uint)md.Methods.Length
            ? md.Methods[callerMethod].DeclaringType : -1;
        var callerMatches = candidates.Count(c => md.Methods[c].DeclaringType == callerType);
        // Signature-shape matching evidence: each candidate's parameter and
        // return kinds, and how many candidates match the caller's own
        // shape exactly (a forwarding wrapper carries the declaration's
        // shape). Kinds only; identity is still never guessed from shape
        // alone, this sizes whether shape could separate the candidates.
        string KindOf(int typeIndex)
        {
            if (!sym.Registration.TryGetType(typeIndex, out var type)) return "?";
            if (type.ByRef) return "byref";
            return type.Type switch
            {
                Registration.Il2CppTypeEnum.Void => "void",
                Registration.Il2CppTypeEnum.Boolean or Registration.Il2CppTypeEnum.Char
                    or Registration.Il2CppTypeEnum.I1 or Registration.Il2CppTypeEnum.U1
                    or Registration.Il2CppTypeEnum.I2 or Registration.Il2CppTypeEnum.U2
                    or Registration.Il2CppTypeEnum.I4 or Registration.Il2CppTypeEnum.U4 => "i4",
                Registration.Il2CppTypeEnum.I8 or Registration.Il2CppTypeEnum.U8
                    or Registration.Il2CppTypeEnum.I or Registration.Il2CppTypeEnum.U => "i8",
                Registration.Il2CppTypeEnum.R4 => "r4",
                Registration.Il2CppTypeEnum.R8 => "r8",
                Registration.Il2CppTypeEnum.Ptr or Registration.Il2CppTypeEnum.FnPtr => "ptr",
                Registration.Il2CppTypeEnum.ValueType => "struct",
                Registration.Il2CppTypeEnum.Var or Registration.Il2CppTypeEnum.MVar => "typeparam",
                _ => "ref",
            };
        }
        string ShapeOf(int method)
        {
            var m = md.Methods[method];
            var kinds = string.Join(",", Enumerable.Range(0, m.ParameterCount)
                .Select(i => KindOf(md.Parameters[m.ParameterStart + i].TypeIndex)));
            return $"{KindOf(m.ReturnType)}({kinds})";
        }
        var candidateShapes = candidates.Select(ShapeOf).Distinct().Order().ToList();
        var callerShape = (uint)callerMethod < (uint)md.Methods.Length ? ShapeOf(callerMethod) : "none";
        var callerShapeMatches = candidates.Count(c => ShapeOf(c) == callerShape);
        var callerReturnMatches = (uint)callerMethod < (uint)md.Methods.Length
            ? candidates.Count(c => KindOf(md.Methods[c].ReturnType) == KindOf(md.Methods[callerMethod].ReturnType)) : 0;
        var callerArityMatches = (uint)callerMethod < (uint)md.Methods.Length
            ? candidates.Count(c => md.Methods[c].ParameterCount == md.Methods[callerMethod].ParameterCount) : 0;
        return $"candidates{Math.Min(candidates.Count, 8)}"
            + $":samesig{(sameSignature ? "yes" : "no")}"
            + $":declaringtypes{Math.Min(declaringTypes, 8)}"
            + $":calleriscandidate{(candidates.Contains(callerMethod) ? "yes" : "no")}"
            + $":callertypematches{Math.Min(callerMatches, 8)}"
            + $":shapes{string.Join("|", candidateShapes)}"
            + $":callershape{callerShape}"
            + $":callershapematches{callerShapeMatches}"
            + $":callerreturnmatches{callerReturnMatches}"
            + $":calleraritymatches{callerArityMatches}";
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
            var candidates = new Dictionary<(string, string), List<int>>();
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
                if (!candidates.TryGetValue((import.Module, import.EntryPoint), out var list))
                    candidates[(import.Module, import.EntryPoint)] = list = [];
                if (!list.Contains(i)) list.Add(i);
                if (!table.TryAdd((import.Module, import.EntryPoint), i)
                    && table[(import.Module, import.EntryPoint)] != i)
                    ambiguous.Add((import.Module, import.EntryPoint));
            }
            _ambiguous = ambiguous;
            _candidates = candidates;
            return _byKey = table;
        }
    }
}
