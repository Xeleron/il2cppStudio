using AsmResolver.DotNet;
using AsmResolver.PE.DotNet.Cil;
using Il2CppStudio.Core.Accuracy;

namespace Il2CppStudio.Core.Provenance;

/// <summary>Result of <see cref="RebuiltAssemblyCensus.Reconcile"/>: census category × DLL class matrix plus join/intrinsic agreement.</summary>
public sealed record CensusReconciliation(
    IReadOnlyDictionary<string, int> Matrix,
    int CensusOnly,
    int DllOnly,
    int IntrinsicAgree,
    int IntrinsicMismatch,
    int IntrinsicDelta)
{
    public string SummaryText()
    {
        var sb = new System.Text.StringBuilder();
        sb.AppendLine("Census x DLL reconciliation (joined by metadata token):");
        foreach (var (key, count) in Matrix)
            sb.AppendLine($"  {key.Replace('|', ' '),-28} {count:N0}");
        sb.AppendLine($"  census-only {CensusOnly:N0}, dll-only {DllOnly:N0} " +
            "(dll-only includes intrinsic marker definitions, which have no census row)");
        sb.AppendLine($"  intrinsic counts agree {IntrinsicAgree:N0}, mismatch {IntrinsicMismatch:N0} " +
            $"(census minus dll delta {IntrinsicDelta:+0;-0;0})");
        return sb.ToString();
    }
}

/// <summary>
/// Census of rebuilt/stub assemblies (the DLL side of the IL/DLL dual view):
/// how many methods carry a real lifted body, how many are empty, typed gap
/// bodies, throw-only, trivial, or still call native intrinsics. Gap bodies
/// (<c>NativeIntrinsics.Stmt("gap: …"); return default;</c>) are the honest
/// placeholder for a body that was not reconstructed; intrinsic marker
/// definitions are counted separately. Parsing a module proves metadata
/// loadability only — not that the assembly loads with references present.
/// </summary>
public sealed record RebuiltAssemblyCensus(
    int Files,
    int ParseOk,
    int ParseFailed,
    int Types,
    int Methods,
    int WithBody,
    int NoBody,
    int Empty,
    int ThrowOnly,
    int Trivial,
    int Real,
    int IntrinsicCalls,
    int MethodsWithIntrinsics,
    long IlInstructions,
    long IlBytes,
    int GapBodies = 0,
    int MarkerDefinitions = 0)
{
    /// <summary>Throw-only bodies that are not intrinsic marker definitions.</summary>
    public int ThrowOnlyExcludingMarkers => Math.Max(0, ThrowOnly - MarkerDefinitions);

    public string SummaryText() =>
        $"Rebuilt assembly census: {Files} file(s), {ParseOk} parsed, {ParseFailed} failed\n" +
        $"  types {Types:N0}, methods {Methods:N0} (with body {WithBody:N0}, no body {NoBody:N0})\n" +
        $"  empty {Empty:N0}, gap {GapBodies:N0}, throw-only {ThrowOnly:N0} " +
        $"(excluding {MarkerDefinitions:N0} marker definitions: {ThrowOnlyExcludingMarkers:N0}), " +
        $"trivial (<=3 IL) {Trivial:N0}, real (>3 IL) {Real:N0}\n" +
        $"  intrinsic calls {IntrinsicCalls:N0} in {MethodsWithIntrinsics:N0} method(s)\n" +
        $"  IL instructions {IlInstructions:N0}, IL bytes {IlBytes:N0}\n" +
        "  note: metadata parse only; runtime loadability with references present is not proven; " +
        "gap bodies return default and are counted residue, not reconstructed semantics.\n";

    /// <summary>Census one DLL file, or every *.dll under a directory (recursive).</summary>
    public static RebuiltAssemblyCensus Build(string path)
    {
        var files = Directory.Exists(path)
            ? Directory.EnumerateFiles(path, "*.dll", SearchOption.AllDirectories).OrderBy(f => f, StringComparer.Ordinal).ToList()
            : [path];
        var totals = new Totals();
        foreach (var file in files) totals.Add(file);
        return totals.ToCensus(files.Count);
    }

    /// <summary>Census an in-memory module (synthetic fixtures, freshly built stubs).</summary>
    public static RebuiltAssemblyCensus FromModule(ModuleDefinition module)
    {
        var totals = new Totals { ParseOk = 1 };
        totals.Add(module);
        return totals.ToCensus(1);
    }

    /// <summary>One rebuilt method's DLL-side class, joined to the census by metadata token.</summary>
    public sealed record DllMethod(uint Token, string Class, int IntrinsicCalls);

    /// <summary>Per-method DLL classification: no-body, empty, gap, throw-only, trivial, or real.</summary>
    public static IReadOnlyList<DllMethod> ClassifyMethods(ModuleDefinition module)
    {
        var result = new List<DllMethod>();
        foreach (var type in module.GetAllTypes())
        {
            foreach (var method in type.Methods)
            {
                var body = method.CilMethodBody;
                if (body is null)
                {
                    result.Add(new DllMethod(method.MetadataToken.ToUInt32(), "no-body", 0));
                    continue;
                }
                var instructions = body.Instructions;
                var meaningful = instructions.Where(i => i.OpCode.Code != CilCode.Nop).ToList();
                var isThrowOnly = meaningful.Count <= 3
                    && meaningful.Any(i => i.OpCode.Code == CilCode.Throw);
                var cls = CilFeatures.IsGapBody(meaningful) ? "gap"
                    : meaningful.Count == 1 && meaningful[0].OpCode.Code == CilCode.Ret ? "empty"
                    : isThrowOnly ? "throw-only"
                    : meaningful.Count <= 3 ? "trivial"
                    : "real";
                var intrinsics = instructions.Count(i =>
                    i.Operand is IMethodDescriptor descriptor
                    && descriptor.DeclaringType?.FullName == "Il2CppStudio.Native.NativeIntrinsics");
                result.Add(new DllMethod(method.MetadataToken.ToUInt32(), cls, intrinsics));
            }
        }
        return result;
    }

    /// <summary>
    /// Reconciles the census taxonomy against the DLL taxonomy method by method
    /// (joined by metadata token): the category × DLL-class matrix, methods
    /// present on only one side, and per-method intrinsic-count agreement.
    /// The two views must tell the same story; off-diagonal cells and
    /// intrinsic mismatches are reported, never folded away.
    /// </summary>
    public static CensusReconciliation Reconcile(CensusReport census, ModuleDefinition module)
    {
        var dllByToken = new Dictionary<uint, DllMethod>();
        foreach (var m in ClassifyMethods(module)) dllByToken.TryAdd(m.Token, m);
        var matrix = new SortedDictionary<string, int>(StringComparer.Ordinal);
        var censusOnly = 0;
        var intrinsicAgree = 0;
        var intrinsicMismatch = 0;
        var intrinsicDelta = 0;
        var matchedTokens = new HashSet<uint>();
        foreach (var assembly in census.Assemblies)
        {
            foreach (var method in assembly.Methods)
            {
                if (method.Identity.Token is not { } tokenText
                    || !uint.TryParse(tokenText.AsSpan(2), System.Globalization.NumberStyles.HexNumber,
                        System.Globalization.CultureInfo.InvariantCulture, out var token)
                    || !dllByToken.TryGetValue(token, out var dll))
                {
                    censusOnly++;
                    continue;
                }
                matchedTokens.Add(token);
                var key = $"{CensusReport.CategoryName(method.Category)}|{dll.Class}";
                matrix[key] = matrix.GetValueOrDefault(key) + 1;
                if (method.IntrinsicTotal == dll.IntrinsicCalls) intrinsicAgree++;
                else
                {
                    intrinsicMismatch++;
                    intrinsicDelta += method.IntrinsicTotal - dll.IntrinsicCalls;
                }
            }
        }
        return new CensusReconciliation(matrix, censusOnly,
            dllByToken.Count - matchedTokens.Count, intrinsicAgree, intrinsicMismatch, intrinsicDelta);
    }

    private sealed class Totals
    {
        public int ParseOk, ParseFailed, Types, Methods, WithBody, NoBody, Empty, ThrowOnly, Trivial, Real, GapBodies, MarkerDefinitions;
        public int IntrinsicCalls, MethodsWithIntrinsics;
        public long IlInstructions, IlBytes;

        public void Add(string file)
        {
            ModuleDefinition module;
            try
            {
                module = ModuleDefinition.FromFile(file);
            }
            catch (Exception)
            {
                ParseFailed++;
                return;
            }
            ParseOk++;
            Add(module);
        }

        public void Add(ModuleDefinition module)
        {
            foreach (var type in module.GetAllTypes())
            {
                Types++;
                foreach (var method in type.Methods)
                {
                    Methods++;
                    var body = method.CilMethodBody;
                    if (body is null)
                    {
                        NoBody++;
                        continue;
                    }
                    WithBody++;
                    var instructions = body.Instructions;
                    IlInstructions += instructions.Count;
                    foreach (var ins in instructions) IlBytes += ins.Size;
                    var meaningful = instructions.Where(i => i.OpCode.Code != CilCode.Nop).ToList();
                    var isMarkerDefinition = type.FullName == CilFeatures.IntrinsicTypeFullName;
                    var isThrowOnly = meaningful.Count <= 3
                        && meaningful.Any(i => i.OpCode.Code == CilCode.Throw);
                    if (isMarkerDefinition && isThrowOnly) MarkerDefinitions++;
                    if (CilFeatures.IsGapBody(meaningful)) GapBodies++;
                    else if (meaningful.Count == 1 && meaningful[0].OpCode.Code == CilCode.Ret) Empty++;
                    else if (isThrowOnly) ThrowOnly++;
                    else if (meaningful.Count <= 3) Trivial++;
                    else Real++;
                    var intrinsics = instructions.Count(i =>
                        i.Operand is IMethodDescriptor descriptor
                        && descriptor.DeclaringType?.FullName == "Il2CppStudio.Native.NativeIntrinsics");
                    if (intrinsics > 0)
                    {
                        IntrinsicCalls += intrinsics;
                        MethodsWithIntrinsics++;
                    }
                }
            }
        }

        public RebuiltAssemblyCensus ToCensus(int files) => new(
            files, ParseOk, ParseFailed, Types, Methods, WithBody, NoBody,
            Empty, ThrowOnly, Trivial, Real, IntrinsicCalls, MethodsWithIntrinsics,
            IlInstructions, IlBytes, GapBodies, MarkerDefinitions);
    }
}
