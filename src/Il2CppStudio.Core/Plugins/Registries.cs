namespace Il2CppStudio.Core.Plugins;

/// <summary>One output format the tool can emit. <see cref="Id"/> is the stable CLI/MCP name.</summary>
public sealed record OutputFormat(string Id, string Description, string Extension);

/// <summary>One named pipeline processor/stage. Processors are built-in and ordered;
/// the registry is the seam a future plugin loader registers into — no dynamic loading
/// happens today, and the list says so honestly rather than implying an ecosystem.</summary>
public sealed record Processor(string Id, string Stage, string Description);

/// <summary>
/// Registry of output formats. Built-ins are registered at startup; duplicate ids are
/// refused (a plugin may not silently shadow a built-in format). Listing is ordinal-sorted
/// so CLI/MCP output is deterministic.
/// </summary>
public sealed class OutputFormatRegistry
{
    private readonly Dictionary<string, OutputFormat> _formats = new(StringComparer.Ordinal);

    public void Register(OutputFormat format)
    {
        ArgumentNullException.ThrowIfNull(format);
        if (string.IsNullOrWhiteSpace(format.Id))
            throw new ArgumentException("Output format id must not be empty.", nameof(format));
        if (!_formats.TryAdd(format.Id, format))
            throw new InvalidOperationException($"Output format '{format.Id}' is already registered.");
    }

    public OutputFormat? Find(string id) => _formats.GetValueOrDefault(id);

    public IReadOnlyList<OutputFormat> List() =>
        _formats.Values.OrderBy(f => f.Id, StringComparer.Ordinal).ToList();

    public static OutputFormatRegistry BuiltIns()
    {
        var registry = new OutputFormatRegistry();
        foreach (var format in new[]
                 {
                     new OutputFormat("csharp", "Reconstructed C# per top-level type (export default).", ".cs"),
                     new OutputFormat("il", "Per-type IL listings of the lifted stub bodies.", ".il"),
                     new OutputFormat("cpp-header", "Per-assembly C++ header with field offsets and prototypes.", ".h"),
                     new OutputFormat("stub-dll", "Lifted stub assembly (loadable metadata + reconstructed IL).", ".dll"),
                     new OutputFormat("decls", "Fast declaration-only dump: signatures, offsets, RVAs; no bodies.", ".cs"),
                     new OutputFormat("diff", "Diff-friendly per-type C# split (token/RVA comments stripped, LF).", ".cs"),
                     new OutputFormat("script-json", "Machine-readable type/field/method inventory with RVAs and offsets.", ".json"),
                     new OutputFormat("static-fields", "Static fields with native offsets, per type.", ".json"),
                     new OutputFormat("name-map", "Original to sanitized identifier map for hostile metadata names.", ".json"),
                     new OutputFormat("census", "Provenance census bundle: categories, reasons, ledger.", ".json"),
                     new OutputFormat("evidence-cards", "Bounded per-method residue evidence cards.", ".json"),
                     new OutputFormat("ida-script", "IDA Pro annotation script (ida_il2cpp.py).", ".py"),
                     new OutputFormat("ghidra-script", "Ghidra annotation script (ghidra_il2cpp.py).", ".py"),
                 })
            registry.Register(format);
        return registry;
    }
}

/// <summary>Registry of named pipeline processors, same duplicate-refusal and
/// deterministic-listing rules as <see cref="OutputFormatRegistry"/>.</summary>
public sealed class ProcessorRegistry
{
    private readonly Dictionary<string, Processor> _processors = new(StringComparer.Ordinal);

    public void Register(Processor processor)
    {
        ArgumentNullException.ThrowIfNull(processor);
        if (string.IsNullOrWhiteSpace(processor.Id))
            throw new ArgumentException("Processor id must not be empty.", nameof(processor));
        if (!_processors.TryAdd(processor.Id, processor))
            throw new InvalidOperationException($"Processor '{processor.Id}' is already registered.");
    }

    public Processor? Find(string id) => _processors.GetValueOrDefault(id);

    public IReadOnlyList<Processor> List() =>
        _processors.Values
            .OrderBy(p => p.Stage, StringComparer.Ordinal)
            .ThenBy(p => p.Id, StringComparer.Ordinal)
            .ToList();

    public static ProcessorRegistry BuiltIns()
    {
        var registry = new ProcessorRegistry();
        foreach (var processor in new[]
                 {
                     new Processor("helper-discovery", "1-analyze",
                         "Scored runtime-helper role discovery with ambiguity decline."),
                     new Processor("lift", "2-lift",
                         "Native to CIL lifting with per-instruction provenance ledger."),
                     new Processor("decompile", "3-decompile",
                         "CIL to C# reconstruction (ILSpy) plus proof-checked transforms."),
                     new Processor("sanitize-names", "4-output",
                         "Deterministic identifier sanitisation with a recorded name map."),
                     new Processor("diff-normalize", "4-output",
                         "Strip address-bearing comments and normalize line endings for diffs."),
                     new Processor("census", "5-verify",
                         "Residue census: category, reason codes and ledger per method."),
                     new Processor("validate", "5-verify",
                         "Compile gate with syntax and binding errors counted separately."),
                 })
            registry.Register(processor);
        return registry;
    }
}
