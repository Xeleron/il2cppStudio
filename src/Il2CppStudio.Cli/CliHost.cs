using System.CommandLine;
using System.Text.Json;
using System.Text.Json.Serialization.Metadata;
using Il2CppStudio.Core;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Workspace;
using Serilog.Events;

namespace Il2CppStudio.Cli;

internal sealed record BinaryOverrideOptions(
    Option<bool> MemoryDump,
    Option<string?> ImageBase,
    Option<string?> Arch,
    Option<string?> CodeRegistration,
    Option<string?> MetadataRegistration)
{
    public static BinaryOverrideOptions Create() => new(
        new Option<bool>("--memory-dump") { Description = "Treat binary as a RAM/memory-mapped dump (or raw flat dump with --image-base and --arch)." },
        new Option<string?>("--image-base") { Description = "Override image base virtual address in hex (e.g. 0x180000000)." },
        new Option<string?>("--arch") { Description = "Architecture for headerless raw dumps: x64 | x86 | arm64 | arm." },
        new Option<string?>("--code-registration") { Description = "Manual Il2CppCodeRegistration VA override in hex." },
        new Option<string?>("--metadata-registration") { Description = "Manual Il2CppMetadataRegistration VA override in hex." });

    public void AddTo(Command cmd)
    {
        cmd.Options.Add(MemoryDump);
        cmd.Options.Add(ImageBase);
        cmd.Options.Add(Arch);
        cmd.Options.Add(CodeRegistration);
        cmd.Options.Add(MetadataRegistration);
    }

    public bool TryParse(ParseResult pr, out bool isMemoryDump, out ulong? imageBase, out CpuArchitecture arch,
        out ulong? codeRegVa, out ulong? metaRegVa, out string? error)
    {
        isMemoryDump = pr.GetValue(MemoryDump);
        imageBase = null;
        arch = CpuArchitecture.Unknown;
        codeRegVa = null;
        metaRegVa = null;
        error = null;

        if (pr.GetValue(ImageBase) is { Length: > 0 } ibRaw)
        {
            if (!Il2CppWorkspace.TryParseHexAddress(ibRaw, out var v)) { error = $"Invalid hex --image-base '{ibRaw}'."; return false; }
            imageBase = v;
        }
        if (pr.GetValue(Arch) is { Length: > 0 } archRaw)
        {
            if (!Il2CppWorkspace.TryParseArchitecture(archRaw, out arch)) { error = $"Invalid --arch '{archRaw}'. Expected x64, x86, arm64, or arm."; return false; }
        }
        if (pr.GetValue(CodeRegistration) is { Length: > 0 } crRaw)
        {
            if (!Il2CppWorkspace.TryParseHexAddress(crRaw, out var v)) { error = $"Invalid hex --code-registration '{crRaw}'."; return false; }
            codeRegVa = v;
        }
        if (pr.GetValue(MetadataRegistration) is { Length: > 0 } mrRaw)
        {
            if (!Il2CppWorkspace.TryParseHexAddress(mrRaw, out var v)) { error = $"Invalid hex --metadata-registration '{mrRaw}'."; return false; }
            metaRegVa = v;
        }
        return true;
    }
}

/// <summary>Shared plumbing for CLI verbs: logging, workspace loading, member lookup, output.</summary>
internal static class CliHost
{
    public static int Run(bool verbose, Func<DiagnosticCollector, int> body)
    {
        var logDir = EnvSwitches.GetValue(EnvSwitches.LogDir) ?? LoggingOptions.DefaultLogDirectory;
        using var logger = LoggingSetup.CreateLogger(new LoggingOptions
        {
            ConsoleLevel = verbose ? LogEventLevel.Verbose : LogEventLevel.Information,
            LogDirectory = logDir,
        });
        var sink = new DiagnosticCollector(logger);
        try
        {
            var code = body(sink);
            Console.Error.WriteLine($"Diagnostics: {sink.CountOf(DiagnosticSeverity.Warning)} warning(s), " +
                $"{sink.CountOf(DiagnosticSeverity.Error) + sink.CountOf(DiagnosticSeverity.Fatal)} error(s). Log: {logDir}");
            return code;
        }
        catch (Exception ex)
        {
            sink.Fatal(DiagnosticCategory.Workspace, DiagnosticCodes.StageFailed, ex.Message, null, ex);
            return 1;
        }
    }

    [ThreadStatic] private static Func<string, WorkspaceOptions, IDiagnosticSink, Il2CppWorkspace>? t_warmWorkspaceProvider;

    internal static IDisposable EnterWarmWorkspaceProvider(
        Func<string, WorkspaceOptions, IDiagnosticSink, Il2CppWorkspace> provider)
    {
        var previous = t_warmWorkspaceProvider;
        t_warmWorkspaceProvider = provider;
        return new WarmScope(previous);
    }

    private sealed class WarmScope(Func<string, WorkspaceOptions, IDiagnosticSink, Il2CppWorkspace>? previous) : IDisposable
    {
        public void Dispose() => t_warmWorkspaceProvider = previous;
    }

    public static Il2CppWorkspace Load(string path, DiagnosticCollector sink, bool substituteBcl, string? bclDir = null, string? switchKeysetPath = null, string? ps4Passcode = null, bool useBuildBackup = true, string? metadataXorKey = null, bool relaxInlinedAccess = false,
        bool isMemoryDump = false, ulong? imageBaseOverride = null, CpuArchitecture archOverride = CpuArchitecture.Unknown, ulong? codeRegVa = null, ulong? metaRegVa = null,
        string? signaturesPath = null, bool signaturesClosest = false,
        ICSharpCode.Decompiler.CSharp.LanguageVersion? csharpLanguageVersion = null)
    {
        Core.Lifting.Runtime.HelperSignatureLibrary? signatures = null;
        if (signaturesPath is { Length: > 0 })
        {
            signatures = Core.Lifting.Runtime.HelperSignatureLibrary.Parse(File.ReadAllText(signaturesPath))
                ?? throw new InvalidOperationException(
                    $"'{signaturesPath}' is not an il2cppstudio-helper-signatures v1 library; " +
                    "generate one with generate-signatures from a binary you own.");
        }
        var loadOptions = new WorkspaceOptions
        {
            SubstituteBcl = substituteBcl,
            RelaxInlinedAccess = relaxInlinedAccess,
            BclReferenceDirectory = bclDir,
            UseBuildBackup = useBuildBackup,
            SwitchKeysetPath = switchKeysetPath,
            Ps4PkgPasscode = ps4Passcode,
            MetadataXorKey = metadataXorKey,
            IsMemoryDump = isMemoryDump,
            ImageBaseOverride = imageBaseOverride,
            ArchitectureOverride = archOverride,
            CodeRegistrationVa = codeRegVa,
            MetadataRegistrationVa = metaRegVa,
            HelperSignatures = signatures,
            HelperSignaturesClosestFallback = signaturesClosest,
            CSharpLanguageVersion = csharpLanguageVersion,
        };
        var ws = t_warmWorkspaceProvider is { } warmProvider
            ? warmProvider(path, loadOptions, sink)
            : Il2CppWorkspace.Load(path, sink, loadOptions);
        if (ws.SignatureLibraryStatus is { } sigStatus)
            Console.Error.WriteLine(sigStatus.Describe());
        Console.Error.WriteLine(ws.ModeLabel);
        return ws;
    }

    /// <summary>Resolves --type / --method; prints candidates and returns false when ambiguous or missing.</summary>
    public static bool TryResolve(Il2CppWorkspace ws, string typeName, string? methodName, out TypeModel type, out List<MethodModel> methods)
    {
        type = null!;
        methods = [];
        // The ambiguity message below promises "Name [Image]", so accept it (the same type name can be in several assemblies).
        string? image = null;
        if (typeName.EndsWith(']') && typeName.LastIndexOf(" [", StringComparison.Ordinal) is > 0 and var bracket)
        {
            image = typeName[(bracket + 2)..^1];
            typeName = typeName[..bracket];
        }
        var types = ws.FindTypes(typeName);
        if (image is not null)
            types = [.. types.Where(t => string.Equals(System.IO.Path.GetFileNameWithoutExtension(t.ImageName),
                System.IO.Path.GetFileNameWithoutExtension(image), StringComparison.OrdinalIgnoreCase))];
        if (types.Count == 0)
        {
            var suggestions = ws.Model.Types.Where(t => t.FullName.Contains(typeName, StringComparison.OrdinalIgnoreCase)).Take(10).ToList();
            Console.Error.WriteLine($"Type '{typeName}' not found.{(suggestions.Count > 0 ? " Did you mean: " + string.Join(", ", suggestions.Select(s => s.FullName)) : "")}");
            return false;
        }
        if (types.Count > 1)
        {
            Console.Error.WriteLine($"'{typeName}' is ambiguous; use the full name: {string.Join(", ", types.Select(t => $"{t.FullName} [{t.ImageName}]"))}");
            return false;
        }
        type = types[0];
        if (methodName is null) return true;
        var name = methodName;
        methods = [.. type.Methods.Where(m => m.Name == name || m.DisplaySignature == name)];
        if (methods.Count == 0)
        {
            Console.Error.WriteLine($"Method '{methodName}' not found on {type.FullName}. Methods: {string.Join(", ", type.Methods.Select(m => m.Name).Distinct())}");
            return false;
        }
        return true;
    }

    /// <summary>Finds a method by name across all types (for verbs that take only --method), or "Type::Method".</summary>
    public static List<(TypeModel Type, MethodModel Method)> FindMethods(Il2CppWorkspace ws, string spec, string? typeName)
    {
        var sep = spec.IndexOf("::", StringComparison.Ordinal);
        if (sep > 0) { typeName = spec[..sep]; spec = spec[(sep + 2)..]; }
        var types = typeName is null ? ws.Model.Types : ws.FindTypes(typeName);
        return [.. types.SelectMany(t => t.Methods.Where(m => m.Name == spec).Select(m => (t, m)))];
    }

    public static readonly CliJsonContext JsonContext = CliJsonContext.Create();

    public static void WriteJson<T>(T value, JsonTypeInfo<T> typeInfo) => Console.WriteLine(JsonSerializer.Serialize(value, typeInfo));
}
