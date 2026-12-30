using ICSharpCode.Decompiler.CSharp;

namespace Il2CppStudio.Core.Decompilation;

/// <summary>
/// One selectable C# language version exposed by the CLI (<c>--csharp</c>), GUI dropdown,
/// MCP tools, and Roslyn compile gate (<c>validate --langversion</c>).
/// </summary>
public sealed record CSharpLanguageVersionOption(
    LanguageVersion Version,
    string DisplayName,
    string CliToken,
    string RoslynLangVersion);

/// <summary>
/// Complete catalog of concrete <see cref="LanguageVersion"/> values supported by the
/// bundled <c>ICSharpCode.Decompiler</c> package, in ascending order with ILSpy-style labels.
/// Sentinel aliases (<see cref="LanguageVersion.Latest"/> and <see cref="LanguageVersion.Preview"/>)
/// are excluded from <see cref="All"/> so there are no duplicate dropdown entries.
/// </summary>
public static class CSharpLanguageVersions
{
    public static IReadOnlyList<CSharpLanguageVersionOption> All { get; } =
    [
        new(LanguageVersion.CSharp1,    "C# 1.0 / VS .NET",    "1.0",  "1"),
        new(LanguageVersion.CSharp2,    "C# 2.0 / VS 2005",    "2.0",  "2"),
        new(LanguageVersion.CSharp3,    "C# 3.0 / VS 2008",    "3.0",  "3"),
        new(LanguageVersion.CSharp4,    "C# 4.0 / VS 2010",    "4.0",  "4"),
        new(LanguageVersion.CSharp5,    "C# 5.0 / VS 2012",    "5.0",  "5"),
        new(LanguageVersion.CSharp6,    "C# 6.0 / VS 2015",    "6.0",  "6"),
        new(LanguageVersion.CSharp7,    "C# 7.0 / VS 2017",    "7.0",  "7"),
        new(LanguageVersion.CSharp7_1,  "C# 7.1 / VS 2017.3",  "7.1",  "7.1"),
        new(LanguageVersion.CSharp7_2,  "C# 7.2 / VS 2017.4",  "7.2",  "7.2"),
        new(LanguageVersion.CSharp7_3,  "C# 7.3 / VS 2017.7",  "7.3",  "7.3"),
        new(LanguageVersion.CSharp8_0,  "C# 8.0 / VS 2019",    "8.0",  "8.0"),
        new(LanguageVersion.CSharp9_0,  "C# 9.0 / VS 2019.8",  "9.0",  "9.0"),
        new(LanguageVersion.CSharp10_0, "C# 10.0 / VS 2022",   "10.0", "10.0"),
        new(LanguageVersion.CSharp11_0, "C# 11.0 / VS 2022.4", "11.0", "11.0"),
        new(LanguageVersion.CSharp12_0, "C# 12.0 / VS 2022.8", "12.0", "12.0"),
        new(LanguageVersion.CSharp13_0, "C# 13.0 / VS 2022.12","13.0", "13.0"),
        new(LanguageVersion.CSharp14_0, "C# 14.0 / VS 2026",   "14.0", "14.0"),
        new(LanguageVersion.CSharp15_0, "C# 15.0 / VS 202x.yy","15.0", "latest"),
    ];

    /// <summary>
    /// Default output language version: C# 9.0, the newest version Unity
    /// recompiles. A higher default silently emits syntax the target
    /// toolchain cannot build; newer versions stay selectable explicitly.
    /// </summary>
    public static LanguageVersion Default => LanguageVersion.CSharp9_0;

    /// <summary>
    /// The C# version the game's Unity version recompiles, derived from
    /// the detected Unity version: Unity 2021.2+ and Unity 6 (6000.x)
    /// use C# 9.0, 2020.2-2021.1 use C# 8.0, 2018.3-2020.1 use
    /// C# 7.3, 2017.1-2018.2 use C# 6.0, older uses C# 4.0. An unknown
    /// or unparsable Unity version falls back to <see cref="Default"/>
    /// (C# 9.0), stated rather than silently assuming the latest.
    /// </summary>
    public static LanguageVersion ForUnityVersion(string? unityVersion)
    {
        if (unityVersion is null) return Default;
        var parts = unityVersion.Split('.');
        if (parts.Length < 2
            || !int.TryParse(parts[0], out var major)
            || !int.TryParse(new string(parts[1].TakeWhile(char.IsDigit).ToArray()), out var minor))
            return Default;
        if (major >= 6000) return LanguageVersion.CSharp9_0;
        return (major, minor) switch
        {
            (>= 2022, _) => LanguageVersion.CSharp9_0,
            (2021, >= 2) => LanguageVersion.CSharp9_0,
            (>= 2021, _) => LanguageVersion.CSharp8_0,
            (2020, >= 2) => LanguageVersion.CSharp8_0,
            (>= 2019, _) => LanguageVersion.CSharp7_3,
            (2018, >= 3) => LanguageVersion.CSharp7_3,
            (>= 2018, _) => LanguageVersion.CSharp6,
            (>= 2017, _) => LanguageVersion.CSharp6,
            _ => LanguageVersion.CSharp4,
        };
    }

    public static LanguageVersion HighestConcrete => LanguageVersion.CSharp15_0;

    public const string SupportedValuesText = "1..15 (1.0..15.0, 7.1, 7.2, 7.3), unity (9.0), latest";

    public static LanguageVersion Normalize(LanguageVersion version)
    {
        if (version is LanguageVersion.Latest or LanguageVersion.Preview)
            return HighestConcrete;
        for (var i = 0; i < All.Count; i++)
            if (All[i].Version == version) return version;
        return HighestConcrete;
    }

    public static CSharpLanguageVersionOption GetOption(LanguageVersion version)
    {
        var normalized = Normalize(version);
        for (var i = 0; i < All.Count; i++)
            if (All[i].Version == normalized) return All[i];
        return All[^1];
    }

    public static bool TryParse(string? raw, out LanguageVersion version)
    {
        version = Default;
        if (string.IsNullOrWhiteSpace(raw)) return false;

        var s = raw.Trim();
        if (s.StartsWith("csharp", StringComparison.OrdinalIgnoreCase))
            s = s[6..].Trim();
        else if (s.StartsWith("c#", StringComparison.OrdinalIgnoreCase))
            s = s[2..].Trim();

        switch (s.ToLowerInvariant())
        {
            case "1" or "1.0" or "1_0": version = LanguageVersion.CSharp1; return true;
            case "2" or "2.0" or "2_0": version = LanguageVersion.CSharp2; return true;
            case "3" or "3.0" or "3_0": version = LanguageVersion.CSharp3; return true;
            case "4" or "4.0" or "4_0": version = LanguageVersion.CSharp4; return true;
            case "5" or "5.0" or "5_0": version = LanguageVersion.CSharp5; return true;
            case "6" or "6.0" or "6_0": version = LanguageVersion.CSharp6; return true;
            case "7" or "7.0" or "7_0": version = LanguageVersion.CSharp7; return true;
            case "7.1" or "7_1": version = LanguageVersion.CSharp7_1; return true;
            case "7.2" or "7_2": version = LanguageVersion.CSharp7_2; return true;
            case "7.3" or "7_3": version = LanguageVersion.CSharp7_3; return true;
            case "8" or "8.0" or "8_0": version = LanguageVersion.CSharp8_0; return true;
            case "9" or "9.0" or "9_0" or "unity": version = LanguageVersion.CSharp9_0; return true;
            case "10" or "10.0" or "10_0": version = LanguageVersion.CSharp10_0; return true;
            case "11" or "11.0" or "11_0": version = LanguageVersion.CSharp11_0; return true;
            case "12" or "12.0" or "12_0": version = LanguageVersion.CSharp12_0; return true;
            case "13" or "13.0" or "13_0": version = LanguageVersion.CSharp13_0; return true;
            case "14" or "14.0" or "14_0": version = LanguageVersion.CSharp14_0; return true;
            case "15" or "15.0" or "15_0" or "preview": version = LanguageVersion.CSharp15_0; return true;
            case "latest": version = LanguageVersion.Latest; return true;
            default: return false;
        }
    }

    public static bool TryResolveRoslynLangVersion(string? raw, out string roslynLangVersion)
    {
        roslynLangVersion = "latest";
        if (string.IsNullOrWhiteSpace(raw)) return false;

        var trimmed = raw.Trim();
        if (TryParse(trimmed, out var lv))
        {
            roslynLangVersion = lv == LanguageVersion.Latest
                ? "latest"
                : GetOption(lv).RoslynLangVersion;
            return true;
        }

        switch (trimmed.ToLowerInvariant())
        {
            case "default": roslynLangVersion = "default"; return true;
            case "latestmajor": roslynLangVersion = "latestmajor"; return true;
            case "preview": roslynLangVersion = "preview"; return true;
            default: return false;
        }
    }
}
