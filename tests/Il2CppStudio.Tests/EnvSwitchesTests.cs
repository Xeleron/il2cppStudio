using System.Reflection;
using System.Text.RegularExpressions;
using Il2CppStudio.Core;

namespace Il2CppStudio.Tests;

/// <summary>
/// The environment-switch registry is the single source for every
/// <c>IL2CPPSTUDIO_*</c> variable: direct reads outside the registry, a switch
/// used but not registered, and a registered switch with no call site all
/// fail here, so the switch surface cannot drift or rot silently.
/// </summary>
public sealed class EnvSwitchesTests
{
    // Built by concatenation so this file does not trip its own literal scan.
    private const string UnknownName = "IL2CPPSTUDIO_" + "NOT_A_SWITCH";

    private static string RepoRoot()
    {
        var dir = new DirectoryInfo(AppContext.BaseDirectory);
        while (dir is not null && !File.Exists(Path.Combine(dir.FullName, "Il2CppStudio.slnx")))
            dir = dir.Parent;
        Assert.NotNull(dir);
        return dir!.FullName;
    }

    private static IEnumerable<string> SourceFiles(string root) =>
        new[] { "src", "tests" }
            .SelectMany(d => Directory.EnumerateFiles(Path.Combine(root, d), "*.cs",
                SearchOption.AllDirectories))
            .Where(f => !f.Contains($"{Path.DirectorySeparatorChar}obj{Path.DirectorySeparatorChar}")
                        && !f.Contains($"{Path.DirectorySeparatorChar}bin{Path.DirectorySeparatorChar}"))
            .Where(f => !f.EndsWith(Path.Combine("Config", "EnvSwitches.cs"), StringComparison.Ordinal));

    [Fact]
    public void RegistryEntriesAreWellFormed()
    {
        Assert.NotEmpty(EnvSwitches.All);
        Assert.Equal(EnvSwitches.All.Count,
            EnvSwitches.All.Select(s => s.Name).Distinct(StringComparer.Ordinal).Count());
        Assert.Equal(EnvSwitches.All.Select(s => s.Name).OrderBy(n => n, StringComparer.Ordinal),
            EnvSwitches.All.Select(s => s.Name));
        foreach (var entry in EnvSwitches.All)
        {
            Assert.StartsWith("IL2CPPSTUDIO_", entry.Name);
            Assert.False(string.IsNullOrWhiteSpace(entry.Purpose), entry.Name);
            Assert.False(string.IsNullOrWhiteSpace(entry.Default), entry.Name);
            Assert.False(string.IsNullOrWhiteSpace(entry.Owner), entry.Name);
            Assert.False(string.IsNullOrWhiteSpace(entry.AddedIn), entry.Name);
            // Bisection scaffolding must say when it goes away; permanent
            // switches must not pretend to expire.
            if (entry.Kind is EnvSwitchKind.KillSwitch or EnvSwitchKind.Trace)
                Assert.False(string.IsNullOrWhiteSpace(entry.Expiry), entry.Name);
            else
                Assert.Null(entry.Expiry);
            Assert.Same(entry, EnvSwitches.Find(entry.Name));
        }
        Assert.Null(EnvSwitches.Find(UnknownName));
    }

    [Fact]
    public void ConstantsAndRegistryAgree()
    {
        var constants = typeof(EnvSwitches)
            .GetFields(BindingFlags.Public | BindingFlags.Static)
            .Where(f => f.IsLiteral && f.FieldType == typeof(string))
            .Select(f => (string)f.GetRawConstantValue()!)
            .ToHashSet(StringComparer.Ordinal);
        Assert.Equal(constants,
            EnvSwitches.All.Select(s => s.Name).ToHashSet(StringComparer.Ordinal));
    }

    [Fact]
    public void NoDirectEnvironmentReadsOutsideRegistry()
    {
        var root = RepoRoot();
        // Non-switch variables the codebase legitimately reads directly.
        var allowed = new HashSet<string>(StringComparer.Ordinal) { "PATH", "DOTNET_ROOT", "CI" };
        var literal = new Regex("\"IL2CPPSTUDIO_[A-Z0-9_]+\"");
        var directRead = new Regex(@"GetEnvironmentVariable\(\s*""([^""]+)""");
        var offenders = new List<string>();
        foreach (var file in SourceFiles(root))
        {
            var text = File.ReadAllText(file);
            var relative = Path.GetRelativePath(root, file);
            foreach (Match match in literal.Matches(text))
                offenders.Add($"{relative}: switch literal {match.Value} outside the registry");
            foreach (Match match in directRead.Matches(text))
                if (!allowed.Contains(match.Groups[1].Value))
                    offenders.Add($"{relative}: direct read of {match.Groups[1].Value}");
            if (text.Contains("GetEnvironment" + "Variables()"))
                offenders.Add($"{relative}: enumerates the environment outside the registry");
        }
        Assert.True(offenders.Count == 0, string.Join("\n", offenders));
    }

    [Fact]
    public void EveryRegisteredSwitchHasACallSite()
    {
        var root = RepoRoot();
        var used = new HashSet<string>(StringComparer.Ordinal);
        var reference = new Regex(@"EnvSwitches\.([A-Z][A-Za-z0-9]*)");
        foreach (var file in SourceFiles(root))
            foreach (Match match in reference.Matches(File.ReadAllText(file)))
                used.Add(match.Groups[1].Value);

        var constants = typeof(EnvSwitches)
            .GetFields(BindingFlags.Public | BindingFlags.Static)
            .Where(f => f.IsLiteral && f.FieldType == typeof(string))
            .Select(f => f.Name)
            .ToList();
        var unused = constants.Where(c => !used.Contains(c)).ToList();
        Assert.True(unused.Count == 0,
            $"Registered but unused switches (remove the entry or wire the call site): {string.Join(", ", unused)}");
    }

    [Theory]
    [InlineData(null, false)]
    [InlineData("", false)]
    [InlineData(" ", false)]
    [InlineData("0", false)]
    [InlineData("false", false)]
    [InlineData("FALSE", false)]
    [InlineData("no", false)]
    [InlineData("off", false)]
    [InlineData("1", true)]
    [InlineData("true", true)]
    [InlineData("yes", true)]
    [InlineData("anything", true)]
    public void BooleanSemanticsAreUniform(string? value, bool expected) =>
        Assert.Equal(expected, EnvSwitches.IsTruthy(value));

    [Fact]
    public void UnregisteredReadThrows()
    {
        Assert.Throws<ArgumentException>(() => EnvSwitches.IsOn(UnknownName));
        Assert.Throws<ArgumentException>(() => EnvSwitches.GetValue(UnknownName));
    }

    [Fact]
    public void UnknownAndNonDefaultNamesAreReportedWithoutValues()
    {
        var unknown = UnknownName;
        var previousUnknown = Environment.GetEnvironmentVariable(unknown);
        var previousNoCache = EnvSwitches.GetValue(EnvSwitches.NoCache);
        try
        {
            Environment.SetEnvironmentVariable(unknown, "secret-value");
            Environment.SetEnvironmentVariable(EnvSwitches.NoCache, "1");
            Assert.Contains(unknown, EnvSwitches.UnknownNames());
            Assert.Contains(unknown, EnvSwitches.PresentNames());
            Assert.Contains(EnvSwitches.NoCache, EnvSwitches.NonDefaultNames());
            Assert.DoesNotContain(unknown, EnvSwitches.NonDefaultNames());

            var warning = new StringWriter();
            EnvSwitches.WarnUnknownOnce(warning);
            // Warn-once state is process-wide; a second call must not repeat.
            var second = new StringWriter();
            EnvSwitches.WarnUnknownOnce(second);
            Assert.Equal("", second.ToString());
            Assert.DoesNotContain("secret-value", warning.ToString());

            Environment.SetEnvironmentVariable(EnvSwitches.NoCache, "0");
            Assert.DoesNotContain(EnvSwitches.NoCache, EnvSwitches.NonDefaultNames());
        }
        finally
        {
            Environment.SetEnvironmentVariable(unknown, previousUnknown);
            Environment.SetEnvironmentVariable(EnvSwitches.NoCache, previousNoCache);
        }
    }

    [Fact]
    public void DescribeReportsStateWithoutValues()
    {
        var states = EnvSwitches.Describe();
        Assert.Equal(EnvSwitches.All.Count, states.Count);
        Assert.All(states, s => Assert.Contains(s.State, new[] { "on", "off", "set", "unset" }));
        var noCache = states.Single(s => s.Switch.Name == EnvSwitches.NoCache);
        Assert.Equal(EnvSwitches.IsOn(EnvSwitches.NoCache) ? "on" : "off", noCache.State);
        Assert.Equal(noCache.State == "on", noCache.NonDefault);
    }

    [Fact]
    public void NumericReadsFallBack()
    {
        var previous = EnvSwitches.GetValue(EnvSwitches.ExportDegree);
        try
        {
            Environment.SetEnvironmentVariable(EnvSwitches.ExportDegree, null);
            Assert.Equal(7, EnvSwitches.GetInt(EnvSwitches.ExportDegree, 7, requirePositive: true));
            Environment.SetEnvironmentVariable(EnvSwitches.ExportDegree, "3");
            Assert.Equal(3, EnvSwitches.GetInt(EnvSwitches.ExportDegree, 7, requirePositive: true));
            Environment.SetEnvironmentVariable(EnvSwitches.ExportDegree, "0");
            Assert.Equal(7, EnvSwitches.GetInt(EnvSwitches.ExportDegree, 7, requirePositive: true));
            Assert.Equal(0, EnvSwitches.GetInt(EnvSwitches.ExportDegree, 7));
            Environment.SetEnvironmentVariable(EnvSwitches.ExportDegree, "junk");
            Assert.Equal(7, EnvSwitches.GetInt(EnvSwitches.ExportDegree, 7));
            Assert.Equal(9L, EnvSwitches.GetLong(EnvSwitches.ExportDegree, 9L));
        }
        finally
        {
            Environment.SetEnvironmentVariable(EnvSwitches.ExportDegree, previous);
        }
    }
}
