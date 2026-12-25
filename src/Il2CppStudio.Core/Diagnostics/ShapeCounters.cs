using System.Collections.Concurrent;

namespace Il2CppStudio.Core.Diagnostics;

/// <summary>
/// Opt-in residue-shape counters (<c>IL2CPPSTUDIO_SHAPE_COUNTERS=1</c>): counts of
/// lifter decline/merge shapes by generic shape key only (no names, no addresses),
/// so completeness work can be ranked by measured ceiling instead of guesswork.
/// Disabled by default; when disabled every call is a single volatile read.
/// </summary>
public static class ShapeCounters
{
    public static readonly bool Enabled =
        Environment.GetEnvironmentVariable("IL2CPPSTUDIO_SHAPE_COUNTERS") == "1";

    private static readonly ConcurrentDictionary<string, long> Counts = new();

    public static void Hit(string key)
    {
        if (!Enabled) return;
        Counts.AddOrUpdate(key, 1, static (_, n) => n + 1);
    }

    public static IReadOnlyList<KeyValuePair<string, long>> Snapshot() =>
        Counts.OrderByDescending(kv => kv.Value).ThenBy(kv => kv.Key, StringComparer.Ordinal).ToList();

    public static void Clear() => Counts.Clear();

    /// <summary>Writes the counter table to stderr when enabled; a no-op otherwise.</summary>
    public static void DumpToStderr()
    {
        if (!Enabled) return;
        Console.Error.WriteLine("=== shape counters (IL2CPPSTUDIO_SHAPE_COUNTERS=1) ===");
        foreach (var (key, count) in Snapshot())
            Console.Error.WriteLine($"{count,8}  {key}");
    }
}
