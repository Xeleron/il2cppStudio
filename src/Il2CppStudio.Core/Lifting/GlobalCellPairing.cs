using System.Collections.Concurrent;
using Il2CppStudio.Core.Diagnostics;

namespace Il2CppStudio.Core.Lifting;

/// <summary>
/// Whole-program store/load pairing census for declined writable-global
/// cells. A cell's managed identity could only ever be proven by pairing
/// its writers with its readers across the whole program (a single writer
/// storing a known value, read in a shape that value explains); proximity
/// to a metadata slot proves nothing. This instrument aggregates, per
/// cell, the distinct writer/reader methods and store shapes seen while
/// lifting, and dumps generic buckets at census end. Addresses and method
/// identities stay inside the process; only counts leave. The scanned set
/// is whatever the census lifted, so a cell with no writer in the set may
/// still be written outside it — the buckets size the proof obligation,
/// they do not discharge it.
/// </summary>
public static class GlobalCellPairing
{
    private sealed class Cell
    {
        public HashSet<ulong> Writers { get; } = [];
        public HashSet<ulong> Readers { get; } = [];
        public HashSet<int> Sizes { get; } = [];
        public HashSet<string> StoreShapes { get; } = [];
        public HashSet<string> ValueShapes { get; } = [];
        public HashSet<string> ReaderUses { get; } = [];
    }

    private static readonly ConcurrentDictionary<ulong, Cell> Cells = new();

    public static void Record(ulong cellVa, ulong methodVa, bool isStore, int size, string storeShape,
        string valueShape = "", string readerUse = "")
    {
        var cell = Cells.GetOrAdd(cellVa, _ => new Cell());
        lock (cell)
        {
            (isStore ? cell.Writers : cell.Readers).Add(methodVa);
            cell.Sizes.Add(size);
            if (isStore)
            {
                cell.StoreShapes.Add(storeShape);
                if (valueShape.Length > 0) cell.ValueShapes.Add(valueShape);
            }
            else if (readerUse.Length > 0) cell.ReaderUses.Add(readerUse);
        }
    }

    /// <summary>Emits generic pairing buckets and clears the aggregation.</summary>
    public static void DumpCounters()
    {
        if (!ShapeCounters.Enabled || Cells.IsEmpty) return;
        foreach (var cell in Cells.Values)
        {
            string writers, readers;
            string sizes, shapes;
            lock (cell)
            {
                writers = cell.Writers.Count switch { 0 => "0", 1 => "1", _ => "many" };
                readers = cell.Readers.Count switch { 0 => "0", 1 => "1", <= 4 => "few", _ => "many" };
                sizes = string.Join("+", cell.Sizes.Order());
                shapes = cell.StoreShapes.Count == 0 ? "none"
                    : cell.StoreShapes.Count == 1 ? cell.StoreShapes.First() : "mixed";
            }
            ShapeCounters.Hit(
                $"global-pairing:writers{writers}:readers{readers}:sizes{sizes}:store={shapes}");
            // Stored-value typing paired with reader use: a single writer
            // storing a value of known shape (a metadata-usage address, a
            // constant, a field load) read in a shape that value explains is
            // the only identity proof available; anything else declines.
            string values, uses;
            lock (cell)
            {
                values = cell.ValueShapes.Count == 0 ? "none"
                    : cell.ValueShapes.Count == 1 ? cell.ValueShapes.First() : "mixed";
                uses = cell.ReaderUses.Count == 0 ? "none"
                    : cell.ReaderUses.Count == 1 ? cell.ReaderUses.First() : "mixed";
            }
            ShapeCounters.Hit(
                $"global-pairing-value:writers{writers}:readers{readers}:value={values}:readeruse={uses}");
        }
        Cells.Clear();
    }
}
