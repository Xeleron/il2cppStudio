using Iced.Intel;

namespace Il2CppStudio.Core.Lifting;

/// <summary>True access direction of a memory operand, independent of operand position.</summary>
[Flags]
internal enum MemAccess
{
    None = 0,
    Read = 1,
    Write = 2,
    Conditional = 4,
}

/// <summary>
/// Classifies memory accesses by their actual direction via Iced's used-memory
/// analysis, never by operand position: cmp/test/bt read through operand 0,
/// RMW instructions read and write through operand 0, and push/pop/string
/// operations access memory implicitly. Unclassifiable shapes (segmented,
/// gather, unknown access) return false so callers decline conservatively.
/// </summary>
internal static class MemoryAccessClassifier
{
    internal readonly record struct Entry(
        Register Base, Register Index, long Displacement, int Size, MemAccess Access);

    internal static bool TryClassify(
        InstructionInfoFactory factory, in Instruction ins, out List<Entry> entries)
    {
        entries = [];
        foreach (var mem in factory.GetInfo(ins).GetUsedMemory())
        {
            if (mem.Segment is Register.FS or Register.GS || mem.VsibSize > 0)
                return false;
            var access = mem.Access switch
            {
                OpAccess.Read or OpAccess.CondRead => MemAccess.Read,
                OpAccess.Write => MemAccess.Write,
                OpAccess.ReadWrite or OpAccess.ReadCondWrite => MemAccess.Read | MemAccess.Write,
                OpAccess.CondWrite => MemAccess.Write | MemAccess.Conditional,
                OpAccess.NoMemAccess => MemAccess.None,
                _ => (MemAccess?)null,
            };
            if (access is null) return false;
            if (access == MemAccess.None) continue;
            var size = mem.MemorySize.GetSize();
            if (size <= 0) return false;
            entries.Add(new Entry(mem.Base, mem.Index,
                unchecked((long)mem.Displacement), size, access.Value));
        }
        return true;
    }
}
