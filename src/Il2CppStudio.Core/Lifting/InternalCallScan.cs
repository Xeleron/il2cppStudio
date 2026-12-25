using System.Collections.Concurrent;
using Iced.Intel;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Metadata;

namespace Il2CppStudio.Core.Lifting;

/// <summary>
/// Resolves the C++ signatures passed to <c>il2cpp_resolve_icall</c> (<c>Namespace.Type::Method(params)</c>)
/// back to metadata method definitions. The lookup is read-only and built once per assembly; each signature
/// result is cached.
/// </summary>
internal sealed class InternalCallSignatures
{
    internal static bool IsInternalCall(Il2CppMethodDefinition method) =>
        (method.IFlags & (ushort)System.Reflection.MethodImplAttributes.InternalCall) != 0;

    private readonly GlobalMetadata _md;
    private readonly TypeNameService _names;
    private readonly Dictionary<string, List<int>> _typesByName = new(StringComparer.Ordinal);
    private readonly ConcurrentDictionary<string, int> _resolved = new(StringComparer.Ordinal);

    public InternalCallSignatures(NativeSymbolizer sym) : this(sym.Metadata, sym.Names) { }

    internal InternalCallSignatures(GlobalMetadata metadata, TypeNameService names)
    {
        _md = metadata;
        _names = names;
        for (var i = 0; i < _md.TypeDefinitions.Length; i++)
        {
            var name = _names.TypeDefName(i, true);
            if (!_typesByName.TryGetValue(name, out var list))
                _typesByName[name] = list = [];
            list.Add(i);
        }
    }

    public int Resolve(string signature) => _resolved.GetOrAdd(signature, ResolveCore);

    private int ResolveCore(string signature)
    {
        var sep = signature.IndexOf("::", StringComparison.Ordinal);
        if (sep <= 0) return -1;
        var typePart = signature[..sep].Trim();
        var rest = signature[(sep + 2)..];
        var open = rest.IndexOf('(');
        if (open <= 0) return -1;
        var methodName = rest[..open].Trim();
        var close = rest.LastIndexOf(')');
        if (close <= open || rest[(close + 1)..].Trim().Length != 0) return -1;
        var parameterPart = rest[(open + 1)..close].Trim();
        var parameters = SplitParameters(parameterPart);
        if (methodName.Length == 0 || typePart.Length == 0) return -1;

        if (FindTypes(typePart) is not { } types) return -1;
        var match = -1;
        foreach (var tdIndex in types)
        {
            var td = _md.TypeDefinitions[tdIndex];
            for (var i = 0; i < td.MethodCount; i++)
            {
                var methodIndex = td.MethodStart + i;
                var method = _md.Methods[methodIndex];
                if (!IsInternalCall(method) || method.GenericContainerIndex >= 0
                    || method.ParameterCount != parameters.Count
                    || _md.GetString(method.NameIndex) != methodName
                    || !ParametersMatch(methodIndex, parameters))
                    continue;
                if (match >= 0) return -1;
                match = methodIndex;
            }
        }

        return match;
    }

    private List<int>? FindTypes(string typePart)
    {
        if (_typesByName.TryGetValue(typePart, out var direct)) return direct;
        var normalized = typePart.Replace('/', '.');
        if (_typesByName.TryGetValue(normalized, out var nested)) return nested;
        return null;
    }

    private bool ParametersMatch(int methodIndex, List<string> parameters)
    {
        var method = _md.Methods[methodIndex];
        if (parameters.Count != 0 && (method.ParameterStart < 0 || method.ParameterStart > _md.Parameters.Length - parameters.Count))
            return false;
        for (var p = 0; p < parameters.Count; p++)
        {
            var pd = _md.Parameters[method.ParameterStart + p];
            if (_names.Registration?.TryGetType(pd.TypeIndex, out var type) != true) return false;
            var actual = NormalizeTypeName(_names.QualifiedCSharpName(type));
            var expected = NormalizeTypeName(parameters[p]);
            if (!string.Equals(actual, expected, StringComparison.Ordinal))
                return false;
        }
        return true;
    }

    private static string NormalizeTypeName(string name)
    {
        var s = name.Trim();
        if (s.StartsWith("const ", StringComparison.Ordinal)) s = s[6..].Trim();
        if (s.StartsWith("ref ", StringComparison.Ordinal)) s = s[4..].Trim() + "&";
        else if (s.StartsWith("out ", StringComparison.Ordinal)) s = s[4..].Trim() + "&";
        else if (s.StartsWith("in ", StringComparison.Ordinal)) s = s[3..].Trim() + "&";
        var suffixIndex = s.IndexOfAny(['&', '*', '[']);
        var suffix = suffixIndex < 0 ? "" : s[suffixIndex..];
        var head = suffixIndex < 0 ? s : s[..suffixIndex].TrimEnd();
        return (head switch
        {
            "System.Void" => "void",
            "System.Boolean" => "bool",
            "System.Char" => "char",
            "System.SByte" => "sbyte",
            "System.Byte" => "byte",
            "System.Int16" => "short",
            "System.UInt16" => "ushort",
            "System.Int32" => "int",
            "System.UInt32" => "uint",
            "System.Int64" => "long",
            "System.UInt64" => "ulong",
            "System.Single" => "float",
            "System.Double" => "double",
            "System.String" => "string",
            "System.Object" => "object",
            "System.IntPtr" => "nint",
            "System.UIntPtr" => "nuint",
            _ => head,
        }) + suffix;
    }

    internal static List<string> SplitParameters(string text)
    {
        var result = new List<string>();
        if (text.Length == 0 || text == "void") return result;
        var depth = 0;
        var start = 0;
        for (var i = 0; i < text.Length; i++)
        {
            var c = text[i];
            if (c is '<' or '(' or '[') depth++;
            else if (c is '>' or ')' or ']' && depth > 0) depth--;
            else if (c == ',' && depth == 0)
            {
                var part = text[start..i].Trim();
                if (part.Length > 0) result.Add(part);
                start = i + 1;
            }
        }
        var tail = text[start..].Trim();
        if (tail.Length > 0) result.Add(tail);
        return result;
    }
}

/// <summary>
/// Per-method scan of Win64 il2cpp icall resolver sequences:
/// <c>mov rax,[cache]; test rax,rax; jne ready; lea rcx,[signature]; call il2cpp_resolve_icall;
/// test rax,rax; je trap; mov [cache],rax; ready:</c>.
/// Records cache-global → Metadata method and marks the cold resolver branch/body as runtime plumbing.
/// </summary>
internal sealed class InternalCallScan
{
    public Dictionary<ulong, int> CacheGlobals { get; } = [];
    public Dictionary<ulong, int> CacheCalls { get; } = [];
    public HashSet<int> PreElided { get; } = [];
    public int ElidedGuards { get; private set; }

    public static InternalCallScan Scan(IReadOnlyList<Instruction> instructions, NativeSymbolizer sym,
        Runtime.RuntimeHelperMap? helpers, InternalCallSignatures signatures) =>
        Scan(instructions, sym.Registration.Reader, helpers is null ? null : helpers.KindOf, signatures.Resolve, ArgumentLocations.PointerSize);

    /// <summary>Testable core: the resolver and signature resolver are injected so synthetic sequences need no binary.</summary>
    internal static InternalCallScan Scan(IReadOnlyList<Instruction> instructions, VirtualReader reader,
        Func<ulong, Runtime.RuntimeHelperKind>? kindOf, Func<string, int> resolveSignature, int pointerSize)
    {
        var result = new InternalCallScan();
        if (kindOf is null || instructions.Count == 0) return result;

        var indexOfVa = new Dictionary<ulong, int>(instructions.Count);
        for (var i = 0; i < instructions.Count; i++) indexOfVa[instructions[i].IP] = i;
        ILookup<ulong, ulong>? branchOrigins = null;

        for (var callIndex = 0; callIndex < instructions.Count; callIndex++)
        {
            var call = instructions[callIndex];
            if (call.FlowControl != FlowControl.Call
                || call.Op0Kind is not (OpKind.NearBranch64 or OpKind.NearBranch32)
                || kindOf(call.NearBranchTarget) != Runtime.RuntimeHelperKind.ResolveInternalCall)
                continue;

            var signatureAddress = FindSignatureAddress(instructions, callIndex, pointerSize);
            if (signatureAddress == 0)
            {
                ShapeCounters.Hit("icall-scan-decline:no-signature-address");
                continue;
            }
            var signature = reader.ReadCString(signatureAddress);
            if (string.IsNullOrWhiteSpace(signature) || !signature.Contains("::", StringComparison.Ordinal)
                || !signature.All(c => c is >= ' ' and <= '~'))
            {
                ShapeCounters.Hit("icall-scan-decline:signature-shape");
                continue;
            }
            var methodIndex = resolveSignature(signature);
            if (methodIndex < 0)
            {
                ShapeCounters.Hit("icall-scan-decline:signature-unresolved");
                continue;
            }

            if (FindCacheStore(instructions, callIndex, pointerSize, out var storeIndex, out var cacheGlobal))
            {
                result.CacheGlobals[cacheGlobal] = methodIndex;
                if (FindColdGuard(instructions, indexOfVa, callIndex, storeIndex, cacheGlobal, pointerSize) is { } guard)
                {
                    var readyCall = pointerSize == 8 ? FindReadyCall(instructions, guard.ReadyIndex) : -1;
                    branchOrigins ??= instructions.Where(ins => ins.FlowControl is FlowControl.ConditionalBranch or FlowControl.UnconditionalBranch or FlowControl.Call)
                        .ToLookup(ins => ins.NearBranchTarget, ins => ins.IP);
                    var guardIp = instructions[guard.ColdStartIndex].IP;
                    var readyIp = instructions[guard.ReadyIndex].IP;
                    var end = Math.Max(guard.ReadyIndex, readyCall);
                    if (Enumerable.Range(guard.ColdStartIndex - 1, end - guard.ColdStartIndex + 2)
                        .Any(index => branchOrigins[instructions[index].IP].Any(origin => origin != guardIp || instructions[index].IP != readyIp)))
                        continue;
                    if (readyCall >= 0) result.CacheCalls[instructions[readyCall].IP] = methodIndex;
                    var added = false;
                    for (var k = guard.ColdStartIndex; k < guard.ReadyIndex; k++)
                        added |= result.PreElided.Add(k);
                    // A second resolver sequence for the same cache does not double-count its guard.
                    if (added) result.ElidedGuards++;
                    else ShapeCounters.Hit("icall-scan-decline:guard-already-elided");
                }
                else ShapeCounters.Hit("icall-scan-decline:no-cold-guard");
            }
            else ShapeCounters.Hit("icall-scan-decline:no-cache-store");
        }
        return result;
    }

    private static int FindReadyCall(IReadOnlyList<Instruction> instructions, int start)
    {
        for (var index = start; index < Math.Min(start + 8, instructions.Count); index++)
        {
            var ins = instructions[index];
            if (ins is { FlowControl: FlowControl.IndirectCall, Op0Kind: OpKind.Register, Op0Register: Register.RAX })
                return index;
            if (ins.Mnemonic == Mnemonic.Nop) continue;
            if (ins.Mnemonic is not (Mnemonic.Mov or Mnemonic.Lea) || ins.Op0Kind != OpKind.Register
                || !ArgumentLocations.AllArgRegisters(NativeAbi.Win64).Contains(BlockGraph.Normalize(ins.Op0Register)))
                break;
        }
        return -1;
    }

    private static ulong FindSignatureAddress(IReadOnlyList<Instruction> instructions, int callIndex, int pointerSize)
    {
        for (var k = callIndex - 1; k >= Math.Max(0, callIndex - 12); k--)
        {
            var ins = instructions[k];
            if (ins.Op0Kind == OpKind.Register && BlockGraph.Normalize(ins.Op0Register) == Register.RCX
                && ins.Mnemonic is Mnemonic.Lea or Mnemonic.Mov)
            {
                if (ins.Mnemonic == Mnemonic.Lea && TryMemoryAddress(ins, pointerSize, out var address)) return address;
                if (ins.Mnemonic == Mnemonic.Mov
                    && ins.Op1Kind is OpKind.Immediate32 or OpKind.Immediate32to64 or OpKind.Immediate64)
                {
                    var value = unchecked((ulong)ins.GetImmediate(1));
                    if (pointerSize == 4) value &= 0xFFFF_FFFFUL;
                    return value;
                }
                return 0;
            }
            if (ins.FlowControl is FlowControl.Call or FlowControl.ConditionalBranch or FlowControl.UnconditionalBranch
                or FlowControl.IndirectBranch or FlowControl.IndirectCall or FlowControl.Return)
                break;
        }
        return 0;
    }

    private static bool FindCacheStore(IReadOnlyList<Instruction> instructions, int callIndex, int pointerSize,
        out int storeIndex, out ulong global)
    {
        storeIndex = -1;
        global = 0;
        var limit = Math.Min(instructions.Count, callIndex + 16);
        for (var k = callIndex + 1; k < limit; k++)
        {
            var ins = instructions[k];
            if (ins.FlowControl is FlowControl.Call or FlowControl.UnconditionalBranch
                or FlowControl.IndirectBranch or FlowControl.Return)
                break;
            if (ins.Mnemonic != Mnemonic.Mov || ins.Op0Kind != OpKind.Memory
                || ins.Op1Kind != OpKind.Register || BlockGraph.Normalize(ins.Op1Register) != Register.RAX
                || ins.MemorySize.GetSize() != pointerSize
                || ins.MemoryIndex != Register.None || !TryMemoryAddress(ins, pointerSize, out var address))
                continue;
            storeIndex = k;
            global = address;
            return true;
        }
        return false;
    }

    private readonly record struct Guard(int BranchIndex, int ColdStartIndex, int ReadyIndex);

    private static Guard? FindColdGuard(IReadOnlyList<Instruction> instructions, Dictionary<ulong, int> indexOfVa,
        int callIndex, int storeIndex, ulong cacheGlobal, int pointerSize)
    {
        for (var branchIndex = callIndex - 1; branchIndex >= Math.Max(0, callIndex - 24); branchIndex--)
        {
            var branch = instructions[branchIndex];
            if (branch.FlowControl == FlowControl.ConditionalBranch)
            {
                if (branch.Mnemonic is Mnemonic.Jne
                    && indexOfVa.TryGetValue(branch.NearBranchTarget, out var readyIndex)
                    && readyIndex > storeIndex && readyIndex == storeIndex + 1
                    && IsColdRangeValid(instructions, indexOfVa, branchIndex, readyIndex, callIndex, storeIndex, cacheGlobal, pointerSize)
                    && HasCacheGuard(instructions, branchIndex, cacheGlobal, pointerSize))
                    return new Guard(branchIndex, branchIndex, readyIndex);
                break;
            }
            if (branch.FlowControl is FlowControl.Call or FlowControl.UnconditionalBranch
                or FlowControl.IndirectBranch or FlowControl.Return)
                break;
        }
        return null;
    }

    private static bool HasCacheGuard(IReadOnlyList<Instruction> instructions, int branchIndex, ulong cacheGlobal, int pointerSize)
    {
        if (branchIndex <= 0) return false;
        var testIndex = branchIndex - 1;
        // Tolerate a flag-only instruction (for example a nop) between the zero test and the branch.
        var skips = 0;
        while (testIndex >= 0 && skips++ < 3
            && instructions[testIndex] is { Mnemonic: Mnemonic.Nop or Mnemonic.Prefetchnta or Mnemonic.Prefetcht0 or Mnemonic.Prefetchw })
            testIndex--;
        if (testIndex < 0 || !IsZeroTestOfRax(instructions[testIndex])) return false;
        for (var k = testIndex - 1; k >= Math.Max(0, testIndex - 32); k--)
        {
            var ins = instructions[k];
            if (WritesRax(ins))
            {
                return ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == OpKind.Register
                    && BlockGraph.Normalize(ins.Op0Register) == Register.RAX
                    && ins.Op1Kind == OpKind.Memory && ins.MemorySize.GetSize() == pointerSize
                    && ins.MemoryIndex == Register.None
                    && TryMemoryAddress(ins, pointerSize, out var address) && address == cacheGlobal;
            }
            if (ins.FlowControl is FlowControl.Call or FlowControl.ConditionalBranch
                or FlowControl.UnconditionalBranch or FlowControl.IndirectBranch or FlowControl.Return)
                return false;
        }
        return false;
    }

    private static bool IsZeroTestOfRax(in Instruction ins) =>
        ins.Mnemonic == Mnemonic.Test && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register
            && BlockGraph.Normalize(ins.Op0Register) == Register.RAX
            && BlockGraph.Normalize(ins.Op1Register) == Register.RAX
        || ins.Mnemonic == Mnemonic.Cmp && ins.Op0Kind == OpKind.Register
            && BlockGraph.Normalize(ins.Op0Register) == Register.RAX
            && ins.Op1Kind is OpKind.Immediate8 or OpKind.Immediate32 or OpKind.Immediate32to64 or OpKind.Immediate64
            && ins.GetImmediate(1) == 0;

    private static bool WritesRax(in Instruction ins)
    {
        if (ins.Op0Kind == OpKind.Register && BlockGraph.Normalize(ins.Op0Register) == Register.RAX
            && ins.Mnemonic is not (Mnemonic.Test or Mnemonic.Cmp or Mnemonic.Bt or Mnemonic.Push))
            return true;
        return false;
    }

    private static bool IsColdRangeValid(IReadOnlyList<Instruction> instructions, Dictionary<ulong, int> indexOfVa,
        int branchIndex, int readyIndex, int callIndex, int storeIndex, ulong cacheGlobal, int pointerSize)
    {
        var nullCheckSeen = false;
        var trapJumpSeen = false;
        for (var k = branchIndex + 1; k < readyIndex; k++)
        {
            var ins = instructions[k];
            if (k == callIndex)
            {
                if (ins.FlowControl != FlowControl.Call) return false;
                continue;
            }
            if (k == storeIndex)
            {
                if (ins.Mnemonic != Mnemonic.Mov || ins.Op0Kind != OpKind.Memory
                    || ins.Op1Kind != OpKind.Register || BlockGraph.Normalize(ins.Op1Register) != Register.RAX
                    || ins.MemorySize.GetSize() != pointerSize
                    || !TryMemoryAddress(ins, pointerSize, out var address) || address != cacheGlobal)
                    return false;
                continue;
            }
            if (ins.Mnemonic == Mnemonic.Lea && ins.Op0Kind == OpKind.Register
                && BlockGraph.Normalize(ins.Op0Register) == Register.RCX)
                continue;
            if (ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == OpKind.Register
                && BlockGraph.Normalize(ins.Op0Register) == Register.RCX)
                continue;
            if (IsZeroTestOfRax(ins))
            {
                nullCheckSeen = true;
                continue;
            }
            if (ins.FlowControl == FlowControl.ConditionalBranch && ins.Mnemonic is Mnemonic.Je or Mnemonic.Jne
                && nullCheckSeen && !trapJumpSeen
                && indexOfVa.TryGetValue(ins.NearBranchTarget, out var target)
                && (target > readyIndex || target < branchIndex))
            {
                trapJumpSeen = true;
                continue;
            }
            return false;
        }
        return nullCheckSeen && trapJumpSeen;
    }

    private static bool TryMemoryAddress(in Instruction ins, int pointerSize, out ulong address)
    {
        address = 0;
        if (ins.IsIPRelativeMemoryOperand)
        {
            address = ins.IPRelativeMemoryAddress;
            return address != 0;
        }
        if (ins.MemoryBase != Register.None || ins.MemoryIndex != Register.None) return false;
        if (pointerSize == 4)
        {
            address = ins.MemoryDisplacement32;
            return address != 0;
        }
        address = ins.MemoryDisplacement64;
        return address != 0;
    }
}
