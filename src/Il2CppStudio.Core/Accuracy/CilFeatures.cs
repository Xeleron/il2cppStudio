using System.Globalization;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;

namespace Il2CppStudio.Core.Accuracy;

/// <summary>
/// Opcode normalization and per-method structural features used by the differential scorer.
/// Two sequence views exist on purpose: <see cref="OpcodeSequence"/> is opcode-shape only (operands
/// ignored) and is reported as a labelled component, never as accuracy by itself;
/// <see cref="OperandSequence"/> additionally carries normalized operand tokens (call/field targets,
/// constants, string literals, branch targets, type operands, argument indices) and is what the
/// headline score is built from. Local-variable indices are deliberately not tokenized: local slot
/// allocation is an encoding choice, so swapping two locals is invisible to the operand sequence.
/// </summary>
public static class CilFeatures
{
    /// <summary>Full name of the helper type whose calls mark un-reconstructed native residue in lifted IL.</summary>
    public const string IntrinsicTypeFullName = "Il2CppStudio.Native.NativeIntrinsics";

    /// <summary>Method names on <see cref="IntrinsicTypeFullName"/> that count as native-intrinsic residue.</summary>
    public static IReadOnlySet<string> IntrinsicMethodNames { get; } =
        new HashSet<string>(StringComparer.Ordinal) { "Asm", "Stmt", "CallNative", "Reinterpret", "AsRef", "AsPointer" };

    /// <summary>
    /// Collapses encoding variants that carry no semantic difference (short forms, macro forms, constant
    /// immediates) so the comparison measures what the code does, not how the compiler encoded it.
    /// Constant <i>values</i> are not part of this shape view; they are in <see cref="OperandSequence"/>.
    /// </summary>
    public static string Normalize(CilOpCode op) => op.Code switch
    {
        CilCode.Ldloc_0 or CilCode.Ldloc_1 or CilCode.Ldloc_2 or CilCode.Ldloc_3 or CilCode.Ldloc_S => "ldloc",
        CilCode.Stloc_0 or CilCode.Stloc_1 or CilCode.Stloc_2 or CilCode.Stloc_3 or CilCode.Stloc_S => "stloc",
        CilCode.Ldarg_0 or CilCode.Ldarg_1 or CilCode.Ldarg_2 or CilCode.Ldarg_3 or CilCode.Ldarg_S => "ldarg",
        CilCode.Ldloca_S => "ldloca",
        CilCode.Ldarga_S => "ldarga",
        CilCode.Starg_S => "starg",
        CilCode.Ldc_I4_M1 or CilCode.Ldc_I4_0 or CilCode.Ldc_I4_1 or CilCode.Ldc_I4_2 or CilCode.Ldc_I4_3 or CilCode.Ldc_I4_4
            or CilCode.Ldc_I4_5 or CilCode.Ldc_I4_6 or CilCode.Ldc_I4_7 or CilCode.Ldc_I4_8 or CilCode.Ldc_I4_S => "ldc.i4",
        CilCode.Br_S => "br",
        CilCode.Brtrue_S => "brtrue",
        CilCode.Brfalse_S => "brfalse",
        CilCode.Beq_S => "beq", CilCode.Bne_Un_S => "bne.un",
        CilCode.Bge_S => "bge", CilCode.Bge_Un_S => "bge.un", CilCode.Bgt_S => "bgt", CilCode.Bgt_Un_S => "bgt.un",
        CilCode.Ble_S => "ble", CilCode.Ble_Un_S => "ble.un", CilCode.Blt_S => "blt", CilCode.Blt_Un_S => "blt.un",
        CilCode.Leave_S => "leave",
        _ => op.Mnemonic,
    };

    /// <summary>Opcodes that are pure encoding noise in compiler output (debug nops) and are excluded.</summary>
    public static bool IsNoise(CilOpCode op) => op.Code is CilCode.Nop or CilCode.Volatile or CilCode.Readonly;

    public static List<CilInstruction> Significant(CilMethodBody body) =>
        [.. body.Instructions.Where(i => !IsNoise(i.OpCode))];

    /// <summary>Opcode-shape sequence: normalized mnemonics only, operands ignored.</summary>
    public static string[] OpcodeSequence(IReadOnlyList<CilInstruction> ins) => [.. ins.Select(i => Normalize(i.OpCode))];

    /// <summary>
    /// Operand-aware sequence: normalized mnemonic plus a normalized operand token per instruction.
    /// Member operands are identified by declaring-type full name, member name, generic arity and
    /// signature type full names (plus generic type arguments for instantiations); constants and string
    /// literals by exact value; branch operands by their target's offset in significant instructions
    /// relative to the branch, so a retargeted branch changes the token even when the shape is unchanged.
    /// </summary>
    public static string[] OperandSequence(CilMethodBody body, IReadOnlyList<CilInstruction> ins)
    {
        var indexByOffset = SignificantIndexByOffset(body, ins);
        var tokens = new string[ins.Count];
        for (var i = 0; i < ins.Count; i++) tokens[i] = OperandToken(body, ins, ins[i], i, indexByOffset);
        return tokens;
    }

    private static Dictionary<int, int> SignificantIndexByOffset(CilMethodBody body, IReadOnlyList<CilInstruction> ins)
    {
        // Branch targets that land on removed noise instructions (nop) map to the next significant instruction.
        var byOffset = new Dictionary<int, int>();
        var next = 0;
        foreach (var raw in body.Instructions)
        {
            byOffset.TryAdd(raw.Offset, Math.Min(next, Math.Max(ins.Count - 1, 0)));
            if (!IsNoise(raw.OpCode)) next++;
        }
        return byOffset;
    }

    /// <summary>Significant-instruction index a label points at, by instruction identity when the label
    /// carries one (in-memory bodies may not have offsets assigned yet), else by byte offset.</summary>
    private static int TargetIndex(ICilLabel? label, IReadOnlyList<CilInstruction> ins, Dictionary<int, int> indexByOffset)
    {
        if (label is CilInstructionLabel { Instruction: { } target })
        {
            for (var i = 0; i < ins.Count; i++) if (ReferenceEquals(ins[i], target)) return i;
        }
        return label is not null && indexByOffset.TryGetValue(label.Offset, out var t) ? t : -1;
    }

    private static string OperandToken(CilMethodBody body, IReadOnlyList<CilInstruction> all, CilInstruction ins, int index, Dictionary<int, int> indexByOffset)
    {
        var op = Normalize(ins.OpCode);
        string Branch(ICilLabel label) =>
            TargetIndex(label, all, indexByOffset) is var t and >= 0 ? (t - index).ToString(CultureInfo.InvariantCulture) : "?";
        return ins.OpCode.Code switch
        {
            CilCode.Ldc_I4_M1 => "ldc.i4=-1",
            >= CilCode.Ldc_I4_0 and <= CilCode.Ldc_I4_8 => $"ldc.i4={(int)ins.OpCode.Code - (int)CilCode.Ldc_I4_0}",
            CilCode.Ldarg_0 or CilCode.Ldarg_1 or CilCode.Ldarg_2 or CilCode.Ldarg_3 =>
                $"ldarg#{(int)ins.OpCode.Code - (int)CilCode.Ldarg_0}",
            _ => ins.Operand switch
            {
                null => op,
                string s => $"{op}[{s.Length}]{s}",
                ICilLabel label => $"{op}->{Branch(label)}",
                IList<ICilLabel> labels => $"{op}->[{string.Join(",", labels.Select(Branch))}]",
                MethodSpecification spec => $"{op} {MethodToken(spec.Method)}<{string.Join(",", spec.Signature?.TypeArguments.Select(t => t.FullName) ?? [])}>",
                IMethodDescriptor method => $"{op} {MethodToken(method)}",
                IFieldDescriptor field => $"{op} {field.DeclaringType?.FullName}::{field.Name}:{field.Signature?.FieldType.FullName}",
                TypeSpecification typeSpec => $"{op} {typeSpec.Signature?.FullName}",
                ITypeDefOrRef type => $"{op} {type.FullName}",
                CilLocalVariable => $"{op} local",
                ParameterDefinition parameter => $"{op}#{ArgumentIndex(body, parameter)}",
                float f => $"{op}={BitConverter.SingleToInt32Bits(f):X8}",
                double d => $"{op}={BitConverter.DoubleToInt64Bits(d):X16}",
                IConvertible c => $"{op}={c.ToString(CultureInfo.InvariantCulture)}",
                var other => $"{op} {other}",
            },
        };
    }

    private static int ArgumentIndex(CilMethodBody body, ParameterDefinition parameter) =>
        // ParameterDefinition.Sequence is 1-based over declared parameters; the ldarg index additionally
        // counts `this` at 0 for instance methods, matching the macro forms (ldarg.0, ldarg.1, ...).
        body.Owner is { IsStatic: true } ? parameter.Sequence - 1 : parameter.Sequence;

    private static string MethodToken(IMethodDescriptor? method)
    {
        if (method is null) return "?";
        var sig = method.Signature;
        var arity = sig?.GenericParameterCount ?? 0;
        var name = arity > 0 ? $"{method.Name}`{arity}" : method.Name.ToString();
        return $"{method.DeclaringType?.FullName}::{name}({string.Join(",", sig?.ParameterTypes.Select(p => p.FullName) ?? [])}):{sig?.ReturnType.FullName}";
    }

    /// <summary>
    /// True when the instruction calls a native-intrinsic helper. The declaring type is matched by full
    /// name (<see cref="IntrinsicTypeFullName"/>) whenever a namespace-qualified name is available; only
    /// when the reference carries no namespace at all does an exact type-name match
    /// (<c>NativeIntrinsics</c>) count, so a same-named type in another namespace is not residue.
    /// </summary>
    public static bool IsIntrinsicCall(CilInstruction ins)
    {
        var method = ins.Operand switch
        {
            MethodSpecification spec => spec.Method,
            IMethodDescriptor descriptor => descriptor,
            _ => null,
        };
        if (method is null || method.Name is not { } methodName || !IntrinsicMethodNames.Contains(methodName)) return false;
        var declaring = method.DeclaringType;
        if (declaring is null) return false;
        return string.IsNullOrEmpty(declaring.Namespace)
            ? declaring.Name == "NativeIntrinsics"
            : declaring.FullName == IntrinsicTypeFullName;
    }

    /// <summary>Per-kind native-intrinsic call counts in a body (only kinds that occur).</summary>
    public static Dictionary<string, int> IntrinsicCounts(IReadOnlyList<CilInstruction> ins)
    {
        var counts = new Dictionary<string, int>(StringComparer.Ordinal);
        foreach (var i in ins)
        {
            if (!IsIntrinsicCall(i)) continue;
            var name = (i.Operand switch
            {
                MethodSpecification spec => spec.Method?.Name,
                IMethodDescriptor descriptor => descriptor.Name,
                _ => null,
            })?.ToString() ?? "?";
            counts[name] = counts.GetValueOrDefault(name) + 1;
        }
        return counts;
    }

    public static int IntrinsicCount(IReadOnlyList<CilInstruction> ins) => IntrinsicCounts(ins).Values.Sum();

    /// <summary>
    /// Typed gap body: <c>ldstr "gap: …"; call NativeIntrinsics.Stmt; &lt;typed default&gt;; ret</c>
    /// (the placeholder for a body that was not reconstructed). The legacy
    /// <c>ldnull; throw</c> shape is recognised separately by callers censusing old DLLs.
    /// </summary>
    public static bool IsGapBody(IReadOnlyList<CilInstruction> ins) =>
        ins.Count >= 3
        && ins[0].OpCode.Code == CilCode.Ldstr
        && ins[0].Operand is string text
        && text.StartsWith("gap:", StringComparison.Ordinal)
        && IsIntrinsicCall(ins[1])
        && ins[^1].OpCode.Code == CilCode.Ret;

    /// <summary>
    /// Trivial fallback bodies that count as "not lifted" when they differ from the ground truth:
    /// typed gap bodies (<see cref="IsGapBody"/>), empty, bare <c>ret</c>, <c>ldnull; throw</c>,
    /// <c>throw new …</c> (with a literal/null argument),
    /// <c>return default</c> shapes (<c>ldnull</c>/zero constant then <c>ret</c>, or an
    /// <c>initobj</c> default-struct temp), and a lone <c>throw</c>/<c>rethrow</c>. The caller must not
    /// apply this when the lifted body is token-identical to the ground truth: a genuinely trivial
    /// ground-truth method lifted trivially is lifted, not a placeholder.
    /// </summary>
    public static bool IsPlaceholderBody(IReadOnlyList<CilInstruction> ins)
    {
        if (IsGapBody(ins)) return true;
        CilCode Code(int i) => ins[i].OpCode.Code;
        bool IsZeroConstant(int i) => Code(i) switch
        {
            CilCode.Ldc_I4_0 => true,
            CilCode.Ldc_I4_S or CilCode.Ldc_I4 => Convert.ToInt64(ins[i].Operand, CultureInfo.InvariantCulture) == 0,
            CilCode.Ldc_I8 => Convert.ToInt64(ins[i].Operand, CultureInfo.InvariantCulture) == 0,
            CilCode.Ldc_R4 => ins[i].Operand is float f && f == 0f,
            CilCode.Ldc_R8 => ins[i].Operand is double d && d == 0d,
            _ => false,
        };
        return ins.Count switch
        {
            0 => true,
            1 => Code(0) is CilCode.Ret or CilCode.Throw or CilCode.Rethrow,
            2 => (Code(0) is CilCode.Ldnull && Code(1) is CilCode.Throw or CilCode.Ret)
                 || (IsZeroConstant(0) && Code(1) == CilCode.Ret)
                 || (Code(0) == CilCode.Newobj && Code(1) == CilCode.Throw),
            3 => (Code(0) is CilCode.Ldstr or CilCode.Ldnull && Code(1) == CilCode.Newobj && Code(2) == CilCode.Throw)
                 || (Code(0) is CilCode.Ldloca or CilCode.Ldloca_S && Code(1) == CilCode.Initobj && Code(2) == CilCode.Ret),
            4 => Code(0) is CilCode.Ldloca or CilCode.Ldloca_S && Code(1) == CilCode.Initobj
                 && Code(2) is CilCode.Ldloc or CilCode.Ldloc_0 or CilCode.Ldloc_1 or CilCode.Ldloc_2 or CilCode.Ldloc_3 or CilCode.Ldloc_S
                 && Code(3) == CilCode.Ret,
            _ => false,
        };
    }

    /// <summary>Net stack effect (pushes − pops) of each instruction.</summary>
    public static int[] StackDeltas(CilMethodBody body, IReadOnlyList<CilInstruction> ins) =>
        [.. ins.Select(i => i.GetStackPushCount() - i.GetStackPopCount(body))];

    public static int MaxStack(CilMethodBody body, IReadOnlyList<CilInstruction> ins)
    {
        int depth = 0, max = 0;
        foreach (var i in ins)
        {
            depth = Math.Max(0, depth - i.GetStackPopCount(body)) + i.GetStackPushCount();
            max = Math.Max(max, depth);
            if (i.OpCode.FlowControl is CilFlowControl.Branch or CilFlowControl.Return or CilFlowControl.Throw) depth = 0;
        }
        return max;
    }

    /// <summary>Basic-block level control-flow summary of a CIL body, exception handlers included.</summary>
    public sealed record CfgShape(int Blocks, int Edges, int ConditionalBranches, int BackEdges, int Exits, int Switches,
        int[] OutDegrees, int ExceptionHandlers = 0);

    public static CfgShape Cfg(CilMethodBody body)
    {
        var ins = Significant(body);
        if (ins.Count == 0) return new(0, 0, 0, 0, 0, 0, [], body.ExceptionHandlers.Count);
        var byOffset = SignificantIndexByOffset(body, ins);

        int Target(object? operand) => operand is ICilLabel l ? TargetIndex(l, ins, byOffset) : -1;

        var leaders = new SortedSet<int> { 0 };
        for (var i = 0; i < ins.Count; i++)
        {
            var fc = ins[i].OpCode.FlowControl;
            if (fc is CilFlowControl.ConditionalBranch or CilFlowControl.Branch)
            {
                if (ins[i].Operand is IList<ICilLabel> labels) foreach (var l in labels) { var t = Target(l); if (t >= 0) leaders.Add(t); }
                else if (Target(ins[i].Operand) is var t and >= 0) leaders.Add(t);
                if (i + 1 < ins.Count) leaders.Add(i + 1);
            }
            else if (fc is CilFlowControl.Return or CilFlowControl.Throw && i + 1 < ins.Count) leaders.Add(i + 1);
        }
        // Exception-handler regions are control flow too: try/handler/filter starts begin blocks, so a
        // body that drops its handlers cannot shape-match one that keeps them.
        foreach (var h in body.ExceptionHandlers)
            foreach (var label in new[] { h.TryStart, h.HandlerStart, h.FilterStart })
                if (Target(label) is var t and >= 0) leaders.Add(t);

        var starts = leaders.ToList();
        int BlockOf(int instr) { var b = starts.BinarySearch(instr); return b >= 0 ? b : ~b - 1; }
        int edges = 0, cond = 0, back = 0, exits = 0, switches = 0;
        var outDeg = new int[starts.Count];
        for (var b = 0; b < starts.Count; b++)
        {
            var end = b + 1 < starts.Count ? starts[b + 1] : ins.Count;
            var last = ins[end - 1];
            var succ = new HashSet<int>();
            switch (last.OpCode.FlowControl)
            {
                case CilFlowControl.ConditionalBranch:
                    if (last.Operand is IList<ICilLabel> labels) { switches++; foreach (var l in labels) if (Target(l) is var t and >= 0) succ.Add(BlockOf(t)); }
                    else { cond++; if (Target(last.Operand) is var t and >= 0) succ.Add(BlockOf(t)); }
                    if (end < ins.Count) succ.Add(b + 1);
                    break;
                case CilFlowControl.Branch:
                    if (Target(last.Operand) is var u and >= 0) succ.Add(BlockOf(u));
                    break;
                case CilFlowControl.Return or CilFlowControl.Throw:
                    exits++;
                    break;
                default:
                    if (end < ins.Count) succ.Add(b + 1);
                    break;
            }
            edges += succ.Count;
            back += succ.Count(s => s <= b);
            outDeg[b] = succ.Count;
        }
        return new(starts.Count, edges, cond, back, exits, switches, outDeg, body.ExceptionHandlers.Count);
    }

    /// <summary>Sequences longer than this are compared on their first <see cref="LcsCap"/> elements only.</summary>
    public const int LcsCap = 4000;

    /// <summary>True when <see cref="LcsSimilarity{T}"/> would truncate either sequence.</summary>
    public static bool LcsTruncated<T>(IReadOnlyList<T> a, IReadOnlyList<T> b) => a.Count > LcsCap || b.Count > LcsCap;

    /// <summary>
    /// Sørensen–Dice similarity over the longest common subsequence: 2·LCS / (|a| + |b|).
    /// The LCS itself is computed over at most the first <see cref="LcsCap"/> elements of each sequence
    /// (O(n·m) time), but the denominator always uses the full lengths: unexamined tails therefore
    /// lower the score instead of being silently ignored, so a truncated comparison is a lower bound
    /// and can never report a perfect match. See <see cref="LcsTruncated{T}"/>.
    /// </summary>
    public static double LcsSimilarity<T>(IReadOnlyList<T> a, IReadOnlyList<T> b) where T : IEquatable<T>
    {
        if (a.Count == 0 && b.Count == 0) return 1;
        if (a.Count == 0 || b.Count == 0) return 0;
        var n = Math.Min(a.Count, LcsCap);
        var m = Math.Min(b.Count, LcsCap);
        var prev = new int[m + 1];
        var cur = new int[m + 1];
        for (var i = 1; i <= n; i++)
        {
            for (var j = 1; j <= m; j++)
                cur[j] = a[i - 1].Equals(b[j - 1]) ? prev[j - 1] + 1 : Math.Max(prev[j], cur[j - 1]);
            (prev, cur) = (cur, prev);
        }
        return 2.0 * prev[m] / (a.Count + b.Count);
    }

    /// <summary>1 − |a−b| / max(a, b), with 1 for two zeros.</summary>
    public static double Ratio(int a, int b) => a == b ? 1 : 1 - (double)Math.Abs(a - b) / Math.Max(Math.Abs(a), Math.Abs(b));

    public static double CfgSimilarity(CfgShape a, CfgShape b)
    {
        // Components that are zero on both sides carry no evidence and are excluded rather than
        // counted as perfect matches (a straight-line body must not earn free loop/switch/handler credit).
        var parts = new List<double>();
        void Add(int x, int y) { if (x != 0 || y != 0) parts.Add(Ratio(x, y)); }
        Add(a.Blocks, b.Blocks); Add(a.Edges, b.Edges); Add(a.ConditionalBranches, b.ConditionalBranches);
        Add(a.BackEdges, b.BackEdges); Add(a.Exits, b.Exits); Add(a.Switches, b.Switches);
        Add(a.ExceptionHandlers, b.ExceptionHandlers);
        if (a.OutDegrees.Length > 0 || b.OutDegrees.Length > 0)
            parts.Add(LcsSimilarity(a.OutDegrees.Order().ToArray(), b.OutDegrees.Order().ToArray()));
        return parts.Count == 0 ? 1 : parts.Average();
    }

    /// <summary>
    /// Stable cross-assembly method key: declaring type full name, name, generic arity, parameter type
    /// names and return type name. Return type and arity are part of the key so overloads that differ
    /// only there do not collide.
    /// </summary>
    public static string MethodKey(MethodDefinition m)
    {
        var arity = m.GenericParameters.Count;
        var name = arity > 0 ? $"{m.Name}`{arity}" : m.Name.ToString();
        return $"{m.DeclaringType?.FullName}::{name}({string.Join(",", m.Signature?.ParameterTypes.Select(p => p.FullName) ?? [])}):{m.Signature?.ReturnType.FullName}";
    }
}
