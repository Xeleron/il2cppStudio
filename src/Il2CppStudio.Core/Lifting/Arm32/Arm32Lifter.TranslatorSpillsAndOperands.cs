using System.Globalization;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Disassembly;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Core.Lifting.Arm32;

public sealed partial class Arm32Lifter
{
    private sealed partial class Translator
    {
        private void SpillOut(EmitContext ctx, Block b)
        {
            _blockLocalSlotValues.Clear();
            var ex = _exit[b] = [];
            foreach (var (r, e) in _regs)
            {
                var preEntry = b.Successors
                    .Select(s => _entryLocals.TryGetValue(s, out var m) && m.TryGetValue(r, out var el) ? el : null)
                    .FirstOrDefault(el => el is not null);
                if (preEntry is not null)
                {
                    if (!(e is LocalExpr preLe && preLe.Local == preEntry))
                    {
                        JoinPhiHelpers.EmitPhiValue(ctx, e, preEntry.VariableType);
                        ctx.IL.Add(CilOpCodes.Stloc, preEntry);
                    }
                    ex[r] = new LocalExpr(preEntry);
                    continue;
                }
                if (!RegisterTracker.IsStorable(e) || e is ArgExpr or ConstExpr or FloatExpr or StringExpr or StackAddrPlaceholder) { ex[r] = e; continue; }
                var t = e.Type ?? (e.Kind == ValueKind.R8 ? _f.Double : e.Kind == ValueKind.R4 ? _f.Single : e.Kind == ValueKind.I8 ? _f.Int64 : e.Kind == ValueKind.Ref ? _f.Object : _f.Int32);
                var spillKey = (r, e.Kind, t.FullName ?? "");
                if (!_spill.TryGetValue(spillKey, out var l)) { l = NewLocal(t); _spill[spillKey] = l; }
                if (e is LocalExpr le && le.Local == l) { ex[r] = e; continue; }
                if (!JoinPhiHelpers.AreCompatiblePhiTypes(l.VariableType, t, e, _mem))
                {
                    ex[r] = e;
                    continue;
                }
                Expr.EmitAs(ctx, e, l.VariableType);
                ctx.IL.Add(CilOpCodes.Stloc, l);
                ex[r] = new LocalExpr(l);
            }
            _exitAnchors[b] = (ctx, ctx.IL.Count > 0 ? ctx.IL[^1] : null);
        }

        private void SpliceArm32PhiStore(EmitContext ctx, Block pred, Expr val, CilLocalVariable phiLocal)
        {
            var tempBody = new CilMethodBody();
            var tempCtx = new EmitContext(tempBody.Instructions, ctx.Module, ctx.Intrinsics)
            {
                Log = ctx.Log,
                InfoLog = ctx.InfoLog,
            };
            JoinPhiHelpers.EmitPhiValue(tempCtx, val, phiLocal.VariableType);
            tempBody.Instructions.Add(CilOpCodes.Stloc, phiLocal);
            var insList = tempBody.Instructions.ToArray();
            var anchor = _exitAnchors[pred].Anchor;
            var insertIdx = anchor is null ? 0 : -1;
            if (anchor is not null)
            {
                for (var i = 0; i < ctx.IL.Count; i++)
                    if (ReferenceEquals(ctx.IL[i], anchor)) { insertIdx = i + 1; break; }
                if (insertIdx < 0) insertIdx = ctx.IL.Count;
            }
            foreach (var ins in insList)
                ctx.IL.Insert(insertIdx++, ins);
            if (insList.Length > 0)
                _exitAnchors[pred] = (ctx, insList[^1]);
        }

        private static bool SameValue(Expr a, Expr b) => ReferenceEquals(a, b) || (a, b) switch
        {
            (LocalExpr x, LocalExpr y) => x.Local == y.Local,
            (ConstExpr x, ConstExpr y) => x.Value == y.Value && x.Kind == y.Kind,
            (FloatExpr x, FloatExpr y) => x.Value.Equals(y.Value) && x.Kind == y.Kind,
            (StringExpr x, StringExpr y) => x.Value == y.Value,
            (ArgExpr x, ArgExpr y) => x.Parameter == y.Parameter,
            (MarkerExpr x, MarkerExpr y) => x.Marker == y.Marker && x.Index == y.Index,
            (StackAddrPlaceholder x, StackAddrPlaceholder y) => x.Key == y.Key,
            (Half64Expr x, Half64Expr y) => x.IsHigh == y.IsHigh && SameValue(x.Source, y.Source),
            (DoubleToHalfExpr x, DoubleToHalfExpr y) => x.IsHigh == y.IsHigh && SameValue(x.Source, y.Source),
            _ => false,
        };

        private static List<string> ExpandVfpRegList(string listStr)
        {
            var inner = listStr.Trim().Trim('{', '}');
            var result = new List<string>();
            foreach (var part in inner.Split(','))
            {
                var tok = part.Trim();
                var dash = tok.IndexOf('-');
                if (dash > 0)
                {
                    var a = tok[..dash].Trim();
                    var b = tok[(dash + 1)..].Trim();
                    if (a.Length >= 2 && b.Length >= 2 && a[0] == b[0]
                        && int.TryParse(a[1..], out var start) && int.TryParse(b[1..], out var end)
                        && end >= start && end - start <= 32)
                    {
                        for (var k = start; k <= end; k++) result.Add($"{a[0]}{k}");
                        continue;
                    }
                }
                if (tok.Length > 0) result.Add(tok);
            }
            return result;
        }

        private Expr BuildBranchCondition(in Arm32Insn ins, string cond)
        {
            if (cond is "cbz" or "cbnz")
            {
                var rName = ins.Operands.Split(',')[0].Trim();
                var rv = ReadReg(rName);
                if (rv is MarkerExpr { Marker: MarkerKind.InitFlag }) return rv;
                return new CompareExpr(cond == "cbz" ? Condition.Eq : Condition.Ne, rv, new ConstExpr(0, rv.Kind == ValueKind.Ref ? ValueKind.Ref : ValueKind.I4));
            }
            if (_flagL is MarkerExpr { Marker: MarkerKind.InitFlag }) return _flagL;
            return Arm32Condition(_flagKind, _flagL, _flagR, cond);
        }

        private static bool IsRegisterName(string name) =>
            name.Length >= 2 && (name[0] is 'r' or 's' or 'd' or 'q')
            && name[1..].All(char.IsAsciiDigit);

        private Expr ReadOperand(in Arm32Insn ins, string text, bool preferFloat, bool isDouble = false)
        {
            text = text.Trim();
            if (text.StartsWith('#'))
            {
                var s = text.AsSpan(1).Trim();
                if (preferFloat && !s.StartsWith("0x", StringComparison.OrdinalIgnoreCase) && double.TryParse(s, NumberStyles.Float, CultureInfo.InvariantCulture, out var d))
                    return new FloatExpr(d, !isDouble);
                if (TryParseImm(text, out var imm))
                    return preferFloat ? new FloatExpr(imm, !isDouble) : new ConstExpr(imm, ValueKind.I4);
            }
            return ReadReg(text);
        }

        private Expr ReadReg(string name)
        {
            name = name.Trim();
            if (_regs.TryGetValue(name, out var e)) return e;
            return new NativeExpr(name, name.StartsWith('d') ? ValueKind.R8 : name.StartsWith('s') ? ValueKind.R4 : ValueKind.I4);
        }

        private Expr UsageValue(MetadataUsage u) => u.Kind switch
        {
            MetadataUsageKind.StringLiteral => new StringExpr(_sym.Metadata.GetStringLiteral(u.Index), _f.String),
            MetadataUsageKind.TypeInfo or MetadataUsageKind.Il2CppType => new MarkerExpr(
                u.Kind == MetadataUsageKind.TypeInfo ? MarkerKind.TypeInfo : MarkerKind.Il2CppType,
                _sym.Registration.TryGetType(u.Index, out var t) ? _sym.Names.ResolveTypeDefIndex(t) : -1, _sym.DescribeUsage(u), usage: u),
            MetadataUsageKind.FieldInfo => new MarkerExpr(MarkerKind.FieldInfo, u.Index & int.MaxValue, "field", usage: u),
            _ => new MarkerExpr(MarkerKind.MethodInfo, u.Index, _sym.DescribeUsage(u), usage: u),
        };

        private ulong PcVal(ulong insAddr) => _isThumb ? ((insAddr + 4) & ~3UL) : (insAddr + 8);

        private LocalExpr StoreI64ToI32(EmitContext ctx) { var l = NewLocal(_f.Int64); ctx.IL.Add(CilOpCodes.Stloc, l); return new LocalExpr(l); }

        private void Emit4Args(EmitContext ctx)
        {
            for (var i = 0; i < 4; i++)
            {
                if (_regs.TryGetValue($"r{i}", out var e) && !e.IsMarker) Expr.EmitAs(ctx, e, _f.Int64);
                else ctx.IL.Add(CilOpCodes.Ldc_I8, 0L);
            }
        }

        private void ClobberVolatiles()
        {
            foreach (var r in new[] { "r0", "r1", "r2", "r3", "r12", "s0", "s1", "s2", "s3", "d0", "d1" })
                _regs.Remove(r);
        }

        private static string StripConditionSuffix(string m, out string? cond)
        {
            cond = null;
            if (m.Length >= 5 && !IsNonCondMnemonic(m))
            {
                var tail = m[^2..];
                if (tail is "eq" or "ne" or "lt" or "le" or "gt" or "ge" or "hi" or "ls" or "hs" or "cs" or "lo" or "cc" or "mi" or "pl" or "vs" or "vc")
                {
                    cond = tail;
                    return m[..^2];
                }
            }
            return m;
        }

        private static string[] SplitArgs(string ops)
        {
            var result = new List<string>();
            var depth = 0;
            var start = 0;
            for (var i = 0; i < ops.Length; i++)
            {
                if (ops[i] is '[' or '{') depth++;
                else if (ops[i] is ']' or '}') depth--;
                else if (ops[i] == ',' && depth == 0) { result.Add(ops[start..i].Trim()); start = i + 1; }
            }
            if (start < ops.Length) result.Add(ops[start..].Trim());
            return [.. result];
        }

        private static void ParseMem(string memStr, out string baseReg, out string? indexReg, out long disp)
        {
            baseReg = "r0"; indexReg = null; disp = 0;
            var l = memStr.IndexOf('[');
            var r = memStr.IndexOf(']');
            if (l < 0 || r <= l) return;
            var inner = memStr[(l + 1)..r].Split(',');
            baseReg = inner[0].Trim();
            if (inner.Length >= 2)
            {
                var p1 = inner[1].Trim();
                if (TryParseImm(p1, out var imm)) disp = imm;
                else indexReg = p1;
            }
        }

        private static bool TryParseImm(string text, out long val)
        {
            val = 0;
            var s = text.AsSpan().Trim();
            if (s.StartsWith("#")) s = s[1..].Trim();
            var neg = s.StartsWith("-");
            if (neg) s = s[1..];
            var ok = s.StartsWith("0x", StringComparison.OrdinalIgnoreCase)
                ? long.TryParse(s[2..], NumberStyles.HexNumber, CultureInfo.InvariantCulture, out val)
                : long.TryParse(s, NumberStyles.Integer, CultureInfo.InvariantCulture, out val);
            if (ok && neg) val = -val;
            return ok;
        }

    }
}
