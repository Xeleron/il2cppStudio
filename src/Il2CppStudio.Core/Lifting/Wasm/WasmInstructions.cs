using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Registration;
using WasmDisassembler;

namespace Il2CppStudio.Core.Lifting.Wasm;

internal sealed partial class WasmMethodEmit
{
    private bool IsInitHelper(uint functionIndex)
    {
        if (owner is null) return false;
        if (owner.IsClassInitHelper(functionIndex)) return true;
        if (owner.Image.TryGetImportName(functionIndex, out _, out var name)
            && name.Contains("initialize", StringComparison.OrdinalIgnoreCase))
            return true;
        if (owner.SymbolsFor(functionIndex).Count == 0
            && owner.Image.TryGetFunctionType(functionIndex, out var ft)
            && ft.ParameterCount == 1 && ft.Parameters[0] == TI32 && ft.ResultCount == 0)
            return true;
        return false;
    }

    private void EmitValueInstruction(WasmInstruction ins)
    {
        switch (ins.Mnemonic)
        {
            case WasmMnemonic.Drop:
                _ = Pop();
                return;
            case WasmMnemonic.Select:
            case WasmMnemonic.SelectT:
                EmitSelect();
                return;
            case WasmMnemonic.LocalGet:
                Push(ReadLocal(OpInt(ins)));
                return;
            case WasmMnemonic.LocalSet:
                WriteLocal(OpInt(ins), Pop());
                return;
            case WasmMnemonic.LocalTee:
            {
                var v = Pop();
                WriteLocal(OpInt(ins), v);
                Push(ReadLocal(OpInt(ins)));
                return;
            }
            case WasmMnemonic.GlobalGet:
            {
                var gi = (uint)OpUlong(ins);
                if (gi == (uint)_spGlobal) { Push(new FrameAddrExpr(_frameSize), TI32); return; }
                if (owner is null) { Push(new ConstExpr(0, ValueKind.I4), TI32); return; }
                Push(new ConstExpr(owner.Image.TryGetGlobal(gi, out var g) ? g.Init : 0, TI64 == (owner.Image.TryGetGlobal(gi, out var g2) ? g2.ValueType : TI32) ? ValueKind.I8 : ValueKind.I4),
                    owner.Image.TryGetGlobal(gi, out var g3) ? g3.ValueType : TI32);
                return;
            }
            case WasmMnemonic.GlobalSet:
                _ = Pop();   // global 0 stack pointer restore on exit
                return;
            case WasmMnemonic.MemorySize:
                Push(new ConstExpr(0x100, ValueKind.I4), TI32);
                return;
            case WasmMnemonic.MemoryGrow:
                _ = Pop();
                Push(new ConstExpr(-1, ValueKind.I4), TI32);
                return;

            case WasmMnemonic.I32Const:
                Push(new ConstExpr(unchecked((int)OpLong(ins)), ValueKind.I4), TI32);
                return;
            case WasmMnemonic.I64Const:
                Push(new ConstExpr(OpLong(ins), ValueKind.I8), TI64);
                return;
            case WasmMnemonic.F32Const:
                Push(new FloatExpr(Convert.ToSingle(ins.Operands[0]), single: true), TF32);
                return;
            case WasmMnemonic.F64Const:
                Push(new FloatExpr(Convert.ToDouble(ins.Operands[0]), single: false), TF64);
                return;

            // Loads
            case WasmMnemonic.I32Load: EmitLoad(ins, TI32, 4, signed: true); return;
            case WasmMnemonic.I64Load: EmitLoad(ins, TI64, 8, signed: true); return;
            case WasmMnemonic.F32Load: EmitLoad(ins, TF32, 4, signed: true); return;
            case WasmMnemonic.F64Load: EmitLoad(ins, TF64, 8, signed: true); return;
            case WasmMnemonic.I32Load8_S: EmitLoad(ins, TI32, 1, signed: true); return;
            case WasmMnemonic.I32Load8_U: EmitLoad(ins, TI32, 1, signed: false); return;
            case WasmMnemonic.I32Load16_S: EmitLoad(ins, TI32, 2, signed: true); return;
            case WasmMnemonic.I32Load16_U: EmitLoad(ins, TI32, 2, signed: false); return;
            case WasmMnemonic.I64Load8_S: EmitLoad(ins, TI64, 1, signed: true); return;
            case WasmMnemonic.I64Load8_U: EmitLoad(ins, TI64, 1, signed: false); return;
            case WasmMnemonic.I64Load16_S: EmitLoad(ins, TI64, 2, signed: true); return;
            case WasmMnemonic.I64Load16_U: EmitLoad(ins, TI64, 2, signed: false); return;
            case WasmMnemonic.I64Load32_S: EmitLoad(ins, TI64, 4, signed: true); return;
            case WasmMnemonic.I64Load32_U: EmitLoad(ins, TI64, 4, signed: false); return;

            // Stores
            case WasmMnemonic.I32Store or WasmMnemonic.F32Store or WasmMnemonic.I64Store32: EmitStore(ins, 4); return;
            case WasmMnemonic.I64Store or WasmMnemonic.F64Store: EmitStore(ins, 8); return;
            case WasmMnemonic.I32Store8 or WasmMnemonic.I64Store8: EmitStore(ins, 1); return;
            case WasmMnemonic.I32Store16 or WasmMnemonic.I64Store16: EmitStore(ins, 2); return;

            // Comparisons
            case WasmMnemonic.I32Eqz: Push(new CompareExpr(Condition.Eq, Pop().Expr, new ConstExpr(0, ValueKind.I4)), TI32); return;
            case WasmMnemonic.I64Eqz: Push(new CompareExpr(Condition.Eq, Pop().Expr, new ConstExpr(0, ValueKind.I8)), TI32); return;
            case WasmMnemonic.I32Eq or WasmMnemonic.I64Eq or WasmMnemonic.F32Eq or WasmMnemonic.F64Eq: EmitCompare(Condition.Eq); return;
            case WasmMnemonic.I32Ne or WasmMnemonic.I64Ne or WasmMnemonic.F32Ne or WasmMnemonic.F64Ne: EmitCompare(Condition.Ne); return;
            case WasmMnemonic.I32Lt_S or WasmMnemonic.I64Lt_S or WasmMnemonic.F32Lt or WasmMnemonic.F64Lt: EmitCompare(Condition.Lt); return;
            case WasmMnemonic.I32Lt_U or WasmMnemonic.I64Lt_U: EmitCompare(Condition.LtUn); return;
            case WasmMnemonic.I32Gt_S or WasmMnemonic.I64Gt_S or WasmMnemonic.F32Gt or WasmMnemonic.F64Gt: EmitCompare(Condition.Gt); return;
            case WasmMnemonic.I32Gt_U or WasmMnemonic.I64Gt_U: EmitCompare(Condition.GtUn); return;
            case WasmMnemonic.I32Le_S or WasmMnemonic.I64Le_S or WasmMnemonic.F32Le or WasmMnemonic.F64Le: EmitCompare(Condition.Le); return;
            case WasmMnemonic.I32Le_U or WasmMnemonic.I64Le_U: EmitCompare(Condition.LeUn); return;
            case WasmMnemonic.I32Ge_S or WasmMnemonic.I64Ge_S or WasmMnemonic.F32Ge or WasmMnemonic.F64Ge: EmitCompare(Condition.Ge); return;
            case WasmMnemonic.I32Ge_U or WasmMnemonic.I64Ge_U: EmitCompare(Condition.GeUn); return;

            // Integer binary
            case WasmMnemonic.I32Add: EmitI32Add(); return;
            case WasmMnemonic.I32Sub: EmitI32Sub(); return;
            case WasmMnemonic.I32Mul: EmitBinary(CilOpCodes.Mul, TI32); return;
            case WasmMnemonic.I32Div_S: EmitBinary(CilOpCodes.Div, TI32); return;
            case WasmMnemonic.I32Div_U: EmitBinary(CilOpCodes.Div_Un, TI32); return;
            case WasmMnemonic.I32Rem_S: EmitBinary(CilOpCodes.Rem, TI32); return;
            case WasmMnemonic.I32Rem_U: EmitBinary(CilOpCodes.Rem_Un, TI32); return;
            case WasmMnemonic.I32And:
            {
                var r = Pop();
                var l = Pop();
                if (l.Expr is FramePairExpr { HalfSize: 1 } fp && r.Expr is ConstExpr { Value: 0xFF })
                {
                    Push(fp.Low, WasmOf(fp.Low.Kind));
                    return;
                }
                Push(new BinaryExpr(CilOpCodes.And, As(l, ValueKind.I4), As(r, ValueKind.I4), ValueKind.I4), TI32);
                return;
            }
            case WasmMnemonic.I32Or: EmitBinary(CilOpCodes.Or, TI32); return;
            case WasmMnemonic.I32Xor: EmitBinary(CilOpCodes.Xor, TI32); return;
            case WasmMnemonic.I32Shl: EmitBinary(CilOpCodes.Shl, TI32); return;
            case WasmMnemonic.I32Shr_S:
            {
                var r = Pop();
                var l = Pop();
                if (l.Expr is FramePairExpr { HalfSize: 1 } fp && r.Expr is ConstExpr { Value: 8 })
                {
                    Push(fp.High, WasmOf(fp.High.Kind));
                    return;
                }
                Push(new BinaryExpr(CilOpCodes.Shr, As(l, ValueKind.I4), As(r, ValueKind.I4), ValueKind.I4), TI32);
                return;
            }
            case WasmMnemonic.I32Shr_U:
            {
                var r = Pop();
                var l = Pop();
                if (l.Expr is FramePairExpr { HalfSize: 1 } fp && r.Expr is ConstExpr { Value: 8 })
                {
                    Push(fp.High, WasmOf(fp.High.Kind));
                    return;
                }
                Push(new BinaryExpr(CilOpCodes.Shr_Un, As(l, ValueKind.I4), As(r, ValueKind.I4), ValueKind.I4), TI32);
                return;
            }
            case WasmMnemonic.I32Clz or WasmMnemonic.I32Ctz or WasmMnemonic.I32PopCnt:
                EmitBitCount(ins.Mnemonic);
                return;
            case WasmMnemonic.I32Rotl: EmitRotate(is64: false, left: true); return;
            case WasmMnemonic.I32Rotr: EmitRotate(is64: false, left: false); return;

            case WasmMnemonic.I64Add: EmitBinary(CilOpCodes.Add, TI64); return;
            case WasmMnemonic.I64Sub: EmitBinary(CilOpCodes.Sub, TI64); return;
            case WasmMnemonic.I64Mul: EmitBinary(CilOpCodes.Mul, TI64); return;
            case WasmMnemonic.I64Div_S: EmitBinary(CilOpCodes.Div, TI64); return;
            case WasmMnemonic.I64Div_U: EmitBinary(CilOpCodes.Div_Un, TI64); return;
            case WasmMnemonic.I64Rem_S: EmitBinary(CilOpCodes.Rem, TI64); return;
            case WasmMnemonic.I64Rem_U: EmitBinary(CilOpCodes.Rem_Un, TI64); return;
            case WasmMnemonic.I64And: EmitBinary(CilOpCodes.And, TI64); return;
            case WasmMnemonic.I64Or: EmitBinary(CilOpCodes.Or, TI64); return;
            case WasmMnemonic.I64Xor: EmitBinary(CilOpCodes.Xor, TI64); return;
            case WasmMnemonic.I64Shl: EmitBinary(CilOpCodes.Shl, TI64); return;
            case WasmMnemonic.I64Shr_S:
            {
                var r = Pop();
                var l = Pop();
                if (l.Expr is FramePairExpr { HalfSize: 4 } fp && r.Expr is ConstExpr { Value: 32 })
                {
                    Push(new ConvExpr(fp.High, _f.Int64), TI64);
                    return;
                }
                Push(new BinaryExpr(CilOpCodes.Shr, As(l, ValueKind.I8), As(r, ValueKind.I8), ValueKind.I8), TI64);
                return;
            }
            case WasmMnemonic.I64Shr_U:
            {
                var r = Pop();
                var l = Pop();
                if (l.Expr is FramePairExpr { HalfSize: 4 } fp && r.Expr is ConstExpr { Value: 32 })
                {
                    Push(new ConvExpr(fp.High, _f.Int64), TI64);
                    return;
                }
                Push(new BinaryExpr(CilOpCodes.Shr_Un, As(l, ValueKind.I8), As(r, ValueKind.I8), ValueKind.I8), TI64);
                return;
            }
            case WasmMnemonic.I64Clz or WasmMnemonic.I64Ctz or WasmMnemonic.I64PopCnt:
                EmitBitCount(ins.Mnemonic);
                return;
            case WasmMnemonic.I64Rotl: EmitRotate(is64: true, left: true); return;
            case WasmMnemonic.I64Rotr: EmitRotate(is64: true, left: false); return;

            // Float unary & binary
            case WasmMnemonic.F32Add: EmitBinary(CilOpCodes.Add, TF32); return;
            case WasmMnemonic.F32Sub: EmitBinary(CilOpCodes.Sub, TF32); return;
            case WasmMnemonic.F32Mul: EmitBinary(CilOpCodes.Mul, TF32); return;
            case WasmMnemonic.F32Div: EmitBinary(CilOpCodes.Div, TF32); return;
            case WasmMnemonic.F32Neg: Push(new UnaryExpr(CilOpCodes.Neg, As(Pop(), ValueKind.R4)), TF32); return;
            case WasmMnemonic.F32Abs: EmitMath1("Abs", TF32); return;
            case WasmMnemonic.F32Sqrt: EmitMath1("Sqrt", TF32); return;
            case WasmMnemonic.F32Ceil: EmitMath1("Ceiling", TF32); return;
            case WasmMnemonic.F32Floor: EmitMath1("Floor", TF32); return;
            case WasmMnemonic.F32Trunc: EmitMath1("Truncate", TF32); return;
            case WasmMnemonic.F32Nearest: EmitMath1("Round", TF32); return;
            case WasmMnemonic.F32Min: EmitMath2("Min", TF32); return;
            case WasmMnemonic.F32Max: EmitMath2("Max", TF32); return;
            case WasmMnemonic.F32Copysign: EmitCopySign(TF32); return;

            case WasmMnemonic.F64Add: EmitBinary(CilOpCodes.Add, TF64); return;
            case WasmMnemonic.F64Sub: EmitBinary(CilOpCodes.Sub, TF64); return;
            case WasmMnemonic.F64Mul: EmitBinary(CilOpCodes.Mul, TF64); return;
            case WasmMnemonic.F64Div: EmitBinary(CilOpCodes.Div, TF64); return;
            case WasmMnemonic.F64Neg: Push(new UnaryExpr(CilOpCodes.Neg, As(Pop(), ValueKind.R8)), TF64); return;
            case WasmMnemonic.F64Abs: EmitMath1("Abs", TF64); return;
            case WasmMnemonic.F64Sqrt: EmitMath1("Sqrt", TF64); return;
            case WasmMnemonic.F64Ceil: EmitMath1("Ceiling", TF64); return;
            case WasmMnemonic.F64Floor: EmitMath1("Floor", TF64); return;
            case WasmMnemonic.F64Trunc: EmitMath1("Truncate", TF64); return;
            case WasmMnemonic.F64Nearest: EmitMath1("Round", TF64); return;
            case WasmMnemonic.F64Min: EmitMath2("Min", TF64); return;
            case WasmMnemonic.F64Max: EmitMath2("Max", TF64); return;
            case WasmMnemonic.F64Copysign: EmitCopySign(TF64); return;

            // Conversions, sign-extensions, saturating truncations & bit reinterpretations
            case WasmMnemonic.I32Wrap_I64:
            {
                var wv = Pop();
                if (wv.Expr is FramePairExpr { HalfSize: 4 } fp)
                {
                    Push(fp.Low, WasmOf(fp.Low.Kind));
                    return;
                }
                Push(new ConvExpr(wv.Expr, _f.Int32), TI32);
                return;
            }
            case WasmMnemonic.I64Extend_I32_S: Push(new ConvExpr(Pop().Expr, _f.Int64), TI64); return;
            case WasmMnemonic.I64Extend_I32_U: Push(new ConvExpr(Pop().Expr, _f.UInt64), TI64); return;
            case WasmMnemonic.I32Extend8_S: EmitSignExtend(CilOpCodes.Conv_I1, ValueKind.I4, TI32, 8); return;
            case WasmMnemonic.I32Extend16_S: EmitSignExtend(CilOpCodes.Conv_I2, ValueKind.I4, TI32, 16); return;
            case WasmMnemonic.I64Extend8_S: EmitSignExtend(CilOpCodes.Conv_I1, ValueKind.I8, TI64, 8); return;
            case WasmMnemonic.I64Extend16_S: EmitSignExtend(CilOpCodes.Conv_I2, ValueKind.I8, TI64, 16); return;
            case WasmMnemonic.I64Extend32_S: EmitSignExtend(CilOpCodes.Conv_I4, ValueKind.I8, TI64, 32); return;
            case WasmMnemonic.I32Trunc_F32_S or WasmMnemonic.I32Trunc_F64_S
                or WasmMnemonic.I32TruncSat_F32_S or WasmMnemonic.I32TruncSat_F64_S:
                Push(new ConvExpr(Pop().Expr, _f.Int32), TI32); return;
            case WasmMnemonic.I32Trunc_F32_U or WasmMnemonic.I32Trunc_F64_U
                or WasmMnemonic.I32TruncSat_F32_U or WasmMnemonic.I32TruncSat_F64_U:
                Push(new ConvExpr(Pop().Expr, _f.UInt32), TI32); return;
            case WasmMnemonic.I64Trunc_F32_S or WasmMnemonic.I64Trunc_F64_S
                or WasmMnemonic.I64TruncSat_F32_S or WasmMnemonic.I64TruncSat_F64_S:
                Push(new ConvExpr(Pop().Expr, _f.Int64), TI64); return;
            case WasmMnemonic.I64Trunc_F32_U or WasmMnemonic.I64Trunc_F64_U
                or WasmMnemonic.I64TruncSat_F32_U or WasmMnemonic.I64TruncSat_F64_U:
                Push(new ConvExpr(Pop().Expr, _f.UInt64), TI64); return;
            case WasmMnemonic.F32Convert_I32_S or WasmMnemonic.F32Convert_I32_U or WasmMnemonic.F32Convert_I64_S
                or WasmMnemonic.F32Convert_I64_U or WasmMnemonic.F32Demote_F64:
                Push(new ConvExpr(Pop().Expr, _f.Single), TF32); return;
            case WasmMnemonic.F64Convert_I32_S or WasmMnemonic.F64Convert_I32_U or WasmMnemonic.F64Convert_I64_S
                or WasmMnemonic.F64Convert_I64_U or WasmMnemonic.F64Promote_F32:
                Push(new ConvExpr(Pop().Expr, _f.Double), TF64); return;
            case WasmMnemonic.F32Reinterpret_I32:
            {
                var v = Pop();
                var re = v.Expr is ConstExpr c ? new FloatExpr(BitConverter.Int32BitsToSingle(unchecked((int)c.Value)), single: true) : v.Expr;
                Push(re, TF32);
                return;
            }
            case WasmMnemonic.F64Reinterpret_I64:
            {
                var v = Pop();
                var re = v.Expr is ConstExpr c ? new FloatExpr(BitConverter.Int64BitsToDouble(c.Value), single: false) : v.Expr;
                Push(re, TF64);
                return;
            }
            case WasmMnemonic.I32Reinterpret_F32:
            {
                var v = Pop();
                var re = v.Expr is FloatExpr fl ? new ConstExpr(BitConverter.SingleToInt32Bits((float)fl.Value), ValueKind.I4, true) : v.Expr;
                Push(re, TI32);
                return;
            }
            case WasmMnemonic.I64Reinterpret_F64:
            {
                var v = Pop();
                var re = v.Expr is FloatExpr fl ? new ConstExpr(BitConverter.DoubleToInt64Bits(fl.Value), ValueKind.I8, true) : v.Expr;
                Push(re, TI64);
                return;
            }

            // Reference & table instructions
            case WasmMnemonic.RefNull: Push(new ConstExpr(0, ValueKind.Ref), TI32); return;
            case WasmMnemonic.RefIsNull: Push(new CompareExpr(Condition.Eq, Pop().Expr, new ConstExpr(0, ValueKind.Ref)), TI32); return;
            case WasmMnemonic.RefFunc: Push(new ConstExpr(unchecked((long)OpUlong(ins)), ValueKind.I4), TI32); return;
            case WasmMnemonic.RefEq: EmitCompare(Condition.Eq); return;
            case WasmMnemonic.RefAsNonNull: return;
            case WasmMnemonic.TableGet: _ = Pop(); Push(new ConstExpr(0, ValueKind.I4), TI32); return;
            case WasmMnemonic.TableSet: _ = Pop(); _ = Pop(); return;

            // Bulk memory & table 0xFC ops
            case WasmMnemonic.MemoryCopy: EmitMemoryCopy(); return;
            case WasmMnemonic.MemoryFill: EmitMemoryFill(); return;
            case WasmMnemonic.MemoryInit or WasmMnemonic.TableCopy or WasmMnemonic.TableInit or WasmMnemonic.TableFill:
                _ = Pop(); _ = Pop(); _ = Pop(); return;
            case WasmMnemonic.DataDrop or WasmMnemonic.ElemDrop:
                return;
            case WasmMnemonic.TableGrow:
                _ = Pop(); _ = Pop(); Push(new ConstExpr(-1, ValueKind.I4), TI32); return;
            case WasmMnemonic.TableSize:
                Push(new ConstExpr(0, ValueKind.I4), TI32); return;

            // v128 SIMD (0xFD)
            case >= WasmMnemonic.V128Load and <= WasmMnemonic.F64x2ConvertLowI32x4U or WasmMnemonic.SimdRelaxed:
                EmitSimdInstruction(ins);
                return;

            // Calls
            case WasmMnemonic.Call: EmitCall((uint)OpUlong(ins)); return;
            case WasmMnemonic.CallIndirect: EmitCallIndirect((uint)OpUlong(ins)); return;
            case WasmMnemonic.ReturnCall:
                EmitCall((uint)OpUlong(ins));
                if (_reachable) { EmitReturn(); _reachable = false; }
                return;
            case WasmMnemonic.ReturnCallIndirect:
                EmitCallIndirect((uint)OpUlong(ins));
                if (_reachable) { EmitReturn(); _reachable = false; }
                return;

            default:
                throw new WasmUnsupportedException($"unimplemented wasm instruction {ins.Mnemonic}");
        }
    }

    private sealed class SelectExpr(WasmMethodEmit emitter, Expr cond, WValue trueArm, WValue falseArm, byte wasm, int depth) : Expr
    {
        public Expr Cond { get; } = cond;
        public WValue TrueArm { get; } = trueArm;
        public WValue FalseArm { get; } = falseArm;
        public byte Wasm { get; } = wasm;
        public int Depth { get; } = depth;

        public override ValueKind Kind => WasmMethodEmit.KindOf(Wasm);
        public override TypeSignature? Type =>
            TrueArm.Disp == 0 && FalseArm.Disp == 0
            && TrueArm.Expr.Type is { } tt && FalseArm.Expr.Type is { } ft && SignatureComparer.Default.Equals(tt, ft)
                ? tt
                : null;

        public override void Emit(EmitContext ctx) => emitter.MaterializeSelectExpr(this).Emit(ctx);
        public override string Describe() => $"select({TrueArm.Expr.Describe()}, {FalseArm.Expr.Describe()}, {Cond.Describe()})";
    }

    private static bool IsPureSelectOperand(WValue v) =>
        v.Expr is ConstExpr or FloatExpr or MarkerExpr or StringExpr or FrameAddrExpr or ThisStructExpr or SelectExpr
        || (v.Expr is ArgExpr ae && Expr.KindOf(ae.Type) is ValueKind.Ref or ValueKind.I4 or ValueKind.I8 or ValueKind.R4 or ValueKind.R8)
        || (v.Expr is LocalExpr le && Expr.KindOf(le.Local.VariableType) is ValueKind.Ref);

    private static int SelectDepth(Expr e) => e is SelectExpr se ? se.Depth : 0;

    private Expr MaterializeSelectExpr(SelectExpr sel)
    {
        if (sel.TrueArm.Disp == 0 && sel.FalseArm.Disp == 0)
        {
            var tExpr = sel.TrueArm.Expr is SelectExpr ts ? MaterializeSelectExpr(ts) : sel.TrueArm.Expr;
            var fExpr = sel.FalseArm.Expr is SelectExpr fs ? MaterializeSelectExpr(fs) : sel.FalseArm.Expr;
            var target = tExpr.Type is { } tt && fExpr.Type is { } ft && SignatureComparer.Default.Equals(tt, ft)
                ? tt
                : TypeOf(sel.Wasm);
            var local = NewLocal(target);
            var elseLabel = new CilInstructionLabel();
            var endLabel = new CilInstructionLabel();
            Expr.EmitAs(ctx, sel.Cond, _f.Int32);
            ctx.IL.Add(CilOpCodes.Brfalse, elseLabel);
            Expr.EmitAs(ctx, tExpr, target);
            ctx.IL.Add(CilOpCodes.Stloc, local);
            ctx.IL.Add(CilOpCodes.Br, endLabel);
            elseLabel.Instruction = ctx.IL.Add(CilOpCodes.Nop);
            Expr.EmitAs(ctx, fExpr, target);
            ctx.IL.Add(CilOpCodes.Stloc, local);
            endLabel.Instruction = ctx.IL.Add(CilOpCodes.Nop);
            return new LocalExpr(local);
        }
        var tVal = sel.TrueArm.Expr is SelectExpr ts2 ? MaterializeSelectExpr(ts2) : AddDisp(sel.TrueArm.Expr, sel.TrueArm.Disp);
        var fVal = sel.FalseArm.Expr is SelectExpr fs2 ? MaterializeSelectExpr(fs2) : AddDisp(sel.FalseArm.Expr, sel.FalseArm.Disp);
        var resType = TypeOf(sel.Wasm);
        var resLocal = NewLocal(resType);
        var el = new CilInstructionLabel();
        var en = new CilInstructionLabel();
        Expr.EmitAs(ctx, sel.Cond, _f.Int32);
        ctx.IL.Add(CilOpCodes.Brfalse, el);
        Expr.EmitAs(ctx, tVal, resType);
        ctx.IL.Add(CilOpCodes.Stloc, resLocal);
        ctx.IL.Add(CilOpCodes.Br, en);
        el.Instruction = ctx.IL.Add(CilOpCodes.Nop);
        Expr.EmitAs(ctx, fVal, resType);
        ctx.IL.Add(CilOpCodes.Stloc, resLocal);
        en.Instruction = ctx.IL.Add(CilOpCodes.Nop);
        return new LocalExpr(resLocal);
    }

    private void EmitSelect()
    {
        var c = Pop();
        var v2 = Pop();
        var v1 = Pop();
        if (v1.Expr is WasmV128Expr || v2.Expr is WasmV128Expr || v1.Wasm == TV128 || v2.Wasm == TV128)
        {
            EmitSimdSelect(c.Expr, v1, v2);
            return;
        }
        var depth = Math.Max(SelectDepth(v1.Expr), SelectDepth(v2.Expr)) + 1;
        if (depth <= 4 && v1.Wasm == TI32 && v2.Wasm == TI32 && IsPureSelectOperand(v1) && IsPureSelectOperand(v2))
        {
            var condExpr = SpillIfImpure(c.Expr, _f.Int32);
            Push(new SelectExpr(this, condExpr, v1, v2, v1.Wasm, depth), v1.Wasm);
            return;
        }
        var t = v1.Expr.Type ?? TypeOf(v1.Wasm);
        var local = NewLocal(t);
        var elseLabel = new CilInstructionLabel();
        var endLabel = new CilInstructionLabel();
        Expr.EmitAs(ctx, c.Expr, _f.Int32);
        ctx.IL.Add(CilOpCodes.Brfalse, elseLabel);
        Expr.EmitAs(ctx, v1.Expr, t);
        ctx.IL.Add(CilOpCodes.Stloc, local);
        ctx.IL.Add(CilOpCodes.Br, endLabel);
        elseLabel.Instruction = ctx.IL.Add(CilOpCodes.Nop);
        Expr.EmitAs(ctx, v2.Expr, t);
        ctx.IL.Add(CilOpCodes.Stloc, local);
        endLabel.Instruction = ctx.IL.Add(CilOpCodes.Nop);
        Push(new LocalExpr(local), v1.Wasm);
    }

    private bool TryResolveLoad(WValue addr, byte resultWasm, int size, int offset, out Expr? resolved, out byte actualWasm)
    {
        resolved = null;
        actualWasm = resultWasm;
        if (addr.Expr is SelectExpr sel)
        {
            if (TryResolveLoad(sel.TrueArm, resultWasm, size, offset + addr.Disp, out var rt, out var wt)
                && TryResolveLoad(sel.FalseArm, resultWasm, size, offset + addr.Disp, out var rf, out var wf)
                && rt is not null && rf is not null
                && rt is not NativeExpr && rf is not NativeExpr)
            {
                var sameType = rt.Type is not null && rf.Type is not null && SignatureComparer.Default.Equals(rt.Type, rf.Type);
                var sameKind = rt.Kind == rf.Kind;
                if (sameType || sameKind)
                {
                    var commonType = sameType ? rt.Type! : (wt == wf ? TypeOf(wt) : TypeOf(resultWasm));
                    actualWasm = wt == wf ? wt : resultWasm;
                    resolved = new CondSelectExpr(sel.Cond, rt, rf, commonType);
                    return true;
                }
            }
            return false;
        }
        if (addr.Expr is ConstExpr c && owner is not null)
        {
            var targetVa = unchecked((uint)(c.Value + addr.Disp + offset));
            if (owner.Symbolizer.TryGetUsage(targetVa, out var u))
            {
                resolved = UsageExpr(u);
                actualWasm = TI32;
                return true;
            }
            var reader = owner.Symbolizer.Registration.Reader;
            if (size == 4 && resultWasm == TI32 && reader.IsMapped(targetVa))
            {
                var pointed = (ulong)reader.ReadU32(targetVa);
                var typeIdx = owner.Symbolizer.Registration.TypeIndexOfVa(pointed);
                if (typeIdx >= 0)
                {
                    resolved = UsageExpr(new MetadataUsage(targetVa, MetadataUsageKind.Il2CppType, typeIdx));
                    actualWasm = TI32;
                    return true;
                }
            }
            if (!reader.IsWritableData(targetVa) && reader.IsMapped(targetVa))
            {
                if (resultWasm == TF32 && size == 4) { resolved = new FloatExpr(BitConverter.Int32BitsToSingle(reader.ReadI32(targetVa)), true); actualWasm = TF32; return true; }
                if (resultWasm == TF64 && size == 8) { resolved = new FloatExpr(BitConverter.Int64BitsToDouble((long)reader.ReadU64(targetVa)), false); actualWasm = TF64; return true; }
                if (size == 4) { resolved = new ConstExpr(reader.ReadI32(targetVa), ValueKind.I4); actualWasm = resultWasm; return true; }
                if (size == 8) { resolved = new ConstExpr((long)reader.ReadU64(targetVa), ValueKind.I8); actualWasm = resultWasm; return true; }
            }
            if (size == 1 && (reader.IsWritableData(targetVa) || targetVa is >= 0x400u and < 0x1000_0000u && !reader.IsMapped(targetVa)))
            {
                resolved = new MarkerExpr(MarkerKind.InitFlag, -1, $"wasm_init_{targetVa:X}");
                actualWasm = TI32;
                return true;
            }
        }
        var loaded = LoadFrom(addr, size, offset);
        if (loaded is not null)
        {
            if (loaded.Type is { } lt && Expr.KindOf(lt) is ValueKind.R4 or ValueKind.R8 or ValueKind.I8)
                actualWasm = WasmOf(Expr.KindOf(lt));
            resolved = loaded;
            return true;
        }
        return false;
    }

    private void EmitLoad(WasmInstruction ins, byte resultWasm, int size, bool signed)
    {
        var offset = (int)Convert.ToUInt32(ins.Operands[1]);
        var addr = Pop();
        if (TryResolveLoad(addr, resultWasm, size, offset, out var resolved, out var actualWasm) && resolved is not null)
        {
            Push(resolved, actualWasm);
            return;
        }
        if (addr.Expr is SelectExpr sel)
        {
            var mat = MaterializeSelectExpr(sel);
            addr = new WValue(mat, sel.Wasm) { Disp = addr.Disp };
        }
        _ = signed;
        Push(new NativeExpr($"*({addr.Expr.Describe()}+0x{addr.Disp + offset:X})", KindOf(resultWasm)), resultWasm);
    }

    private void EmitStore(WasmInstruction ins, int size)
    {
        var offset = (int)Convert.ToUInt32(ins.Operands[1]);
        var val = Pop();
        var addr = Pop();
        if (addr.Expr is ConstExpr) return;
        if (!StoreTo(addr.WithDisp(offset), size, val))
        {
            Unresolved++;
            ctx.IL.Add(CilOpCodes.Ldstr, $"*({addr.Expr.Describe()}+0x{addr.Disp + offset:X}) = {val.Expr.Describe()}");
            ctx.IL.Add(CilOpCodes.Call, ctx.Intrinsics.Stmt);
        }
    }

    private void EmitCompare(Condition cond)
    {
        var r = Pop();
        var l = Pop();
        if (cond is Condition.Eq or Condition.Ne && owner is not null)
        {
            if (TryEmitKlassTypeCheck(cond, l.Expr, r.Expr, out var typeCheck)
                || TryEmitKlassTypeCheck(cond, r.Expr, l.Expr, out typeCheck))
            {
                Push(typeCheck!, TI32);
                return;
            }
        }
        Push(new CompareExpr(cond, l.Expr, r.Expr), TI32);
    }

    private bool TryEmitKlassTypeCheck(Condition cond, Expr klassExpr, Expr typeInfoExpr, out Expr? result)
    {
        result = null;
        if (klassExpr is not MarkerExpr { Marker: MarkerKind.Klass, Base: { Kind: ValueKind.Ref } obj }
            || typeInfoExpr is not MarkerExpr { Marker: MarkerKind.TypeInfo, Usage: { Kind: MetadataUsageKind.TypeInfo } u })
            return false;
        if (_stubs.ToSig(_module, u.Index) is not { IsValueType: false } targetSig)
            return false;

        // Exact check for sealed classes & arrays uses `isinst`; non-sealed classes use `obj != null && obj.GetType() == typeof(T)`.
        var isExactWithIsInst = targetSig is SzArrayTypeSignature;
        if (!isExactWithIsInst && _reg.TryGetType(u.Index, out var rawType))
        {
            var tdIdx = owner.Symbolizer.Names.ResolveTypeDefIndex(rawType);
            if ((uint)tdIdx < (uint)_md.TypeDefinitions.Length && (_md.TypeDefinitions[tdIdx].Flags & 0x100) != 0)
                isExactWithIsInst = true;
        }
        var resLocal = NewLocal(_f.Boolean);
        if (isExactWithIsInst)
        {
            Expr.EmitAs(ctx, obj, _f.Object);
            ctx.IL.Add(CilOpCodes.Isinst, targetSig.ToTypeDefOrRef());
            ctx.IL.Add(CilOpCodes.Ldnull);
            ctx.IL.Add(cond == Condition.Eq ? CilOpCodes.Cgt_Un : CilOpCodes.Ceq);
            ctx.IL.Add(CilOpCodes.Stloc, resLocal);
        }
        else
        {
            var objLocal = NewLocal(_f.Object);
            var falseLabel = new CilInstructionLabel();
            var doneLabel = new CilInstructionLabel();
            Expr.EmitAs(ctx, obj, _f.Object);
            ctx.IL.Add(CilOpCodes.Stloc, objLocal);
            ctx.IL.Add(CilOpCodes.Ldloc, objLocal);
            ctx.IL.Add(CilOpCodes.Brfalse, falseLabel);
            ctx.IL.Add(CilOpCodes.Ldloc, objLocal);
            var getTypeRef = new MemberReference(_f.Object.Type, "GetType", MethodSignature.CreateInstance(new TypeDefOrRefSignature(_module.DefaultImporter.ImportType(typeof(Type)), false)));
            var getTypeFromHandleRef = new MemberReference(_module.DefaultImporter.ImportType(typeof(Type)), "GetTypeFromHandle",
                MethodSignature.CreateStatic(new TypeDefOrRefSignature(_module.DefaultImporter.ImportType(typeof(Type)), false),
                    [new TypeDefOrRefSignature(_module.DefaultImporter.ImportType(typeof(RuntimeTypeHandle)), true)]));
            ctx.IL.Add(CilOpCodes.Callvirt, getTypeRef);
            ctx.IL.Add(CilOpCodes.Ldtoken, targetSig.ToTypeDefOrRef());
            ctx.IL.Add(CilOpCodes.Call, getTypeFromHandleRef);
            ctx.IL.Add(CilOpCodes.Ceq);
            if (cond == Condition.Ne) { ctx.IL.Add(CilOpCodes.Ldc_I4_0); ctx.IL.Add(CilOpCodes.Ceq); }
            ctx.IL.Add(CilOpCodes.Stloc, resLocal);
            ctx.IL.Add(CilOpCodes.Br, doneLabel);
            falseLabel.Instruction = ctx.IL.Add(cond == Condition.Eq ? CilOpCodes.Ldc_I4_0 : CilOpCodes.Ldc_I4_1);
            ctx.IL.Add(CilOpCodes.Stloc, resLocal);
            doneLabel.Instruction = ctx.IL.Add(CilOpCodes.Nop);
        }
        result = new LocalExpr(resLocal);
        return true;
    }

    private static WValue CombineAddrWithOffset(WValue addr, long delta, bool subtract)
    {
        var signedDelta = subtract ? -delta : delta;
        if (addr.Expr is FrameAddrExpr fa)
            return new WValue(new FrameAddrExpr(fa.Offset + unchecked((int)signedDelta)), TI32);
        return addr.WithDisp(checked((int)signedDelta));
    }

    private WValue DistributeAddrSelect(WValue addr, SelectExpr sel, bool subtract)
    {
        var t = sel.TrueArm.Expr is SelectExpr ts
            ? DistributeAddrSelect(addr, ts, subtract)
            : (sel.TrueArm.Expr is ConstExpr tc ? CombineAddrWithOffset(addr, tc.Value + sel.TrueArm.Disp, subtract) : sel.TrueArm);
        var f = sel.FalseArm.Expr is SelectExpr fs
            ? DistributeAddrSelect(addr, fs, subtract)
            : (sel.FalseArm.Expr is ConstExpr fc ? CombineAddrWithOffset(addr, fc.Value + sel.FalseArm.Disp, subtract) : sel.FalseArm);
        return new WValue(new SelectExpr(this, sel.Cond, t, f, TI32, sel.Depth), TI32);
    }

    private static bool IsSelectOfConsts(SelectExpr sel) =>
        (sel.TrueArm.Expr is ConstExpr || (sel.TrueArm.Expr is SelectExpr ts && IsSelectOfConsts(ts)))
        && (sel.FalseArm.Expr is ConstExpr || (sel.FalseArm.Expr is SelectExpr fs && IsSelectOfConsts(fs)));

    private void EmitI32Add()
    {
        var r = Pop();
        var l = Pop();
        if (l.Expr is FrameAddrExpr fa && r.Expr is ConstExpr rc)
        {
            Push(new FrameAddrExpr(fa.Offset + unchecked((int)rc.Value)), TI32);
            return;
        }
        if (r.Expr is FrameAddrExpr fa2 && l.Expr is ConstExpr lc)
        {
            Push(new FrameAddrExpr(fa2.Offset + unchecked((int)lc.Value)), TI32);
            return;
        }
        if (IsAddressLike(l) && r.Expr is ConstExpr rc2)
        {
            Push(l.WithDisp(checked((int)rc2.Value)));
            return;
        }
        if (IsAddressLike(l) && r.Expr is SelectExpr rSel && rSel.Depth <= 4 && IsSelectOfConsts(rSel))
        {
            Push(DistributeAddrSelect(l, rSel, subtract: false));
            return;
        }
        if (IsAddressLike(r) && l.Expr is SelectExpr lSel && lSel.Depth <= 4 && IsSelectOfConsts(lSel))
        {
            Push(DistributeAddrSelect(r, lSel, subtract: false));
            return;
        }
        if (l.Expr is SelectExpr lSel2 && r.Expr is ConstExpr rc3 && lSel2.Depth <= 4)
        {
            Push(new WValue(new SelectExpr(this, lSel2.Cond,
                CombineAddrWithOffset(lSel2.TrueArm, rc3.Value, false),
                CombineAddrWithOffset(lSel2.FalseArm, rc3.Value, false), TI32, lSel2.Depth), TI32));
            return;
        }
        Push(new WValue(new BinaryExpr(CilOpCodes.Add, l.Expr, r.Expr, ValueKind.I4), TI32) { Disp = l.Disp + r.Disp });
    }

    private void EmitI32Sub()
    {
        var r = Pop();
        var l = Pop();
        if (l.Expr is FrameAddrExpr fa && r.Expr is ConstExpr rc)
        {
            Push(new FrameAddrExpr(fa.Offset - unchecked((int)rc.Value)), TI32);
            return;
        }
        if (IsAddressLike(l) && r.Expr is ConstExpr rc2)
        {
            Push(l.WithDisp(checked((int)-rc2.Value)));
            return;
        }
        if (IsAddressLike(l) && r.Expr is SelectExpr rSel && rSel.Depth <= 4 && IsSelectOfConsts(rSel))
        {
            Push(DistributeAddrSelect(l, rSel, subtract: true));
            return;
        }
        if (l.Expr is SelectExpr lSel2 && r.Expr is ConstExpr rc3 && lSel2.Depth <= 4)
        {
            Push(new WValue(new SelectExpr(this, lSel2.Cond,
                CombineAddrWithOffset(lSel2.TrueArm, rc3.Value, true),
                CombineAddrWithOffset(lSel2.FalseArm, rc3.Value, true), TI32, lSel2.Depth), TI32));
            return;
        }
        Push(new WValue(new BinaryExpr(CilOpCodes.Sub, l.Expr, r.Expr, ValueKind.I4), TI32) { Disp = l.Disp - r.Disp });
    }

    private static bool IsAddressLike(WValue v) =>
        v.Pointee is not null || v.Expr is FrameAddrExpr or AddressExpr or MarkerExpr
        || v.Expr.Kind is ValueKind.Ref or ValueKind.Native or ValueKind.Struct
        || IsArrayPointerExpr(v.Expr);

    private void EmitBinary(CilOpCode op, byte wasm)
    {
        var r = Pop();
        var l = Pop();
        var k = KindOf(wasm);
        Push(new BinaryExpr(op, As(l, k), As(r, k), k), wasm);
    }

    private void EmitMath1(string name, byte wasm)
    {
        var v = Pop();
        var isSingle = wasm == TF32;
        Expr arg = new ConvExpr(v.Expr, _f.Double);
        Expr call = new MathCallExpr(name, _f.Double, arg);
        Push(isSingle ? new ConvExpr(call, _f.Single) : call, wasm);
    }

    private void EmitMath2(string name, byte wasm)
    {
        var r = Pop();
        var l = Pop();
        var isSingle = wasm == TF32;
        Expr call = new MathCallExpr(name, isSingle ? _f.Single : _f.Double, As(l, KindOf(wasm)), As(r, KindOf(wasm)));
        Push(call, wasm);
    }

    private void EmitCall(uint funcIdx)
    {
        if (!owner.Image.TryGetFunctionType(funcIdx, out var ft))
            throw new WasmUnsupportedException($"unknown call target function {funcIdx}");
        var args = PopArgs(ft.ParameterCount);

        // Proven CRT modf(double, double*) -> double. Checked before SymbolsFor because
        // mscorlib's System.Math::ModF(double, double*) wraps this exact CRT helper.
        if (args.Length == 2 && ft.ResultCount == 1 && ft.Result(0) == TF64
            && owner.IsModfHelper(funcIdx))
        {
            var x = SpillIfImpure(As(args[0], ValueKind.R8), _f.Double);
            var intLocal = NewLocal(_f.Double);
            Expr.EmitAs(ctx, new MathCallExpr("Truncate", _f.Double, x), _f.Double);
            ctx.IL.Add(CilOpCodes.Stloc, intLocal);
            _ = StoreTo(args[1], 8, new WValue(new LocalExpr(intLocal), TF64));
            Push(new BinaryExpr(CilOpCodes.Sub, x, new LocalExpr(intLocal), ValueKind.R8), TF64);
            return;
        }

        var symbols = owner.SymbolsFor(funcIdx);
        if (symbols.Count > 0)
        {
            EmitManagedCall(symbols, args, ft);
            return;
        }

        // DAE-cloned leaf methods from known Unity math/value types (e.g. Vector3.Distance).
        if (owner.TryMatchLeafClone(funcIdx, out var cloneSym))
        {
            EmitManagedCall([cloneSym], args, ft);
            return;
        }

        // Proven CRT math helpers (metadata-anchored or structural musl libm f32 recognizers).
        if (owner.TryRecognizeCrtMath(funcIdx, out var crtMath) && ft.ResultCount == 1)
        {
            if (crtMath.IsModulus && args.Length == 2)
            {
                var kind = crtMath.IsSingle ? ValueKind.R4 : ValueKind.R8;
                var type = crtMath.IsSingle ? _f.Single : _f.Double;
                Expr.EmitAs(ctx, As(args[0], kind), type);
                Expr.EmitAs(ctx, As(args[1], kind), type);
                ctx.IL.Add(CilOpCodes.Rem);
                var remLocal = NewLocal(type);
                ctx.IL.Add(CilOpCodes.Stloc, remLocal);
                Push(new LocalExpr(remLocal), ft.Result(0));
                return;
            }
            var dArgs = args.Select(a => (Expr)new ConvExpr(a.Expr, _f.Double)).ToArray();
            Expr call = new MathCallExpr(crtMath.MathName, _f.Double, dArgs);
            Push(crtMath.IsSingle ? new ConvExpr(call, _f.Single) : call, ft.Result(0));
            return;
        }

        if (owner.Image.TryGetImportName(funcIdx, out _, out var importName))
        {
            var shortName = importName.TrimStart('_');
            if (Runtime.CrtMath.IsKnown(shortName) && args.Length == Runtime.CrtMath.ArgCount(shortName))
            {
                // Shared CRT table; names it declines (modf and friends, whose out-pointer
                // cannot be modelled here) fall through to the generic import handling.
                var single = shortName.EndsWith('f');
                var dArgs = args.Select(a => (Expr)new ConvExpr(a.Expr, _f.Double)).ToArray();
                if (Runtime.CrtMath.BuildFromDoubleArgs(shortName, dArgs, _f) is { } call)
                {
                    if (ft.ResultCount > 0) Push(single ? new ConvExpr(call, _f.Single) : call, ft.Result(0));
                    return;
                }
            }
            if (importName.Contains("raise", StringComparison.OrdinalIgnoreCase) || importName.Contains("__cxa_throw", StringComparison.OrdinalIgnoreCase))
            {
                ctx.IL.Add(CilOpCodes.Ldnull);
                ctx.IL.Add(CilOpCodes.Throw);
                _reachable = false;
                return;
            }
        }

        // Defined no-return raise helper (e.g. wrapper calling __cxa_throw + unreachable).
        if (owner.IsRaiseHelper(funcIdx))
        {
            if (args.Length >= 1 && args[0].Expr.Type is { IsValueType: false })
                Expr.EmitAs(ctx, args[0].Expr, _f.Object);
            else if (owner.TryGetExceptionFactory(funcIdx, out var rns, out var rname)
                && TryEmitNewException(rns, rname, out var raisedLocal))
                ctx.IL.Add(CilOpCodes.Ldloc, raisedLocal);
            else
                ctx.IL.Add(CilOpCodes.Ldnull);
            ctx.IL.Add(CilOpCodes.Throw);
            _reachable = false;
            return;
        }

        // Proven class-init helper (il2cpp_codegen_runtime_class_init).
        if (args.Length == 1 && ft.ResultCount == 0
            && args[0].Expr is MarkerExpr { Marker: MarkerKind.TypeInfo }
            && owner.IsClassInitHelper(funcIdx))
        {
            Elided++;
            return;
        }

        // Proven metadata-init helper (il2cpp_codegen_initialize_runtime_metadata).
        if (args.Length == 1 && ft.ResultCount == 0 && ft.Parameters[0] == TI32
            && owner.IsMetadataInitHelper(funcIdx))
        {
            Elided++;
            return;
        }

        // Proven isinst helper (il2cpp_codegen_isinst).
        if (args.Length == 2 && ft.ResultCount == 1 && ft.Result(0) == TI32
            && owner.IsIsInstHelper(funcIdx))
        {
            TypeSignature? targetSig = null;
            if (args[1].Expr is MarkerExpr { Marker: MarkerKind.TypeInfo, Usage: { Kind: MetadataUsageKind.TypeInfo } iu })
                targetSig = _stubs.ToSig(_module, iu.Index);
            else if (args[1].Expr is MarkerExpr { Marker: MarkerKind.ElementClass, Base: { Type: SzArrayTypeSignature ea } })
                targetSig = ea.BaseType;
            if (targetSig is not null)
            {
                Expr.EmitAs(ctx, args[0].Expr, _f.Object);
                ctx.IL.Add(CilOpCodes.Isinst, targetSig.ToTypeDefOrRef());
                var localType = targetSig.IsValueType ? _f.Object : targetSig;
                var res = NewLocal(localType);
                ctx.IL.Add(CilOpCodes.Stloc, res);
                Push(new LocalExpr(res), TI32);
                return;
            }
        }

        // Proven interface dispatch lookup helper (il2cpp_codegen_interface_method_lookup).
        if (args.Length == 3 && ft.ResultCount == 1 && ft.Result(0) == TI32
            && owner.IsInterfaceLookupHelper(funcIdx)
            && args[1].Expr is MarkerExpr { Marker: MarkerKind.TypeInfo } ifaceMarker
            && args[2].Expr is ConstExpr slotConst)
        {
            var slotIdx = unchecked((int)slotConst.Value);
            Push(new MarkerExpr(MarkerKind.VTableEntry, slotIdx, $"{ifaceMarker.Describe()}[{slotIdx}]", args[0].Expr, ifaceMarker.Usage), TI32);
            return;
        }

        // Proven exception factory helper (il2cpp_codegen_get_*_exception).
        if (ft.ResultCount == 1 && ft.Result(0) == TI32
            && owner.TryGetExceptionFactory(funcIdx, out var exNs, out var exName)
            && TryEmitNewException(exNs, exName, out var exLocal))
        {
            Push(new LocalExpr(exLocal), TI32);
            return;
        }

        // Inline MetadataInit helper returning a runtime metadata usage pointer from a linear address.
        if (args.Length == 1 && ft.ResultCount == 1 && ft.Result(0) == TI32 && ft.Parameters[0] == TI32
            && args[0].Expr is ConstExpr { Value: > 0 and var rawAddr }
            && owner.Symbolizer.TryGetUsage((ulong)(uint)rawAddr, out var initUsage))
        {
            Push(UsageExpr(initUsage), TI32);
            return;
        }

        // Heuristic: non-metadata `(TypeInfo, &stackVal) -> i32` is il2cpp_value_box(klass, data).
        if (args.Length == 2 && ft.ResultCount == 1 && ft.Result(0) == TI32
            && args[0].Expr is MarkerExpr { Marker: MarkerKind.TypeInfo, Usage: { Kind: MetadataUsageKind.TypeInfo } bu }
            && _stubs.ToSig(_module, bu.Index) is { IsValueType: true } boxSig
            && args[1].Expr is FrameAddrExpr boxFrame
            && TryReadFrameValue(boxFrame.Offset, boxSig, out var boxedVal))
        {
            Expr.EmitAs(ctx, boxedVal!, boxSig);
            ctx.IL.Add(CilOpCodes.Box, boxSig.ToTypeDefOrRef());
            var boxedLocal = NewLocal(_f.Object);
            ctx.IL.Add(CilOpCodes.Stloc, boxedLocal);
            Push(new LocalExpr(boxedLocal), TI32);
            return;
        }

        // Heuristic: non-metadata `(TypeInfo) -> i32` helper is il2cpp_codegen_object_new(klass).
        if (args.Length == 1 && ft.ResultCount == 1 && ft.Result(0) == TI32
            && args[0].Expr is MarkerExpr { Marker: MarkerKind.TypeInfo, Usage: { Kind: MetadataUsageKind.TypeInfo } u } tm
            && _stubs.ToSig(_module, u.Index) is { } objSig)
        {
            Push(new NewObjExpr(objSig, _stubs.GetTypeDef(tm.Index), new RegisterTracker(body, _f)), TI32);
            return;
        }

        // Heuristic: `(TypeInfo, i32) -> i32` is il2cpp_array_new_specific(klass, len).
        if (args.Length == 2 && ft.ResultCount == 1 && ft.Result(0) == TI32
            && args[0].Expr is MarkerExpr { Marker: MarkerKind.TypeInfo, Usage: { Kind: MetadataUsageKind.TypeInfo } au }
            && _stubs.ToSig(_module, au.Index) is SzArrayTypeSignature arrSig)
        {
            Expr.EmitAs(ctx, args[1].Expr, _f.Int32);
            ctx.IL.Add(CilOpCodes.Newarr, arrSig.BaseType.ToTypeDefOrRef());
            var arrLocal = NewLocal(arrSig);
            ctx.IL.Add(CilOpCodes.Stloc, arrLocal);
            Push(new LocalExpr(arrLocal), TI32);
            return;
        }

        EmitNativeFallback($"wasm_fn_{funcIdx}", args, ft);
    }

    private bool TryResolveIndirectTarget(Expr expr, WValue[] args, out int methodIndex, out int specIndex)
    {
        methodIndex = -1;
        specIndex = -1;
        if (UnwrapFastcompIndirectTarget(expr) is not MarkerExpr { Marker: MarkerKind.VTableEntry or MarkerKind.MethodInfo, Base: { } recv } m)
            return false;
        if (m.Usage is { Kind: MetadataUsageKind.TypeInfo } iu && _reg.TryGetType(iu.Index, out var ifaceRaw))
        {
            var ifaceTd = owner.Symbolizer.Names.ResolveTypeDefIndex(ifaceRaw);
            if ((uint)ifaceTd < (uint)_md.TypeDefinitions.Length && _md.TypeDefinitions[ifaceTd].IsInterface)
            {
                var ifaceMethod = ResolveInterfaceSlotMethod(ifaceTd, m.Index);
                if (ifaceMethod >= 0) { methodIndex = ifaceMethod; specIndex = -1; return true; }
            }
        }
        var td = _mem.TypeDefOf(recv.Type);
        if (td >= 0 && VTableResolver.Resolve(_md, td, m.Index) is { } t)
        {
            methodIndex = t.MethodIndex;
            specIndex = ExactInstantiation(t.MethodIndex, t.SpecIndex, args);
            return true;
        }
        return false;
    }

    private void EmitCallIndirect(uint typeIdx)
    {
        var target = Pop();
        if (!owner.Image.TryGetType(typeIdx, out var ft))
            throw new WasmUnsupportedException($"unknown call_indirect type {typeIdx}");
        var args = PopArgs(ft.ParameterCount);

        if ((target.Expr is SelectExpr sel
                && TryEmitSelectedIndirectCall(sel.Cond, sel.TrueArm.Expr, sel.FalseArm.Expr, args, ft))
            || (target.Expr is CondSelectExpr cse
                && TryEmitSelectedIndirectCall(cse.Cond, cse.TrueVal, cse.FalseVal, args, ft)))
            return;

        if (TryResolveIndirectTarget(target.Expr, args, out var mi, out var si)
            && TryEmitDirectManaged(mi, si, args, ft, exactWasmArity: true))
            return;
        EmitNativeFallback($"wasm_indirect_{typeIdx}", args, ft);
    }

    private bool TryEmitSelectedIndirectCall(Expr cond, Expr trueTarget, Expr falseTarget, WValue[] args, WasmFuncType ft)
    {
        if (ft.ResultCount != 0
            || !TryResolveIndirectTarget(trueTarget, args, out var tMethod, out var tSpec)
            || !TryResolveIndirectTarget(falseTarget, args, out var fMethod, out var fSpec)
            || !CanEmitDirectManaged(tMethod, tSpec, args, exactWasmArity: true)
            || !CanEmitDirectManaged(fMethod, fSpec, args, exactWasmArity: true))
            return false;

        var spilledArgs = new WValue[args.Length];
        for (var ai = 0; ai < args.Length; ai++)
        {
            var ae = args[ai].Expr;
            if (ai == args.Length - 1 && (ae is MarkerExpr or CondSelectExpr { TrueVal: MarkerExpr, FalseVal: MarkerExpr }))
            {
                spilledArgs[ai] = args[ai];
            }
            else if (ae is ConstExpr or FloatExpr or LocalExpr or ArgExpr or StaticFieldExpr or MarkerExpr or FrameAddrExpr or AddressExpr or StringExpr)
            {
                spilledArgs[ai] = args[ai];
            }
            else
            {
                var st = ae.Type ?? TypeOf(args[ai].Wasm);
                var sl = NewLocal(st);
                Expr.EmitAs(ctx, ae, st);
                ctx.IL.Add(CilOpCodes.Stloc, sl);
                spilledArgs[ai] = new WValue(new LocalExpr(sl), args[ai].Wasm) { Pointee = args[ai].Pointee };
            }
        }
        var elseLabel = new CilInstructionLabel();
        var endLabel = new CilInstructionLabel();
        Expr.EmitAs(ctx, cond, _f.Int32);
        ctx.IL.Add(CilOpCodes.Brfalse, elseLabel);
        _ = TryEmitDirectManaged(tMethod, tSpec, spilledArgs, ft, exactWasmArity: true);
        ctx.IL.Add(CilOpCodes.Br, endLabel);
        elseLabel.Instruction = ctx.IL.Add(CilOpCodes.Nop);
        _ = TryEmitDirectManaged(fMethod, fSpec, spilledArgs, ft, exactWasmArity: true);
        endLabel.Instruction = ctx.IL.Add(CilOpCodes.Nop);
        return true;
    }

    private bool CanEmitDirectManaged(int methodIndex, int specIndex, WValue[] args, bool exactWasmArity)
    {
        var target = _stubs.MethodRefFor(_module, methodIndex, specIndex);
        if (target is null) return false;
        var callee = MethodShape.Create(_md, _reg, _stubs, _mem, _module, methodIndex, specIndex);
        var argPos = callee.HasReturnBuffer ? 1 : 0;
        var requiredArgs = (callee.HasReturnBuffer ? 1 : 0) + (!callee.IsStatic ? 1 : 0) + callee.Parameters.Count;
        if (args.Length < requiredArgs) return false;
        if (exactWasmArity && args.Length != requiredArgs && args.Length != requiredArgs + 1) return false;
        if (!callee.IsStatic && argPos < args.Length)
            CallEmitter.RebindReceiverGeneric(ref target, ref callee, args[argPos].Expr, _md, _reg, _stubs, _mem, _module, methodIndex, specIndex);
        return target.Signature is MethodSignature targetSig
            && targetSig.ParameterTypes.Count == callee.Parameters.Count
            && targetSig.HasThis == !callee.IsStatic;
    }

    private int ResolveInterfaceSlotMethod(int ifaceTd, int slot)
    {
        if ((uint)ifaceTd >= (uint)_md.TypeDefinitions.Length || slot < 0) return -1;
        var td = _md.TypeDefinitions[ifaceTd];
        for (var i = 0; i < td.MethodCount; i++)
        {
            var mi = td.MethodStart + i;
            if ((uint)mi < (uint)_md.Methods.Length && _md.Methods[mi].Slot == slot)
                return mi;
        }
        if (slot < td.MethodCount)
        {
            var mi = td.MethodStart + slot;
            if ((uint)mi < (uint)_md.Methods.Length)
                return mi;
        }
        return -1;
    }

    private static Expr UnwrapFastcompIndirectTarget(Expr e)
    {
        if (e is BinaryExpr add && (add.Op == CilOpCodes.Add || add.Op == CilOpCodes.Or))
        {
            if (add.Right is ConstExpr) e = add.Left;
            else if (add.Left is ConstExpr) e = add.Right;
        }
        if (e is BinaryExpr and && and.Op == CilOpCodes.And)
        {
            if (and.Right is ConstExpr) e = and.Left;
            else if (and.Left is ConstExpr) e = and.Right;
        }
        return e;
    }

    private void EmitManagedCall(List<NativeSymbol> symbols, WValue[] args, WasmFuncType ft)
    {
        int recvTd = -1;
        TypeSignature? recvType = null;
        bool recvNew = false;
        foreach (var a in args)
        {
            if (a.Expr is FrameAddrExpr || a.Expr is MarkerExpr || a.Expr is ConstExpr) continue;
            if (a.Expr is NewObjExpr no) { recvNew = !no.IsMaterialized; recvType = no.Type; recvTd = _mem.TypeDefOf(no.Type); break; }
            if (a.Expr.Type is { } rt && Expr.KindOf(rt) == ValueKind.Ref) { recvType = rt; recvTd = _mem.TypeDefOf(rt); break; }
        }
        if (symbols.Count > 1 && args.Length > 0 && args[0].Expr is FrameAddrExpr)
        {
            var filtered = new List<NativeSymbol>(symbols.Count);
            foreach (var s in symbols)
            {
                var mIdx = s.MethodIndex < 0 && s.MethodSpecIndex >= 0 && (uint)s.MethodSpecIndex < (uint)_reg.MethodSpecs.Count
                    ? _reg.MethodSpecs[s.MethodSpecIndex].MethodDefinitionIndex
                    : s.MethodIndex;
                if ((uint)mIdx >= (uint)_md.Methods.Length) continue;
                var ms = MethodShape.Create(_md, _reg, _stubs, _mem, _module, mIdx, s.MethodSpecIndex);
                if (ms.HasReturnBuffer || (!ms.IsStatic && ms.DeclaringIsValueType))
                    filtered.Add(s);
            }
            if (filtered.Count > 0) symbols = filtered;
        }
        var sym = symbols.Count == 1
            ? symbols[0]
            : IcfResolver.Choose(symbols, recvTd, _md, _reg, owner.Symbolizer.Names, ctx.InfoLog, receiverIsNewObject: recvNew,
                receiverType: recvType, stubs: _stubs, module: _module);
        ctx.RecordAliasNote(sym);
        if (sym is null)
        {
            EmitNativeFallback("ambiguous_folded_call", args, ft);
            return;
        }
        var methodIndex = sym.MethodIndex < 0 && sym.MethodSpecIndex >= 0 && (uint)sym.MethodSpecIndex < (uint)_reg.MethodSpecs.Count
            ? _reg.MethodSpecs[sym.MethodSpecIndex].MethodDefinitionIndex
            : sym.MethodIndex;
        if ((uint)methodIndex >= (uint)_md.Methods.Length)
        {
            EmitNativeFallback(sym.DisplayName, args, ft);
            return;
        }
        var specIndex = ExactInstantiation(methodIndex, sym.MethodSpecIndex, args);
        if (recvTd >= 0 && RebindFoldedExplicitInterfaceToBase(methodIndex, recvTd) is { } rebound)
        {
            methodIndex = rebound;
            specIndex = -1;
        }
        if (!TryEmitDirectManaged(methodIndex, specIndex, args, ft))
            EmitNativeFallback(sym.DisplayName, args, ft);
    }

    private int? RebindFoldedExplicitInterfaceToBase(int methodIndex, int recvTd)
    {
        var mdef = _md.Methods[methodIndex];
        if ((mdef.Flags & 0x0010) != 0) return null; // static
        var mname = _md.GetString(mdef.NameIndex);
        var lastDot = mname.LastIndexOf('.');
        if (lastDot <= 0 || lastDot + 1 >= mname.Length || mname.StartsWith('.')) return null;

        var declTd = mdef.DeclaringType;
        var recvChain = InheritanceChain(recvTd);
        if (recvChain.Contains(declTd)) return null;

        var shortName = mname[(lastDot + 1)..];
        var declChain = InheritanceChain(declTd);
        foreach (var baseTd in declChain)
        {
            if (baseTd == declTd || !recvChain.Contains(baseTd)) continue;
            var bt = _md.TypeDefinitions[baseTd];
            for (var i = 0; i < bt.MethodCount; i++)
            {
                var candIdx = bt.MethodStart + i;
                if ((uint)candIdx >= (uint)_md.Methods.Length) continue;
                var cand = _md.Methods[candIdx];
                if ((cand.Flags & 0x0010) != 0) continue; // static
                if (cand.ParameterCount != mdef.ParameterCount) continue;
                if (_md.GetString(cand.NameIndex) != shortName) continue;
                if (cand.ReturnType != mdef.ReturnType) continue;
                var paramsMatch = true;
                for (var p = 0; p < cand.ParameterCount; p++)
                {
                    if (_md.Parameters[cand.ParameterStart + p].TypeIndex != _md.Parameters[mdef.ParameterStart + p].TypeIndex)
                    {
                        paramsMatch = false;
                        break;
                    }
                }
                if (paramsMatch) return candIdx;
            }
        }
        return null;
    }

    private List<int> InheritanceChain(int td)
    {
        var chain = new List<int>();
        var cur = td;
        for (var depth = 0; depth < 32 && (uint)cur < (uint)_md.TypeDefinitions.Length; depth++)
        {
            if (chain.Contains(cur)) break;
            chain.Add(cur);
            var parentIdx = _md.TypeDefinitions[cur].ParentIndex;
            if (parentIdx < 0 || !_reg.TryGetType(parentIdx, out var parentType)) break;
            cur = owner.Symbolizer.Names.ResolveTypeDefIndex(parentType);
        }
        return chain;
    }

    private int ExactInstantiation(int methodIndex, int specIndex, WValue[] args)
    {
        if (args.Length > 0 && args[^1].Expr is MarkerExpr { Marker: MarkerKind.MethodInfo, Usage: { Kind: MetadataUsageKind.MethodRef } u }
            && (uint)u.Index < (uint)_reg.MethodSpecs.Count && _reg.MethodSpecs[u.Index].MethodDefinitionIndex == methodIndex)
            return u.Index;
        return specIndex;
    }

    private bool TryEmitDirectManaged(int methodIndex, int specIndex, WValue[] args, WasmFuncType ft, bool exactWasmArity = false)
    {
        var target = _stubs.MethodRefFor(_module, methodIndex, specIndex);
        if (target is null) return false;
        var callee = MethodShape.Create(_md, _reg, _stubs, _mem, _module, methodIndex, specIndex);
        var argPos = callee.HasReturnBuffer ? 1 : 0;
        var requiredArgs = (callee.HasReturnBuffer ? 1 : 0) + (!callee.IsStatic ? 1 : 0) + callee.Parameters.Count;
        if (args.Length < requiredArgs) return false;
        if (exactWasmArity && args.Length != requiredArgs && args.Length != requiredArgs + 1) return false;
        if (!callee.IsStatic && argPos < args.Length)
            CallEmitter.RebindReceiverGeneric(ref target, ref callee, args[argPos].Expr, _md, _reg, _stubs, _mem, _module, methodIndex, specIndex);
        if (target.Signature is not MethodSignature targetSig
            || targetSig.ParameterTypes.Count != callee.Parameters.Count
            || targetSig.HasThis != !callee.IsStatic)
            return false;

        if (callee.IsStatic && !callee.HasReturnBuffer && callee.Parameters.Count == 2
            && callee.ReturnType.ElementType is AsmResolver.PE.DotNet.Metadata.Tables.ElementType.R4 or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.R8
            && callee.Parameters[0].ElementType == callee.ReturnType.ElementType
            && callee.Parameters[1].ElementType == callee.ReturnType.ElementType
            && _md.GetString(_md.Methods[methodIndex].NameIndex).EndsWith(".op_Modulus", StringComparison.Ordinal))
        {
            EmitWasmArg(callee.Parameters[0], args[0]);
            EmitWasmArg(callee.Parameters[1], args[1]);
            ctx.IL.Add(CilOpCodes.Rem);
            var remLocal = NewLocal(callee.ReturnType);
            ctx.IL.Add(CilOpCodes.Stloc, remLocal);
            if (ft.ResultCount > 0) Push(new LocalExpr(remLocal), WasmOf(Expr.KindOf(callee.ReturnType)));
            return true;
        }

        // Pending object_new followed by .ctor -> newobj; a base .ctor on the fresh object means the
        // derived constructor was inlined, so materialize the uninitialized allocation and run the
        // base constructor with its real arguments.
        if (!callee.IsStatic && argPos < args.Length && args[argPos].Expr is NewObjExpr { IsMaterialized: false } pending
            && _md.GetString(_md.Methods[methodIndex].NameIndex) == ".ctor")
        {
            argPos++;
            var isBaseCtor = pending.Definition is not null
                && _stubs.GetMethodDef(methodIndex)?.DeclaringType != pending.Definition
                && DelegateCtorFor(pending, target) is null;
            if (isBaseCtor)
            {
                var inlinedLocal = pending.Materialize(ctx);
                inlinedLocal.Emit(ctx);
                for (var i = 0; i < callee.Parameters.Count && argPos < args.Length; i++, argPos++)
                    EmitWasmArg(callee.Parameters[i], args[argPos]);
                ctx.IL.Add(CilOpCodes.Call, target);
                ReplaceWasmValue(pending, inlinedLocal);
                if (ft.ResultCount > 0) Push(inlinedLocal, ft.Result(0));
                return true;
            }
            for (var i = 0; i < callee.Parameters.Count && argPos < args.Length; i++, argPos++)
                EmitWasmArg(callee.Parameters[i], args[argPos]);
            var delegateCtor = DelegateCtorFor(pending, target);
            ctx.IL.Add(CilOpCodes.Newobj, delegateCtor ?? target);
            var objLocal = NewLocal(pending.Type);
            ctx.IL.Add(CilOpCodes.Stloc, objLocal);
            ReplaceWasmValue(pending, new LocalExpr(objLocal));
            if (ft.ResultCount > 0) Push(new LocalExpr(objLocal), ft.Result(0));
            return true;
        }

        if (!callee.IsStatic && argPos < args.Length)
            EmitWasmThis(callee, args[argPos++]);

        var calleeMd = _md.Methods[methodIndex];
        for (var i = 0; i < callee.Parameters.Count && argPos < args.Length; i++, argPos++)
        {
            var isPureOut = i < calleeMd.ParameterCount && _reg.TryGetType(_md.Parameters[calleeMd.ParameterStart + i].TypeIndex, out var pat)
                && (pat.Attrs & 3) == 2;
            EmitWasmArg(callee.Parameters[i], args[argPos], preserveExisting: !isPureOut);
        }

        var useCallvirt = !callee.IsStatic && !callee.DeclaringIsValueType;
        ctx.IL.Add(useCallvirt ? CilOpCodes.Callvirt : CilOpCodes.Call, target);

        if (callee.HasReturnBuffer && args.Length > 0)
        {
            StoreReturnBuffer(args[0].Expr, callee.ReturnType);
            if (ft.ResultCount > 0) Push(args[0]);
            return true;
        }
        var retKind = Expr.KindOf(callee.ReturnType);
        if (retKind != ValueKind.Void)
        {
            var res = NewLocal(callee.ReturnType);
            ctx.IL.Add(CilOpCodes.Stloc, res);
            if (ft.ResultCount > 0) Push(new LocalExpr(res), WasmOf(retKind));
        }
        else if (ft.ResultCount > 0)
        {
            Push(new ConstExpr(0, KindOf(ft.Result(0))), ft.Result(0));
        }
        return true;
    }

    private void EmitWasmThis(MethodShape callee, WValue thisArg)
    {
        if (callee.DeclaringIsValueType)
        {
            if (thisArg.Expr is FrameAddrExpr fa)
            {
                var lv = StructLValue(fa.Offset, _stubs.TypeRefFor(_module, _md.Methods[callee.MethodIndex].DeclaringType)!.ToTypeSignature(true), preserveExisting: true);
                new AddressExpr(lv).Emit(ctx);
                return;
            }
            if (thisArg.Expr is ThisStructExpr) { ctx.IL.Add(CilOpCodes.Ldarg_0); return; }
            if (thisArg.Expr is AddressExpr ae) { ae.Emit(ctx); return; }
            if (thisArg.Expr is IndirectStructExpr ise) { ise.Address.Emit(ctx); return; }
            if (_mem is not null && thisArg.Expr is BinaryExpr
                && TryDecomposeArrayAddress(thisArg.Expr, thisArg.Disp, out var arrExpr, out var arrIdx, out var arrScale, out var arrDisp)
                && arrExpr.Type is SzArrayTypeSignature sz && Expr.KindOf(sz.BaseType) == ValueKind.Struct)
            {
                var elemSize = _mem.ValueSize(sz.BaseType);
                if (elemSize > 0 && arrDisp >= _mem.ArrayDataOffset)
                {
                    Expr? elemExpr = null;
                    if (arrIdx is null && (arrDisp - _mem.ArrayDataOffset) % elemSize == 0)
                        elemExpr = new ArrayElementExpr(arrExpr, new ConstExpr((arrDisp - _mem.ArrayDataOffset) / elemSize, ValueKind.I4), sz.BaseType);
                    else if (arrIdx is not null && arrScale == elemSize && (arrDisp - _mem.ArrayDataOffset) % elemSize == 0)
                        elemExpr = new ArrayElementExpr(arrExpr,
                            (arrDisp - _mem.ArrayDataOffset) == 0 ? arrIdx : new BinaryExpr(CilOpCodes.Add, arrIdx, new ConstExpr((arrDisp - _mem.ArrayDataOffset) / elemSize, ValueKind.I4), ValueKind.I4),
                            sz.BaseType);
                    else if (arrIdx is not null && arrScale > 0 && elemSize % arrScale == 0 && (arrDisp - _mem.ArrayDataOffset) % elemSize == 0)
                    {
                        var div = elemSize / arrScale;
                        var scaledIdx = div == 1 ? arrIdx : new BinaryExpr(CilOpCodes.Div, arrIdx, new ConstExpr(div, ValueKind.I4), ValueKind.I4);
                        var off = (arrDisp - _mem.ArrayDataOffset) / elemSize;
                        elemExpr = new ArrayElementExpr(arrExpr, off == 0 ? scaledIdx : new BinaryExpr(CilOpCodes.Add, scaledIdx, new ConstExpr(off, ValueKind.I4), ValueKind.I4), sz.BaseType);
                    }
                    if (elemExpr is not null)
                    {
                        new AddressExpr(elemExpr).Emit(ctx);
                        return;
                    }
                }
            }
            new AddressExpr(thisArg.Expr).Emit(ctx);
            return;
        }
        if (thisArg.Expr is FrameAddrExpr boxedFa)
        {
            if (TryEmitStackBoxedValue(boxedFa.Offset, out var boxedExpr))
            {
                boxedExpr!.Emit(ctx);
                return;
            }
            // LLVM sometimes passes the stack-frame pointer as a dead placeholder for an unused `this`.
            if (!_shape.IsStatic && _shape.MethodIndex >= 0 && (uint)_shape.MethodIndex < (uint)_md.Methods.Length)
            {
                var selfTd = _md.Methods[_shape.MethodIndex].DeclaringType;
                var calleeTd = _md.Methods[callee.MethodIndex].DeclaringType;
                if (InheritanceChain(selfTd).Contains(calleeTd))
                {
                    ctx.IL.Add(CilOpCodes.Ldarg_0);
                    return;
                }
            }
            ctx.IL.Add(CilOpCodes.Ldnull);
            return;
        }
        if (thisArg.Expr is ConstExpr { Value: 0 }) { ctx.IL.Add(CilOpCodes.Ldnull); return; }
        var decl = _stubs.TypeRefFor(_module, _md.Methods[callee.MethodIndex].DeclaringType)?.ToTypeSignature(false);
        if (decl is not null) Expr.EmitAs(ctx, thisArg.Expr, decl);
        else thisArg.Expr.Emit(ctx);
    }

    private void EmitWasmArg(TypeSignature paramType, WValue arg, bool preserveExisting = true)
    {
        if (paramType is ByReferenceTypeSignature byRef)
        {
            if (arg.Expr is FrameAddrExpr fa)
            {
                if (Expr.KindOf(byRef.BaseType) == ValueKind.Struct)
                    new AddressExpr(StructLValue(fa.Offset, byRef.BaseType, preserveExisting: preserveExisting)).Emit(ctx);
                else
                    ctx.IL.Add(CilOpCodes.Ldloca, ScalarSlot(fa.Offset, WasmOf(Expr.KindOf(byRef.BaseType)), _mem.ValueSize(byRef.BaseType)).Local!);
                return;
            }
            if (arg.Expr is AddressExpr or ArgExpr) { arg.Expr.Emit(ctx); return; }
            new AddressExpr(arg.Expr).Emit(ctx);
            return;
        }
        if (paramType is PointerTypeSignature ptrSig && arg.Expr is FrameAddrExpr ptrFa)
        {
            if (Expr.KindOf(ptrSig.BaseType) == ValueKind.Struct)
                new AddressExpr(StructLValue(ptrFa.Offset, ptrSig.BaseType, preserveExisting: preserveExisting)).Emit(ctx);
            else
                ctx.IL.Add(CilOpCodes.Ldloca, ScalarSlot(ptrFa.Offset, WasmOf(Expr.KindOf(ptrSig.BaseType)), _mem.ValueSize(ptrSig.BaseType)).Local!);
            ctx.IL.Add(CilOpCodes.Conv_U);
            return;
        }
        if (paramType.FullName == "System.RuntimeTypeHandle" && arg.Expr is MarkerExpr { Marker: MarkerKind.Il2CppType, Usage: { Kind: MetadataUsageKind.Il2CppType } tu }
            && _stubs.ToSig(_module, tu.Index) is { } tsig)
        {
            ctx.IL.Add(CilOpCodes.Ldtoken, tsig.ToTypeDefOrRef());
            return;
        }
        if (Expr.KindOf(paramType) == ValueKind.Struct)
        {
            if (arg.Expr is FrameAddrExpr fa) { StructLValue(fa.Offset, paramType, preserveExisting: true).Emit(ctx); return; }
            if (arg.Expr is AddressExpr ae) { ae.Target.Emit(ctx); return; }
            Expr.EmitAs(ctx, arg.Expr, paramType);
            return;
        }
        if (Expr.KindOf(paramType) == ValueKind.Native && arg.Expr is MarkerExpr { Marker: MarkerKind.MethodInfo, Usage: { } u } && FunctionPointer(u) is { } fn)
        {
            ctx.IL.Add(CilOpCodes.Ldftn, fn);
            return;
        }
        if (Expr.KindOf(paramType) == ValueKind.Ref && arg.Expr is FrameAddrExpr boxedFa && TryEmitStackBoxedValue(boxedFa.Offset, out var boxedExpr))
        {
            Expr.EmitAs(ctx, boxedExpr!, paramType);
            return;
        }
        Expr.EmitAs(ctx, arg.Expr, paramType);
    }

    private void StoreReturnBuffer(Expr retPtr, TypeSignature retType)
    {
        if (retPtr is FrameAddrExpr fa && StructLValue(fa.Offset, retType) is LocalExpr le)
        {
            ctx.IL.Add(CilOpCodes.Stloc, le.Local);
            return;
        }
        if (retPtr is AddressExpr { Target: LocalExpr tl })
        {
            ctx.IL.Add(CilOpCodes.Stloc, tl.Local);
            return;
        }
        var tmp = NewLocal(retType);
        ctx.IL.Add(CilOpCodes.Stloc, tmp);
    }

    private bool TryEmitStackBoxedValue(int offset, out Expr? boxed)
    {
        boxed = null;
        if (!_slots.TryGetValue(offset, out var hdr) || hdr.BoxedTypeInfo is not { } typeIdx) return false;
        if (_stubs.ToSig(_module, typeIdx) is not { IsValueType: true } boxSig) return false;
        if (!TryReadFrameValue(offset + 8, boxSig, out var unboxed)) return false;
        Expr.EmitAs(ctx, unboxed!, boxSig);
        ctx.IL.Add(CilOpCodes.Box, boxSig.ToTypeDefOrRef());
        var local = NewLocal(_f.Object);
        ctx.IL.Add(CilOpCodes.Stloc, local);
        boxed = new LocalExpr(local);
        return true;
    }

    private bool TryEmitNewException(string ns, string typeName, out CilLocalVariable local)
    {
        local = null!;
        var fullName = $"{ns}.{typeName}";
        if (!owner.TypeIndex.TryGetValue(fullName, out var td)) return false;
        var exRef = _stubs.TypeRefFor(_module, td);
        if (exRef is null) return false;
        var exSig = exRef.ToTypeSignature(false);
        var hasDefaultCtor = false;
        var def = _md.TypeDefinitions[td];
        for (var mi = 0; mi < def.MethodCount; mi++)
        {
            var mIdx = def.MethodStart + mi;
            if ((uint)mIdx < (uint)_md.Methods.Length
                && _md.Methods[mIdx].ParameterCount == 0
                && _md.GetString(_md.Methods[mIdx].NameIndex) == ".ctor")
            {
                hasDefaultCtor = true;
                break;
            }
        }
        if (!hasDefaultCtor) return false;
        var ctor = new MemberReference(exRef, ".ctor", MethodSignature.CreateInstance(_f.Void));
        ctx.IL.Add(CilOpCodes.Newobj, ctor);
        local = NewLocal(exSig);
        ctx.IL.Add(CilOpCodes.Stloc, local);
        return true;
    }

    private void ReplaceWasmValue(Expr old, Expr replacement)
    {
        foreach (var v in _stack)
            if (ReferenceEquals(v.Expr, old)) v.Expr = replacement;
        foreach (var k in _subst.Where(p => ReferenceEquals(p.Value, old)).Select(p => p.Key).ToList())
            _subst[k] = replacement;
        foreach (var frame in _frames)
        {
            ReplaceDictValue(frame.SavedSubst, old, replacement);
            ReplaceDictValue(frame.ThenEndSubst, old, replacement);
            ReplaceDictValue(frame.BranchSubst, old, replacement);
        }

        static void ReplaceDictValue(Dictionary<int, Expr>? dict, Expr target, Expr repl)
        {
            if (dict is null || dict.Count == 0) return;
            List<int>? hits = null;
            foreach (var (k, v) in dict)
                if (ReferenceEquals(v, target)) (hits ??= []).Add(k);
            if (hits is not null)
                foreach (var k in hits) dict[k] = repl;
        }
    }

    private IMethodDescriptor? DelegateCtorFor(NewObjExpr obj, IMethodDescriptor resolved)
    {
        if (resolved.Signature is not MethodSignature { ParameterTypes.Count: 2 } sig
            || sig.ParameterTypes[0].ElementType != AsmResolver.PE.DotNet.Metadata.Tables.ElementType.Object
            || sig.ParameterTypes[1].ElementType != AsmResolver.PE.DotNet.Metadata.Tables.ElementType.I) return null;
        if (resolved.DeclaringType is { } dt && dt.FullName == obj.Type.FullName) return null;
        return new MemberReference(obj.Type.ToTypeDefOrRef(), ".ctor", sig);
    }

    private IMethodDescriptor? FunctionPointer(MetadataUsage u) => u.Kind switch
    {
        MetadataUsageKind.MethodDef => _stubs.MethodRefFor(_module, u.Index),
        MetadataUsageKind.MethodRef when (uint)u.Index < (uint)_reg.MethodSpecs.Count =>
            _stubs.MethodRefFor(_module, _reg.MethodSpecs[u.Index].MethodDefinitionIndex, u.Index),
        _ => null,
    };

    private void EmitNativeFallback(string name, WValue[] args, WasmFuncType ft)
    {
        Unresolved++;
        ctx.IL.Add(CilOpCodes.Ldstr, name);
        for (var i = 0; i < 4; i++)
        {
            if (i < args.Length && !args[i].Expr.IsMarker && args[i].Expr is not FrameAddrExpr)
                Expr.EmitAs(ctx, args[i].Expr, _f.Int64);
            else
                ctx.IL.Add(CilOpCodes.Ldc_I8, 0L);
        }
        ctx.IL.Add(CilOpCodes.Call, ctx.Intrinsics.CallNative);
        if (ft.ResultCount > 0)
        {
            var res = NewLocal(_f.Int64);
            ctx.IL.Add(CilOpCodes.Stloc, res);
            var rw = ft.Result(0);
            var localExpr = new LocalExpr(res);
            Push(rw == TI64 ? localExpr : new ConvExpr(localExpr, TypeOf(rw)), rw);
        }
        else
        {
            ctx.IL.Add(CilOpCodes.Pop);
        }
    }

    private Expr UsageExpr(MetadataUsage u) => u.Kind switch
    {
        MetadataUsageKind.StringLiteral => new StringExpr(_md.GetStringLiteral(u.Index), _f.String),
        MetadataUsageKind.TypeInfo or MetadataUsageKind.Il2CppType => new MarkerExpr(
            u.Kind == MetadataUsageKind.TypeInfo ? MarkerKind.TypeInfo : MarkerKind.Il2CppType,
            _reg.TryGetType(u.Index, out var t) ? owner.Symbolizer.Names.ResolveTypeDefIndex(t) : -1,
            owner.Symbolizer.DescribeUsage(u), usage: u),
        MetadataUsageKind.FieldInfo or MetadataUsageKind.FieldRva => new MarkerExpr(MarkerKind.FieldInfo, u.Index, owner.Symbolizer.DescribeUsage(u), usage: u),
        _ => new MarkerExpr(MarkerKind.MethodInfo, u.Index, owner.Symbolizer.DescribeUsage(u), usage: u),
    };

    private WValue[] PopArgs(int count)
    {
        var args = new WValue[count];
        for (var i = count - 1; i >= 0; i--) args[i] = Pop();
        return args;
    }

    private static int OpInt(in WasmInstruction ins) => Convert.ToInt32(ins.Operands[0]);
    private static long OpLong(in WasmInstruction ins) => Convert.ToInt64(ins.Operands[0]);
    private static ulong OpUlong(in WasmInstruction ins) => Convert.ToUInt64(ins.Operands[0]);

    private sealed class ShiftExpr(CilOpCode op, Expr value, Expr amount, bool is64) : Expr
    {
        public override ValueKind Kind => is64 ? ValueKind.I8 : ValueKind.I4;
        public override void Emit(EmitContext ctx)
        {
            EmitAs(ctx, value, is64 ? ctx.Module.CorLibTypeFactory.Int64 : ctx.Module.CorLibTypeFactory.Int32);
            EmitAs(ctx, amount, ctx.Module.CorLibTypeFactory.Int32);
            ctx.IL.Add(op);
        }
    }

    private sealed class SignExtendExpr(Expr operand, CilOpCode narrowOp, ValueKind resultKind) : Expr
    {
        public override ValueKind Kind => resultKind;
        public override void Emit(EmitContext ctx)
        {
            operand.Emit(ctx);
            ctx.IL.Add(narrowOp);
            if (resultKind == ValueKind.I8) ctx.IL.Add(CilOpCodes.Conv_I8);
        }
    }

    private void EmitSignExtend(CilOpCode narrowOp, ValueKind resultKind, byte wasm, int bits)
    {
        var v = Pop();
        if (v.Expr is ConstExpr c)
        {
            long val = bits switch
            {
                8 => unchecked((sbyte)c.Value),
                16 => unchecked((short)c.Value),
                _ => unchecked((int)c.Value),
            };
            Push(new ConstExpr(val, resultKind), wasm);
            return;
        }
        Push(new SignExtendExpr(v.Expr, narrowOp, resultKind), wasm);
    }

    private void EmitRotate(bool is64, bool left)
    {
        var cnt = Pop();
        var val = Pop();
        var bits = is64 ? 64 : 32;
        var mask = bits - 1;
        var kind = is64 ? ValueKind.I8 : ValueKind.I4;
        var wasm = is64 ? TI64 : TI32;

        if (val.Expr is ConstExpr vc && cnt.Expr is ConstExpr cc)
        {
            var s = unchecked((int)cc.Value) & mask;
            if (!is64)
            {
                var u = unchecked((uint)vc.Value);
                var r = left ? (u << s) | (u >> ((32 - s) & 31)) : (u >> s) | (u << ((32 - s) & 31));
                Push(new ConstExpr(unchecked((int)r), ValueKind.I4), TI32);
            }
            else
            {
                var u = unchecked((ulong)vc.Value);
                var r = left ? (u << s) | (u >> ((64 - s) & 63)) : (u >> s) | (u << ((64 - s) & 63));
                Push(new ConstExpr(unchecked((long)r), ValueKind.I8), TI64);
            }
            return;
        }

        var vExpr = SpillIfImpure(As(val, kind), is64 ? _f.UInt64 : _f.UInt32);
        var mainOp = left ? CilOpCodes.Shl : CilOpCodes.Shr_Un;
        var invOp = left ? CilOpCodes.Shr_Un : CilOpCodes.Shl;

        if (cnt.Expr is ConstExpr cc2)
        {
            var s = unchecked((int)cc2.Value) & mask;
            if (s == 0) { Push(vExpr, wasm); return; }
            var loShift = new ShiftExpr(mainOp, vExpr, new ConstExpr(s, ValueKind.I4), is64);
            var hiShift = new ShiftExpr(invOp, vExpr, new ConstExpr(bits - s, ValueKind.I4), is64);
            Push(new BinaryExpr(CilOpCodes.Or, loShift, hiShift, kind), wasm);
            return;
        }

        var sExpr = SpillIfImpure(new BinaryExpr(CilOpCodes.And, As(cnt, ValueKind.I4), new ConstExpr(mask, ValueKind.I4), ValueKind.I4), _f.Int32);
        var invExpr = new BinaryExpr(CilOpCodes.And, new BinaryExpr(CilOpCodes.Sub, new ConstExpr(bits, ValueKind.I4), sExpr, ValueKind.I4), new ConstExpr(mask, ValueKind.I4), ValueKind.I4);
        var aShift = new ShiftExpr(mainOp, vExpr, sExpr, is64);
        var bShift = new ShiftExpr(invOp, vExpr, invExpr, is64);
        Push(new BinaryExpr(CilOpCodes.Or, aShift, bShift, kind), wasm);
    }

    private void EmitBitCount(WasmMnemonic op)
    {
        var is64 = op is WasmMnemonic.I64Clz or WasmMnemonic.I64Ctz or WasmMnemonic.I64PopCnt;
        var v = Pop();
        if (v.Expr is ConstExpr c)
        {
            if (is64)
            {
                var u = unchecked((ulong)c.Value);
                var n = op switch
                {
                    WasmMnemonic.I64Clz => System.Numerics.BitOperations.LeadingZeroCount(u),
                    WasmMnemonic.I64Ctz => System.Numerics.BitOperations.TrailingZeroCount(u),
                    _ => System.Numerics.BitOperations.PopCount(u),
                };
                Push(new ConstExpr(n, ValueKind.I8), TI64);
            }
            else
            {
                var u = unchecked((uint)c.Value);
                var n = op switch
                {
                    WasmMnemonic.I32Clz => System.Numerics.BitOperations.LeadingZeroCount(u),
                    WasmMnemonic.I32Ctz => System.Numerics.BitOperations.TrailingZeroCount(u),
                    _ => System.Numerics.BitOperations.PopCount(u),
                };
                Push(new ConstExpr(n, ValueKind.I4), TI32);
            }
            return;
        }

        var uType = is64 ? _f.UInt64 : _f.UInt32;
        var uLocal = NewLocal(uType);
        var cntLocal = NewLocal(_f.Int32);
        Expr.EmitAs(ctx, v.Expr, uType);
        ctx.IL.Add(CilOpCodes.Stloc, uLocal);

        var loopHead = new CilInstructionLabel();
        var loopCheck = new CilInstructionLabel();
        var doneLabel = new CilInstructionLabel();

        if (op is WasmMnemonic.I32Clz or WasmMnemonic.I64Clz)
        {
            ctx.IL.Add(CilOpCodes.Ldc_I4, is64 ? 64 : 32);
            ctx.IL.Add(CilOpCodes.Stloc, cntLocal);
            ctx.IL.Add(CilOpCodes.Br, loopCheck);
            loopHead.Instruction = ctx.IL.Add(CilOpCodes.Ldloc, uLocal);
            ctx.IL.Add(CilOpCodes.Ldc_I4_1);
            ctx.IL.Add(CilOpCodes.Shr_Un);
            ctx.IL.Add(CilOpCodes.Stloc, uLocal);
            ctx.IL.Add(CilOpCodes.Ldloc, cntLocal);
            ctx.IL.Add(CilOpCodes.Ldc_I4_1);
            ctx.IL.Add(CilOpCodes.Sub);
            ctx.IL.Add(CilOpCodes.Stloc, cntLocal);
            loopCheck.Instruction = ctx.IL.Add(CilOpCodes.Ldloc, uLocal);
            ctx.IL.Add(CilOpCodes.Brtrue, loopHead);
        }
        else if (op is WasmMnemonic.I32Ctz or WasmMnemonic.I64Ctz)
        {
            var nonZero = new CilInstructionLabel();
            ctx.IL.Add(CilOpCodes.Ldloc, uLocal);
            ctx.IL.Add(CilOpCodes.Brtrue, nonZero);
            ctx.IL.Add(CilOpCodes.Ldc_I4, is64 ? 64 : 32);
            ctx.IL.Add(CilOpCodes.Stloc, cntLocal);
            ctx.IL.Add(CilOpCodes.Br, doneLabel);
            nonZero.Instruction = ctx.IL.Add(CilOpCodes.Ldc_I4_0);
            ctx.IL.Add(CilOpCodes.Stloc, cntLocal);
            ctx.IL.Add(CilOpCodes.Br, loopCheck);
            loopHead.Instruction = ctx.IL.Add(CilOpCodes.Ldloc, uLocal);
            ctx.IL.Add(CilOpCodes.Ldc_I4_1);
            ctx.IL.Add(CilOpCodes.Shr_Un);
            ctx.IL.Add(CilOpCodes.Stloc, uLocal);
            ctx.IL.Add(CilOpCodes.Ldloc, cntLocal);
            ctx.IL.Add(CilOpCodes.Ldc_I4_1);
            ctx.IL.Add(CilOpCodes.Add);
            ctx.IL.Add(CilOpCodes.Stloc, cntLocal);
            loopCheck.Instruction = ctx.IL.Add(CilOpCodes.Ldloc, uLocal);
            if (is64) ctx.IL.Add(CilOpCodes.Ldc_I8, 1L);
            else ctx.IL.Add(CilOpCodes.Ldc_I4_1);
            ctx.IL.Add(CilOpCodes.And);
            ctx.IL.Add(CilOpCodes.Brfalse, loopHead);
            doneLabel.Instruction = ctx.IL.Add(CilOpCodes.Nop);
        }
        else
        {
            ctx.IL.Add(CilOpCodes.Ldc_I4_0);
            ctx.IL.Add(CilOpCodes.Stloc, cntLocal);
            ctx.IL.Add(CilOpCodes.Br, loopCheck);
            loopHead.Instruction = ctx.IL.Add(CilOpCodes.Ldloc, uLocal);
            ctx.IL.Add(CilOpCodes.Ldloc, uLocal);
            if (is64) ctx.IL.Add(CilOpCodes.Ldc_I8, 1L);
            else ctx.IL.Add(CilOpCodes.Ldc_I4_1);
            ctx.IL.Add(CilOpCodes.Sub);
            ctx.IL.Add(CilOpCodes.And);
            ctx.IL.Add(CilOpCodes.Stloc, uLocal);
            ctx.IL.Add(CilOpCodes.Ldloc, cntLocal);
            ctx.IL.Add(CilOpCodes.Ldc_I4_1);
            ctx.IL.Add(CilOpCodes.Add);
            ctx.IL.Add(CilOpCodes.Stloc, cntLocal);
            loopCheck.Instruction = ctx.IL.Add(CilOpCodes.Ldloc, uLocal);
            ctx.IL.Add(CilOpCodes.Brtrue, loopHead);
        }

        Expr res = is64 ? new ConvExpr(new LocalExpr(cntLocal), _f.Int64) : new LocalExpr(cntLocal);
        Push(res, is64 ? TI64 : TI32);
    }

    private void EmitCopySign(byte wasm)
    {
        var sign = Pop();
        var mag = Pop();
        var isSingle = wasm == TF32;
        var type = isSingle ? _f.Single : _f.Double;
        var kind = isSingle ? ValueKind.R4 : ValueKind.R8;

        if (mag.Expr is FloatExpr mf && sign.Expr is FloatExpr sf)
        {
            var res = isSingle
                ? MathF.CopySign((float)mf.Value, (float)sf.Value)
                : Math.CopySign(mf.Value, sf.Value);
            Push(new FloatExpr(res, isSingle), wasm);
            return;
        }

        var magExpr = SpillIfImpure(As(mag, kind), type);
        var absExpr = new MathCallExpr("Abs", type, magExpr);
        if (sign.Expr is FloatExpr sfConst)
        {
            var neg = isSingle ? float.IsNegative((float)sfConst.Value) : double.IsNegative(sfConst.Value);
            Push(neg ? new UnaryExpr(CilOpCodes.Neg, absExpr) : absExpr, wasm);
            return;
        }
        var signExpr = As(sign, kind);
        var zero = new FloatExpr(0.0, isSingle);
        Push(new CondSelectExpr(new CompareExpr(Condition.Lt, signExpr, zero), new UnaryExpr(CilOpCodes.Neg, absExpr), absExpr, type), wasm);
    }

    private void EmitMemoryCopy()
    {
        var len = Pop();
        var src = Pop();
        var dst = Pop();
        if (len.Expr is ConstExpr lc && lc.Value is >= 0 and <= 256)
        {
            var n = (int)lc.Value;
            if (n == 0 || dst.Expr is ConstExpr) return;
            var ok = true;
            var off = 0;
            for (; off + 4 <= n; off += 4)
            {
                var chunk = LoadFrom(src, 4, off);
                if (chunk is null || !StoreTo(dst.WithDisp(off), 4, new WValue(chunk, WasmOf(chunk.Kind))))
                {
                    ok = false;
                    break;
                }
            }
            for (; ok && off < n; off++)
            {
                var b = LoadFrom(src, 1, off);
                if (b is null || !StoreTo(dst.WithDisp(off), 1, new WValue(b, TI32)))
                {
                    ok = false;
                    break;
                }
            }
            if (ok) return;
        }
        ctx.IL.Add(CilOpCodes.Ldstr, $"memory.copy({dst.Expr.Describe()}, {src.Expr.Describe()}, {len.Expr.Describe()})");
        ctx.IL.Add(CilOpCodes.Call, ctx.Intrinsics.Stmt);
    }

    private void EmitMemoryFill()
    {
        var len = Pop();
        var val = Pop();
        var dst = Pop();
        if (len.Expr is ConstExpr lc && lc.Value is >= 0 and <= 256 && val.Expr is ConstExpr vc)
        {
            var n = (int)lc.Value;
            if (n == 0 || dst.Expr is ConstExpr) return;
            var byteVal = (byte)(vc.Value & 0xFF);
            var wordVal = unchecked((int)(byteVal * 0x01010101u));
            var ok = true;
            var off = 0;
            for (; off + 4 <= n; off += 4)
            {
                if (!StoreTo(dst.WithDisp(off), 4, new WValue(new ConstExpr(wordVal, ValueKind.I4), TI32)))
                {
                    ok = false;
                    break;
                }
            }
            for (; ok && off < n; off++)
            {
                if (!StoreTo(dst.WithDisp(off), 1, new WValue(new ConstExpr(byteVal, ValueKind.I4), TI32)))
                {
                    ok = false;
                    break;
                }
            }
            if (ok) return;
        }
        ctx.IL.Add(CilOpCodes.Ldstr, $"memory.fill({dst.Expr.Describe()}, {val.Expr.Describe()}, {len.Expr.Describe()})");
        ctx.IL.Add(CilOpCodes.Call, ctx.Intrinsics.Stmt);
    }
}
