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
    // ------------------------------------------------------------------ Specialized ARMv7 IR expressions

    private sealed class Pair64Expr(Expr low, Expr high) : Expr
    {
        public Expr Low => low;
        public Expr High => high;
        public override ValueKind Kind => ValueKind.I8;
        public override void Emit(EmitContext ctx)
        {
            EmitAs(ctx, low, ctx.Module.CorLibTypeFactory.UInt32);
            ctx.IL.Add(CilOpCodes.Conv_U8);
            EmitAs(ctx, high, ctx.Module.CorLibTypeFactory.UInt32);
            ctx.IL.Add(CilOpCodes.Conv_U8);
            ctx.IL.Add(CilOpCodes.Ldc_I4, 32);
            ctx.IL.Add(CilOpCodes.Shl);
            ctx.IL.Add(CilOpCodes.Or);
        }
        public override string Describe() => $"(({high.Describe()} << 32) | {low.Describe()})";
    }

    private sealed class Half64Expr(Expr source, bool isHigh) : Expr
    {
        public Expr Source => source;
        public bool IsHigh => isHigh;
        public override ValueKind Kind => ValueKind.I4;
        public override void Emit(EmitContext ctx)
        {
            EmitAs(ctx, source, ctx.Module.CorLibTypeFactory.UInt64);
            if (isHigh)
            {
                ctx.IL.Add(CilOpCodes.Ldc_I4, 32);
                ctx.IL.Add(CilOpCodes.Shr_Un);
            }
            ctx.IL.Add(CilOpCodes.Conv_U4);
        }
        public override string Describe() => isHigh ? $"(uint)({source.Describe()} >> 32)" : $"(uint){source.Describe()}";
    }

    private sealed class PairToDoubleExpr(Expr low, Expr high) : Expr
    {
        public Expr Low => low;
        public Expr High => high;
        public override ValueKind Kind => ValueKind.R8;
        public override void Emit(EmitContext ctx)
        {
            EmitAs(ctx, low, ctx.Module.CorLibTypeFactory.UInt32);
            ctx.IL.Add(CilOpCodes.Conv_U8);
            EmitAs(ctx, high, ctx.Module.CorLibTypeFactory.UInt32);
            ctx.IL.Add(CilOpCodes.Conv_U8);
            ctx.IL.Add(CilOpCodes.Ldc_I4, 32);
            ctx.IL.Add(CilOpCodes.Shl);
            ctx.IL.Add(CilOpCodes.Or);
            ctx.IL.Add(CilOpCodes.Conv_I8);
            var bitConv = new TypeReference(ctx.Module.CorLibTypeFactory.CorLibScope, "System", "BitConverter");
            var mr = new MemberReference(bitConv, "Int64BitsToDouble",
                MethodSignature.CreateStatic(ctx.Module.CorLibTypeFactory.Double, [ctx.Module.CorLibTypeFactory.Int64]));
            ctx.IL.Add(CilOpCodes.Call, mr);
        }
        public override string Describe() => $"Int64BitsToDouble({low.Describe()}, {high.Describe()})";
    }

    private sealed class DoubleToHalfExpr(Expr dbl, bool isHigh) : Expr
    {
        public Expr Source => dbl;
        public bool IsHigh => isHigh;
        public override ValueKind Kind => ValueKind.I4;
        public override void Emit(EmitContext ctx)
        {
            EmitAs(ctx, dbl, ctx.Module.CorLibTypeFactory.Double);
            var bitConv = new TypeReference(ctx.Module.CorLibTypeFactory.CorLibScope, "System", "BitConverter");
            var mr = new MemberReference(bitConv, "DoubleToInt64Bits",
                MethodSignature.CreateStatic(ctx.Module.CorLibTypeFactory.Int64, [ctx.Module.CorLibTypeFactory.Double]));
            ctx.IL.Add(CilOpCodes.Call, mr);
            if (isHigh)
            {
                ctx.IL.Add(CilOpCodes.Conv_U8);
                ctx.IL.Add(CilOpCodes.Ldc_I4, 32);
                ctx.IL.Add(CilOpCodes.Shr_Un);
            }
            ctx.IL.Add(CilOpCodes.Conv_U4);
        }
        public override string Describe() => isHigh ? $"hi({dbl.Describe()})" : $"lo({dbl.Describe()})";
    }

    private sealed class Array2DElementPtrExpr(Expr array, Expr idx0, Expr idx1, TypeSignature elemType) : Expr
    {
        public Expr Array => array;
        public Expr Idx0 => idx0;
        public Expr Idx1 => idx1;
        public TypeSignature ElemType => elemType;
        public override ValueKind Kind => ValueKind.Native;
        public override TypeSignature Type => elemType.MakeByReferenceType();
        public override void Emit(EmitContext ctx)
        {
            array.Emit(ctx);
            EmitAs(ctx, idx0, ctx.Module.CorLibTypeFactory.Int32);
            EmitAs(ctx, idx1, ctx.Module.CorLibTypeFactory.Int32);
            var arrSig = array.Type as ArrayTypeSignature ?? new ArrayTypeSignature(elemType, 2);
            var mr = new MemberReference(new TypeSpecification(arrSig), "Address",
                MethodSignature.CreateInstance(elemType.MakeByReferenceType(), [ctx.Module.CorLibTypeFactory.Int32, ctx.Module.CorLibTypeFactory.Int32]));
            ctx.IL.Add(CilOpCodes.Call, mr);
        }
        public override string Describe() => $"&{array.Describe()}[{idx0.Describe()}, {idx1.Describe()}]";
    }

    private sealed class Array2DGetExpr(Expr array, Expr idx0, Expr idx1, TypeSignature elemType) : Expr
    {
        public override ValueKind Kind => KindOf(elemType);
        public override TypeSignature Type => elemType;
        public override void Emit(EmitContext ctx)
        {
            array.Emit(ctx);
            EmitAs(ctx, idx0, ctx.Module.CorLibTypeFactory.Int32);
            EmitAs(ctx, idx1, ctx.Module.CorLibTypeFactory.Int32);
            var arrSig = array.Type as ArrayTypeSignature ?? new ArrayTypeSignature(elemType, 2);
            var mr = new MemberReference(new TypeSpecification(arrSig), "Get",
                MethodSignature.CreateInstance(elemType, [ctx.Module.CorLibTypeFactory.Int32, ctx.Module.CorLibTypeFactory.Int32]));
            ctx.IL.Add(CilOpCodes.Call, mr);
        }
        public override string Describe() => $"{array.Describe()}[{idx0.Describe()}, {idx1.Describe()}]";
    }

}
