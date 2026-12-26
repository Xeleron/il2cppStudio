using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Iced.Intel;

namespace Il2CppStudio.Core.Lifting;

/// <summary>Emits the CIL return for a native <c>ret</c>: RAX / XMM0 / the hidden return-buffer local, or void.</summary>
public sealed class ReturnEmitter(MethodShape shape, RegisterTracker regs, EntryState entry, MemoryResolver? mem = null)
{
    internal TypeSignature ReturnType => shape.ReturnType;
    internal ValueKind? ScalarFloatKind => MethodShape.IsFloat(shape.ReturnType) ? Expr.KindOf(shape.ReturnType) : null;

    public void Emit(EmitContext ctx)
    {
        var type = shape.ReturnType;
        var kind = Expr.KindOf(type);
        if (kind == ValueKind.Void) { ctx.IL.Add(CilOpCodes.Ret); return; }
        if (shape.HasReturnBuffer && entry.ReturnBuffer is { } buffer)
        {
            ctx.IL.Add(CilOpCodes.Ldloc, buffer);
            ctx.IL.Add(CilOpCodes.Ret);
            return;
        }
        if (ArgumentLocations.Abi == NativeAbi.SysV && kind == ValueKind.Struct && mem is not null)
        {
            var retRegs = MethodShape.SysVReturnRegs(type, mem);
            if (retRegs.Length > 0)
            {
                var chunks = retRegs.Select(r => regs.Get(r)).ToList();
                CallEmitter.EmitStructFromChunks(ctx, type, chunks, mem, regs);
                ctx.IL.Add(CilOpCodes.Ret);
                return;
            }
        }
        Expr value;
        if (ArgumentLocations.Abi == NativeAbi.Win32 && MethodShape.IsFloat(type))
            value = regs.TryGet(Register.ST0, out var st) ? st : regs.Get(Register.XMM0);
        else
            value = regs.Get(MethodShape.IsFloat(type) ? Register.XMM0 : Register.RAX);
        if (ArgumentLocations.Abi == NativeAbi.Win32 && kind == ValueKind.Struct && mem is not null
            && mem.ValueSize(type) == 8 && regs.TryGet(Register.RDX, out var hi32))
        {
            value = new PackedIntsExpr(regs.Get(Register.RAX), hi32);
        }
        if (ArgumentLocations.Abi != NativeAbi.SysV && kind == ValueKind.Struct && mem is not null
            && (value is PackedFloatsExpr or PackedIntsExpr or PackedBytesExpr or ConstExpr) && mem.ValueSize(type) <= 8
            && (value.Type is null || !SignatureComparer.Default.Equals(value.Type, type)))
        {
            CallEmitter.EmitStructFromChunks(ctx, type, [value], mem, regs);
            ctx.IL.Add(CilOpCodes.Ret);
            return;
        }
        // bool returns arrive in AL; narrow before converting.
        if (kind == ValueKind.I4 && value.Kind == ValueKind.I8) value = new ConvExpr(value, ctx.Module.CorLibTypeFactory.Int32);
        if (type is GenericParameterSignature gp && value is ConstExpr { Value: 0 })
        {
            var tmp = regs.NewLocal(gp);
            ctx.IL.Add(CilOpCodes.Ldloca, tmp);
            ctx.IL.Add(CilOpCodes.Initobj, Expr.TypeToken(gp));
            ctx.IL.Add(CilOpCodes.Ldloc, tmp);
            ctx.IL.Add(CilOpCodes.Ret);
            return;
        }
        // A byref return whose value is already an address (ldflda/ldloca form) is emitted
        // directly: converting it would box the address and reinterpret it as a value.
        if (type is ByReferenceTypeSignature && value is AddressExpr)
        {
            value.Emit(ctx);
            ctx.IL.Add(CilOpCodes.Ret);
            return;
        }
        Expr.EmitAs(ctx, value, type);
        ctx.IL.Add(CilOpCodes.Ret);
    }

    /// <summary>Safety net when control can fall off the end: return a default value.
    /// The marker is omitted only when the end position is provably unreachable
    /// (<see cref="CilEndReachability"/>): the default return is then dead code
    /// completing the body, not a claim about lifted control flow.</summary>
    public void EmitDefault(EmitContext ctx, bool marker = true)
    {
        if (marker)
        {
            ctx.IL.Add(CilOpCodes.Ldstr, "unlifted-body: control reaches the end of the lifted body");
            ctx.IL.Add(CilOpCodes.Call, ctx.Intrinsics.Stmt);
        }
        var type = shape.ReturnType;
        if (type is ByReferenceTypeSignature byRef)
        {
            var tmp = regs.NewLocal(byRef.BaseType);
            ctx.IL.Add(CilOpCodes.Ldloca, tmp);
            ctx.IL.Add(CilOpCodes.Ret);
            return;
        }
        switch (Expr.KindOf(type))
        {
            case ValueKind.Void: break;
            case ValueKind.I4: ctx.IL.Add(CilOpCodes.Ldc_I4_0); break;
            case ValueKind.I8: ctx.IL.Add(CilOpCodes.Ldc_I8, 0L); break;
            case ValueKind.R4: ctx.IL.Add(CilOpCodes.Ldc_R4, 0f); break;
            case ValueKind.R8: ctx.IL.Add(CilOpCodes.Ldc_R8, 0d); break;
            case ValueKind.Ref: ctx.IL.Add(CilOpCodes.Ldnull); break;
            default:
                var temp = regs.NewLocal(type);
                ctx.IL.Add(CilOpCodes.Ldloc, temp);
                break;
        }
        ctx.IL.Add(CilOpCodes.Ret);
    }
}
