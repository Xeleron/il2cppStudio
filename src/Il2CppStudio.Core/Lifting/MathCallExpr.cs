using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;

namespace Il2CppStudio.Core.Lifting;

/// <summary>Call to a System.Math method (Sqrt, Abs, Max, Min) reconstructed from a native instruction or CRT call.</summary>
public sealed class MathCallExpr(string name, TypeSignature type, params Expr[] args) : Expr
{
    public string Name => name;
    public IReadOnlyList<Expr> Args => args;

    /// <summary>
    /// For Round only: emit Math.Round(x, MidpointRounding.AwayFromZero) (C round semantics,
    /// ties away from zero) instead of the default banker's rounding (ties to even, which is
    /// what SSE roundsd mode 0, ARM FRINTN/FCVTNS and Wasm nearest actually compute).
    /// </summary>
    public bool RoundAwayFromZero { get; init; }

    public override TypeSignature Type => type;
    public override ValueKind Kind => KindOf(type);
    public override string Describe() => $"Math.{name}(…)";

    public override void Emit(EmitContext ctx)
    {
        foreach (var a in args) EmitAs(ctx, a, type, numeric: true);
        var module = ctx.Module;
        var math = new TypeReference(module, module.CorLibTypeFactory.CorLibScope, "System", "Math");
        if (RoundAwayFromZero)
        {
            // MidpointRounding.AwayFromZero == 1.
            ctx.IL.Add(CilOpCodes.Ldc_I4_1);
            var mode = new TypeReference(module, module.CorLibTypeFactory.CorLibScope, "System", "MidpointRounding")
                .ToTypeSignature(true);
            var sig = MethodSignature.CreateStatic(type, [type, mode]);
            ctx.IL.Add(CilOpCodes.Call, new MemberReference(math, name, sig));
            return;
        }
        var plainSig = MethodSignature.CreateStatic(type, Enumerable.Repeat(type, args.Length));
        ctx.IL.Add(CilOpCodes.Call, new MemberReference(math, name, plainSig));
    }
}

/// <summary>
/// Call to System.Numerics.BitOperations reconstructed from a bit-count
/// instruction. The instruction and the API agree exactly, including the
/// zero-input result (operand width for leading/trailing zero count).
/// </summary>
public sealed class BitOperationExpr(string name, TypeSignature operandType, TypeSignature resultType, Expr operand) : Expr
{
    public string Name => name;
    public Expr Operand => operand;
    public override TypeSignature Type => resultType;
    public override ValueKind Kind => ValueKind.I4;
    public override string Describe() => $"BitOperations.{name}(…)";

    public override void Emit(EmitContext ctx)
    {
        EmitAs(ctx, operand, operandType, numeric: true);
        var module = ctx.Module;
        var type = new TypeReference(module, module.CorLibTypeFactory.CorLibScope,
            "System.Numerics", "BitOperations");
        var sig = MethodSignature.CreateStatic(module.CorLibTypeFactory.Int32, [operandType]);
        ctx.IL.Add(CilOpCodes.Call, new MemberReference(type, name, sig));
    }
}

/// <summary>
/// High half of a full 64x64 multiply (<c>mul</c>/<c>imul</c> one-operand form,
/// RDX result), emitted as <c>Math.BigMul(a, b, out _)</c>: exact for both
/// signed and unsigned operands, where a wrapping 64-bit multiply would
/// silently drop the high bits the native instruction computed.
/// </summary>
public sealed class MulHiExpr(Expr left, Expr right, bool signed, TypeSignature type) : Expr
{
    public Expr Left => left;
    public Expr Right => right;
    public bool Signed => signed;
    public override TypeSignature Type => type;
    public override ValueKind Kind => ValueKind.I8;
    public override string Describe() => $"mulhi({left.Describe()}, {right.Describe()})";

    public override void Emit(EmitContext ctx)
    {
        var module = ctx.Module;
        var f = module.CorLibTypeFactory;
        EmitAs(ctx, left, type, numeric: true);
        EmitAs(ctx, right, type, numeric: true);
        var low = ctx.NewLocal?.Invoke(type)
            ?? throw new InvalidOperationException("MulHiExpr emission needs a local allocator");
        ctx.IL.Add(CilOpCodes.Ldloca, low);
        var math = new TypeReference(module, f.CorLibScope, "System", "Math");
        var sig = MethodSignature.CreateStatic(type,
            [type, type, new ByReferenceTypeSignature(type)]);
        ctx.IL.Add(CilOpCodes.Call, new MemberReference(math, "BigMul", sig));
    }
}
