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
