using AsmResolver;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;

namespace Il2CppStudio.Core.Lifting;

internal static class RvaArrayInitializer
{
    private const int MaxBytes = 32;
    private const int MaxLookback = 64;

    internal static bool TryEmit(EmitContext ctx, IMethodDescriptor target, int argumentStart)
    {
        var il = ctx.IL;
        if (target.Name != "InitializeArray" || il.Count != argumentStart + 2
            || target.Signature is not { HasThis: false, GenericParameterCount: 0,
                ReturnType.ElementType: ElementType.Void, ParameterTypes: [var arrayType, var handleType] }
            || !IsCorLibType(ctx, target.DeclaringType, "System.Runtime.CompilerServices.RuntimeHelpers")
            || !IsCorLibType(ctx, arrayType, "System.Array")
            || !IsCorLibType(ctx, handleType, "System.RuntimeFieldHandle")
            || il[argumentStart] is not { OpCode.Code: CilCode.Ldloc, Operand: CilLocalVariable local }
            || local.VariableType is not SzArrayTypeSignature { BaseType.ElementType: ElementType.U1 }
            || il[argumentStart + 1] is not { OpCode.Code: CilCode.Ldtoken,
                Operand: FieldDefinition { IsStatic: true, HasFieldRva: true, FieldRva: DataSegment { Data: var bytes } } }
            || bytes.Length is 0 or > MaxBytes
            || !HasSeparatedAllocation(ctx, argumentStart, local, bytes.Length))
            return false;

        il.RemoveAt(argumentStart + 1);
        for (var index = 0; index < bytes.Length; index++)
        {
            if (index != 0) il.Add(CilOpCodes.Ldloc, local);
            il.Add(CilInstruction.CreateLdcI4(index));
            il.Add(CilInstruction.CreateLdcI4(bytes[index]));
            il.Add(CilOpCodes.Stelem_I1);
        }
        return true;
    }

    private static bool IsCorLibType(EmitContext ctx, ITypeDescriptor? type, string fullName) =>
        type?.FullName == fullName
        && SignatureComparer.Default.Equals(type.Scope, ctx.Module.CorLibTypeFactory.CorLibScope);

    private static bool HasSeparatedAllocation(EmitContext ctx, int argumentStart, CilLocalVariable local, int length)
    {
        var il = ctx.IL;
        for (var index = argumentStart - 1; index >= Math.Max(2, argumentStart - MaxLookback); index--)
        {
            var instruction = il[index];
            if (instruction.OpCode.Code == CilCode.Nop || instruction.OpCode.FlowControl is
                CilFlowControl.Branch or CilFlowControl.ConditionalBranch or CilFlowControl.Return or CilFlowControl.Throw)
                return false;
            if (!ReferenceEquals(instruction.Operand, local)) continue;
            return index < argumentStart - 1 && instruction.OpCode.Code == CilCode.Stloc
                && il[index - 1] is { OpCode.Code: CilCode.Newarr, Operand: ITypeDefOrRef elementType }
                && SignatureComparer.Default.Equals(elementType, Expr.TypeToken(ctx.Module.CorLibTypeFactory.Byte))
                && il[index - 2].IsLdcI4() && il[index - 2].GetLdcI4Constant() == length;
        }
        return false;
    }
}
