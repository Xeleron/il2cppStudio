using ICSharpCode.Decompiler.IL;
using ICSharpCode.Decompiler.IL.Transforms;
using ICSharpCode.Decompiler.TypeSystem;

namespace Il2CppStudio.Core.Decompilation;

internal sealed class ReferenceNullComparisons : IILTransform
{
    public void Run(ILFunction function, ILTransformContext context)
    {
        var objectType = context.TypeSystem.FindType(KnownTypeCode.Object);
        foreach (var comparison in function.Descendants.OfType<Comp>())
        {
            if (comparison.InputType != StackType.Obj || comparison.IsLifted
                || comparison.Kind is not (ComparisonKind.Equality or ComparisonKind.Inequality))
                continue;

            var nullIsLeft = comparison.Left is LdNull;
            var operand = nullIsLeft ? comparison.Right
                : comparison.Right is LdNull ? comparison.Left : null;
            if (operand is null or LdNull or IsInst)
                continue;

            var type = operand switch
            {
                LdLoc local => local.Variable.Type,
                LdObj load => load.Type,
                NewObj constructor => constructor.Method.DeclaringType,
                CallInstruction call => call.Method.ReturnType,
                CastClass cast => cast.Type,
                UnboxAny unbox => unbox.Type,
                _ => null,
            };
            if (type?.IsReferenceType != true || !type.GetMethods(static method =>
                method.IsStatic && method.IsOperator && (method.Name is "op_Implicit" or "op_Explicit"))
                .Any(static method => method.ReturnType.IsReferenceType == true
                    && method.Parameters.Count == 1 && method.Parameters[0].Type.IsReferenceType == true))
                continue;

            // ILSpy 9.1 can recurse indefinitely while resolving user-defined conversions
            // between a reference type and the null type (ILSpy #3466). An isinst object
            // preserves the reference and makes ILSpy print a type test instead of an operator.
            if (nullIsLeft)
                comparison.Right = new IsInst(operand, objectType);
            else
                comparison.Left = new IsInst(operand, objectType);
        }
    }
}
