using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;

namespace Il2CppStudio.Core.Lifting;

/// <summary>
/// Result of il2cpp_codegen_object_new before its constructor runs. When the next call is a .ctor of this exact
/// type, the call emitter fuses both into one <c>newobj</c> with the real arguments. When the constructor was
/// inlined (only a base .ctor is called, or none), the allocation is materialized with uninitialized-object
/// semantics — exactly what object_new produces: a zeroed object no constructor has run on — and the inlined
/// constructor body (field stores and any base .ctor call) follows as normal statements. No constructor is
/// recreated with invented default arguments: that would run a possibly different constructor, with fabricated
/// values, on top of the inlined body that already performs its effects.
/// </summary>
public sealed class NewObjExpr(TypeSignature type, TypeDefinition? definition, RegisterTracker regs) : Expr
{
    private CilLocalVariable? _local;

    public override TypeSignature Type => type;
    public TypeDefinition? Definition => definition;
    public override ValueKind Kind => ValueKind.Ref;
    public bool IsMaterialized => _local is not null;
    public override string Describe() => $"new {type.Name}";

    public override void Emit(EmitContext ctx)
    {
        if (_local is null) Materialize(ctx);
        ctx.IL.Add(CilOpCodes.Ldloc, _local!);
    }

    /// <summary>Materializes the zeroed allocation into a local without running any constructor.</summary>
    public LocalExpr Materialize(EmitContext ctx) => MaterializeInto(ctx, null);

    internal LocalExpr MaterializeInto(EmitContext ctx, CilLocalVariable? target)
    {
        if (_local is not null)
        {
            if (target is null || target == _local) return new LocalExpr(_local);
            // Already materialized into a different local: copy it into the requested target
            // instead of silently returning the wrong local to a join/phi materialization.
            ctx.IL.Add(CilOpCodes.Ldloc, _local);
            ctx.IL.Add(CilOpCodes.Stloc, target);
            return new LocalExpr(target);
        }
        _local = target ?? regs.NewLocal(type);
        if (target is null) regs.NoteFreshAllocationLocal(_local, type);
        if (CanMaterializeUninitialized())
        {
            var module = ctx.Module;
            var corlib = module.CorLibTypeFactory;
            var typeRef = corlib.CorLibScope.CreateTypeReference("System", "Type");
            ctx.IL.Add(CilOpCodes.Ldtoken, TypeToken(type));
            ctx.IL.Add(CilOpCodes.Call, new MemberReference(typeRef, "GetTypeFromHandle",
                MethodSignature.CreateStatic(typeRef.ToTypeSignature(false), [corlib.CorLibScope.CreateTypeReference("System", "RuntimeTypeHandle").ToTypeSignature(true)])));
            var runtimeHelpers = corlib.CorLibScope.CreateTypeReference("System.Runtime.CompilerServices", "RuntimeHelpers");
            ctx.IL.Add(CilOpCodes.Call, new MemberReference(runtimeHelpers, "GetUninitializedObject",
                MethodSignature.CreateStatic(corlib.Object, [typeRef.ToTypeSignature(false)])));
            ctx.IL.Add(type.IsValueType ? CilOpCodes.Unbox_Any : CilOpCodes.Castclass, TypeToken(type));
            if (definition is null || definition.Methods.Any(m => m.IsConstructor && !m.IsStatic && m.Parameters.Count > 0))
                ctx.InfoLog?.Invoke($"constructor of {type.Name} was inlined; allocation materialized as an uninitialized object, followed by the inlined constructor body");
        }
        else
        {
            // Types an uninitialized allocation cannot honestly represent (string, arrays, delegates,
            // abstract/interface and open generic types) stay visible native residue.
            ctx.Native($"il2cpp_codegen_object_new({type.FullName})");
            ctx.IL.Add(CilOpCodes.Call, new MethodSpecification(ctx.Intrinsics.Reinterpret, new GenericInstanceMethodSignature([type])));
            ConversionLog.Record(ctx, $"allocation of {type.FullName} kept as a native intrinsic; no constructor was recreated");
        }
        ctx.IL.Add(CilOpCodes.Stloc, _local);
        var result = new LocalExpr(_local);
        regs.ReplaceAll(this, result);
        return result;
    }

    private bool CanMaterializeUninitialized() =>
        type is not (GenericParameterSignature or ByReferenceTypeSignature or PointerTypeSignature
                     or SzArrayTypeSignature or ArrayTypeSignature)
        && type.FullName != "System.String"
        && definition is not { IsAbstract: true }
        && definition?.BaseType?.FullName != "System.MulticastDelegate";
}
