using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Iced.Intel;
using Il2CppStudio.Core.Registration;
using ElementType = AsmResolver.PE.DotNet.Metadata.Tables.ElementType;

namespace Il2CppStudio.Core.Lifting.Runtime;

public enum HelperOutcome { NotHandled, Handled, Terminated }

/// <summary>
/// Emits the CIL meaning of an identified runtime helper call: write barriers, metadata/class init vanish;
/// object_new becomes a pending <c>newobj</c>; array_new → <c>newarr</c>; box → <c>box</c>; casts →
/// <c>isinst</c>/<c>castclass</c>; raise → <c>throw</c>. Each handled call is counted for the lift statistics.
/// </summary>
public sealed class RuntimeHelperEmitter(RuntimeHelperMap map, StubAssemblyBuilder stubs, ModuleDefinition module,
    RegisterTracker regs, StructBinder binder, StructSlotTable? slots = null, MemoryResolver? mem = null)
{
    public int Handled { get; private set; }

    public HelperOutcome Emit(EmitContext ctx, ulong target, bool resultNullTested, bool stelemProven = false)
    {
        var kind = map.KindOf(target);
        if (kind == RuntimeHelperKind.Unknown) return HelperOutcome.NotHandled;
        var rcx = ArgumentLocations.ReadHelperArg(regs, 0);
        var rdx = ArgumentLocations.ReadHelperArg(regs, 1);
        Handled++;
        switch (kind)
        {
            case RuntimeHelperKind.Win64StackProbe:
                return HelperOutcome.Handled;
            case RuntimeHelperKind.MemoryBarrier:
            {
                var interlocked = new TypeReference(module, module.CorLibTypeFactory.CorLibScope,
                    "System.Threading", "Interlocked");
                ctx.IL.Add(CilOpCodes.Call, new MemberReference(interlocked, "MemoryBarrier",
                    MethodSignature.CreateStatic(module.CorLibTypeFactory.Void)));
                regs.ClobberVolatiles(CallEmitter.Volatile);
                return HelperOutcome.Handled;
            }
            case RuntimeHelperKind.NullCheck:
                // Proven body: `test rcx,rcx; je trap; ret`, trap = a ThrowHelper-style never-return
                // chain ending in il2cpp_raise_exception. Registers are preserved on the
                // success path (only rsp is adjusted and restored), so no volatile clobber applies.
                // Audit (correctness over count): emit+pop alone silently deletes the NRE when the
                // following use is not a CIL dereference (opaque call/store/return) — proven at sites
                // where the next use is an opaque virtual-dispatch thunk call.
                // But an unconditional explicit `if (x==0) throw null` for every site degrades the
                // already-noisy opaque sites into dozens of new `throw null` locals with no fidelity
                // gain vs the original managed code, which has no such checks.
                // Compromise that is both correct and clean: elide only when the checked value provably
                // cannot be null here (non-zero constant) or is a plain local/arg/field load whose
                // following lifted dereference/call re-checks it in CIL; otherwise decline to the
                // visible opaque call (honest residue) rather than fabricate a throw.
                // A non-zero constant can never take the trap path, so evaluating it is dead.
                if (rcx is ConstExpr { Value: not 0 })
                    return HelperOutcome.Handled;
                if (!TryEmitNullCheck(ctx, rcx))
                {
                    Handled--;
                    return HelperOutcome.NotHandled;
                }
                return HelperOutcome.Handled;
            case RuntimeHelperKind.StaticFieldsLoad:
            {
                // mov rax,[rcx+static_fields]; ret. rcx arrives as the klass marker (TypeInfo), so RAX
                // becomes that type's static_fields block — NOT the marker itself. Previously this body
                // was classified MetadataInit and RAX was set to rcx verbatim, so every [rax+disp] read
                // degraded through `->klass` / vtable markers instead of resolving to static fields.
                var sf = mem?.Load(rcx, null, 1, mem.StaticFieldsOffset, mem.PointerSize);
                if (sf is null) { Handled--; return HelperOutcome.NotHandled; }
                regs.ClobberVolatiles(CallEmitter.Volatile);
                regs.Set(Register.RAX, sf);
                return HelperOutcome.Handled;
            }
            case RuntimeHelperKind.CheckedAdd when rcx is not null && rdx is not null
                && rcx.Kind is ValueKind.I4 or ValueKind.I8 && rdx.Kind is ValueKind.I4 or ValueKind.I8:
            {
                // lea eax,[rcx+rdx]; ret — overflow is the caller's checked-add semantics; plain add in CIL.
                var sum = new BinaryExpr(CilOpCodes.Add, rcx, rdx, ValueKind.I4);
                regs.ClobberVolatiles(CallEmitter.Volatile);
                regs.Set(Register.RAX, sum);
                return HelperOutcome.Handled;
            }
            case RuntimeHelperKind.CheckedSubtract or RuntimeHelperKind.CheckedSubtract64
                when rcx is not null && rdx is not null
                && rcx.Kind is ValueKind.I4 or ValueKind.I8 && rdx.Kind is ValueKind.I4 or ValueKind.I8:
            {
                // sub arg0,arg1; mov rax,arg0; ret — plain subtract in CIL at the proven width.
                var width = kind == RuntimeHelperKind.CheckedSubtract64 ? ValueKind.I8 : ValueKind.I4;
                var difference = new BinaryExpr(CilOpCodes.Sub, rcx, rdx, width);
                regs.ClobberVolatiles(CallEmitter.Volatile);
                regs.Set(Register.RAX, difference);
                return HelperOutcome.Handled;
            }
            case RuntimeHelperKind.InterlockedInteger
                when map.InterlockedIntegerOp(target) is { } atomic
                && TryInterlockedInteger(ctx, atomic.Op, atomic.Width, rcx, rdx,
                    ArgumentLocations.ReadHelperArg(regs, 2)) is { } atomicType:
                return Result(ctx, atomicType);
            case RuntimeHelperKind.WriteBarrier or RuntimeHelperKind.MetadataInit or RuntimeHelperKind.ClassInit
                 or RuntimeHelperKind.ScopeCleanup or RuntimeHelperKind.ArrayStoreCheck:
                regs.ClobberVolatiles(CallEmitter.Volatile);
                // Some init helpers return the initialized metadata (lea rcx,[usage]; call; mov rcx,rax): RAX = that value.
                if (kind is RuntimeHelperKind.MetadataInit or RuntimeHelperKind.ClassInit && rcx is MarkerExpr or StringExpr) regs.Set(Register.RAX, rcx);
                else if (kind is RuntimeHelperKind.ClassInit && map.ClassInitReturnsKlass(target)) regs.Set(Register.RAX, rcx);
                return HelperOutcome.Handled;
            case RuntimeHelperKind.StructCopy:
            {
                // Bounded memcpy(dst, src, size): an assignment only when both sides prove the
                // same struct type of exactly the copied size. Any other shape stays named
                // residue; copying bytes into an unproven destination would hide the field
                // semantics the census is meant to keep visible.
                var size = ArgumentLocations.ReadHelperArg(regs, 2);
                if (size is not ConstExpr { Value: > 0 and <= 15 } constSize || mem is null || slots is null
                    || !TryStructCopy(ctx, rcx, rdx, (int)constSize.Value))
                {
                    Handled--;
                    return HelperOutcome.NotHandled;
                }
                regs.ClobberVolatiles(CallEmitter.Volatile);
                regs.Set(Register.RAX, rcx);
                return HelperOutcome.Handled;
            }
            case RuntimeHelperKind.ArrayElementAddress when rcx is not null && rdx is not null
                && (rcx.Type is SzArrayTypeSignature || rcx.Kind == ValueKind.Ref || rcx is MarkerExpr or NativeExpr)
                && rdx.Kind is ValueKind.I4 or ValueKind.I8:
            {
                // The receiver's array type is lost upstream when it arrives through a static-fields load
                // or a Reinterpret slot (many sites carry an opaque marker). With no
                // typed array signature the element type is unknown, so keep the bounds-checked access
                // as an ArrayElementExpr over object rather than dropping to an opaque native call —
                // later field resolution on the result still works.
                var elemType = (rcx.Type as SzArrayTypeSignature)?.BaseType ?? module.CorLibTypeFactory.Object;
                var elemExpr = new ArrayElementExpr(rcx, rdx, elemType);
                regs.ClobberVolatiles(CallEmitter.Volatile);
                regs.Set(Register.RAX, Expr.KindOf(elemType) == ValueKind.Struct ? new AddressExpr(elemExpr) : elemExpr);
                return HelperOutcome.Handled;
            }
            case RuntimeHelperKind.ArrayElementStoreByte:
                if (TryEmitByteArrayStore(ctx, rcx, rdx, ArgumentLocations.ReadHelperArg(regs, 2)))
                {
                    regs.ClobberVolatiles(CallEmitter.Volatile);
                    return HelperOutcome.Handled;
                }
                Handled--;
                return HelperOutcome.NotHandled;
            case RuntimeHelperKind.Array2DElementLoad
                when rcx?.Type is ArrayTypeSignature { Rank: 2 } loadArr
                    && rdx?.Kind is ValueKind.I4 or ValueKind.I8
                    && ArgumentLocations.ReadHelperArg(regs, 2) is { Kind: ValueKind.I4 or ValueKind.I8 } loadIdx2:
            {
                rcx.Emit(ctx);
                Expr.EmitAs(ctx, rdx, module.CorLibTypeFactory.Int32);
                Expr.EmitAs(ctx, loadIdx2, module.CorLibTypeFactory.Int32);
                var sig = MethodSignature.CreateInstance(loadArr.BaseType, [module.CorLibTypeFactory.Int32, module.CorLibTypeFactory.Int32]);
                ctx.IL.Add(CilOpCodes.Call, new MemberReference(loadArr.ToTypeDefOrRef(), "Get", sig));
                return Result(ctx, loadArr.BaseType);
            }
            case RuntimeHelperKind.Array2DElementStore
                when rcx?.Type is ArrayTypeSignature { Rank: 2 } storeArr
                    && rdx?.Kind is ValueKind.I4 or ValueKind.I8
                    && ArgumentLocations.ReadHelperArg(regs, 2) is { Kind: ValueKind.I4 or ValueKind.I8 } storeIdx2
                    && ArgumentLocations.ReadHelperArg(regs, 3) is { } storeVal:
            {
                rcx.Emit(ctx);
                Expr.EmitAs(ctx, rdx, module.CorLibTypeFactory.Int32);
                Expr.EmitAs(ctx, storeIdx2, module.CorLibTypeFactory.Int32);
                Expr.EmitAs(ctx, storeVal, storeArr.BaseType);
                var sig = MethodSignature.CreateInstance(module.CorLibTypeFactory.Void, [module.CorLibTypeFactory.Int32, module.CorLibTypeFactory.Int32, storeArr.BaseType]);
                ctx.IL.Add(CilOpCodes.Call, new MemberReference(storeArr.ToTypeDefOrRef(), "Set", sig));
                regs.ClobberVolatiles(CallEmitter.Volatile);
                return HelperOutcome.Handled;
            }
            case RuntimeHelperKind.ArrayElementStore:
            {
                var arrExpr = regs.Get(Register.RCX);
                var idxExpr = regs.GetSlot(regs.SlotKey(0));
                var valExpr = regs.GetSlot(regs.SlotKey(4));
                if (ArgumentLocations.Abi != NativeAbi.Win32)
                {
                    // SysV passes the store in registers: arr in rcx, index in rdx, value in r8.
                    arrExpr = ArgumentLocations.ReadHelperArg(regs, 0);
                    idxExpr = ArgumentLocations.ReadHelperArg(regs, 1);
                    valExpr = ArgumentLocations.ReadHelperArg(regs, 2);
                }
                if (arrExpr is not null && (arrExpr.Type is SzArrayTypeSignature || arrExpr.Kind == ValueKind.Ref || arrExpr is MarkerExpr or NativeExpr)
                    && idxExpr is not null && valExpr is not null)
                {
                    // Untyped receiver (type lost upstream): fall back to an object-element store so the
                    // bounds check and assignment survive instead of an opaque native call.
                    var elemType = (arrExpr.Type as SzArrayTypeSignature)?.BaseType ?? module.CorLibTypeFactory.Object;
                    arrExpr.Emit(ctx);
                    Expr.EmitAs(ctx, idxExpr, module.CorLibTypeFactory.Int32);
                    Expr.EmitAs(ctx, valExpr, elemType);
                    ctx.IL.Add(CilOpCodes.Stelem, elemType.ToTypeDefOrRef());
                    if (ArgumentLocations.Abi == NativeAbi.Win32) regs.RspDelta -= 8;
                    regs.ClobberVolatiles(CallEmitter.Volatile);
                    return HelperOutcome.Handled;
                }
                Handled--;
                return HelperOutcome.NotHandled;
            }
            case RuntimeHelperKind.ReferenceCompareExchange when TryCompareExchange(ctx, rcx, rdx,
                ArgumentLocations.ReadHelperArg(regs, 2)) is { } exchangedType:
                return Result(ctx, exchangedType);
            case RuntimeHelperKind.MemZeroThunk when mem is not null && rdx is ConstExpr { Value: > 0 and <= int.MaxValue } byteCount:
            {
                var outcome = EmitMemZeroThunk(ctx, rcx, (int)byteCount.Value, regs, slots, t => mem.ValueSize(t));
                if (outcome == HelperOutcome.NotHandled) Handled--;
                return outcome;
            }
            case RuntimeHelperKind.MemZero:
            {
                var sz = ArgumentLocations.ReadHelperArg(regs, 2) is ConstExpr { Value: > 0 and var n } ? (int)n : 0;
                if (rcx is StackAddrPlaceholder sp)
                {
                    if (sz > 0)
                        for (var k = sp.Key; k < sp.Key + sz; k++) { regs.ClearSlot(k); slots?.Forget(k); }
                    else
                    {
                        regs.ClearSlot(sp.Key);
                        slots?.Forget(sp.Key);
                    }
                    if (slots is not null && slots.TryFind(sp.Key, out var existing, out var off) && off == 0 && Expr.KindOf(existing.VariableType) == ValueKind.Struct)
                    {
                        ctx.IL.Add(CilOpCodes.Ldloca, existing);
                        ctx.IL.Add(CilOpCodes.Initobj, Expr.TypeToken(existing.VariableType));
                    }
                }
                else if (rcx is AddressExpr { Target: LocalExpr le } && Expr.KindOf(le.Local.VariableType) == ValueKind.Struct)
                {
                    ctx.IL.Add(CilOpCodes.Ldloca, le.Local);
                    ctx.IL.Add(CilOpCodes.Initobj, Expr.TypeToken(le.Local.VariableType));
                }
                else
                {
                    // Zeroing an unproven destination (heap/field address) has no honest
                    // CIL form here; eliding it would delete a real store. Decline to
                    // named residue instead.
                    Handled--;
                    return HelperOutcome.NotHandled;
                }
                regs.ClobberVolatiles(CallEmitter.Volatile);
                regs.Set(Register.RAX, rcx);
                return HelperOutcome.Handled;
            }
            case RuntimeHelperKind.ArrayElementCopy when rcx.Type is SzArrayTypeSignature copyArr && mem is not null && slots is not null:
            {
                var idx = ArgumentLocations.ReadHelperArg(regs, 2);
                var elemType = copyArr.BaseType;
                var elemExpr = new ArrayElementExpr(rcx, idx, elemType);
                if (rdx is StackAddrPlaceholder sp)
                {
                    var elemSize = mem.ValueSize(elemType);
                    for (var k = sp.Key; k < sp.Key + elemSize; k++) regs.ClearSlot(k);
                    var local = slots.GetOrCreate(sp.Key, elemType, elemSize);
                    elemExpr.Emit(ctx);
                    ctx.IL.Add(CilOpCodes.Stloc, local);
                    regs.ClobberVolatiles(CallEmitter.Volatile);
                    regs.Set(Register.RAX, new AddressExpr(new LocalExpr(local)));
                }
                else if (rdx is AddressExpr { Target: LocalExpr l })
                {
                    elemExpr.Emit(ctx);
                    ctx.IL.Add(CilOpCodes.Stloc, l.Local);
                    regs.ClobberVolatiles(CallEmitter.Volatile);
                    regs.Set(Register.RAX, rdx);
                }
                else
                {
                    var temp = regs.NewLocal(elemType);
                    elemExpr.Emit(ctx);
                    ctx.IL.Add(CilOpCodes.Stloc, temp);
                    regs.ClobberVolatiles(CallEmitter.Volatile);
                    regs.Set(Register.RAX, new AddressExpr(new LocalExpr(temp)));
                }
                return HelperOutcome.Handled;
            }
            case RuntimeHelperKind.ObjectNew when TypeOf(rcx) is { } t:
            {
                var definition = TypeDefOf(rcx);
                if (!CanNameAllocation(definition, module))
                {
                    ctx.Native($"il2cpp_codegen_object_new({t.FullName})");
                    return Result(ctx, module.CorLibTypeFactory.Int64);
                }
                regs.ClobberVolatiles(CallEmitter.Volatile);
                regs.Set(Register.RAX, new NewObjExpr(t, definition, regs));
                return HelperOutcome.Handled;
            }
            case RuntimeHelperKind.ArrayNew when TypeOf(rcx) is SzArrayTypeSignature arr:
                Expr.EmitAs(ctx, rdx, module.CorLibTypeFactory.Int32);
                ctx.IL.Add(CilOpCodes.Newarr, Expr.TypeToken(arr.BaseType));
                return Result(ctx, arr);
            case RuntimeHelperKind.Box when (TypeOf(rcx) ?? InferBoxType(rdx)) is { } t:
                Expr.EmitAs(ctx, BoxedValue(ctx, rdx, t), t);
                ctx.IL.Add(CilOpCodes.Box, Expr.TypeToken(t));
                return Result(ctx, module.CorLibTypeFactory.Object);
            case RuntimeHelperKind.Unbox:
                var unboxType = TypeOf(ArgumentLocations.ReadHelperArg(regs, 2)) ?? TypeOf(rdx) ?? module.CorLibTypeFactory.Int32;
                CompareExpr.EmitOperand(ctx, rcx, ValueKind.Ref);
                ctx.IL.Add(CilOpCodes.Unbox_Any, Expr.TypeToken(unboxType));
                var unboxedLocal = regs.NewLocal(unboxType);
                ctx.IL.Add(CilOpCodes.Stloc, unboxedLocal);
                regs.ClobberVolatiles(CallEmitter.Volatile);
                regs.Set(Register.RAX, new AddressExpr(new LocalExpr(unboxedLocal)));
                return HelperOutcome.Handled;
            case RuntimeHelperKind.IsInst when stelemProven
                && rdx is MarkerExpr { Marker: MarkerKind.ElementClass, Base: { Type: SzArrayTypeSignature } }
                && rcx is { Kind: ValueKind.Ref }:
                // Proven stelem.ref covariance check (see BlockLifter.IsInstStelemProven):
                // the result is null-tested, the failure path throws, and the success path
                // stores this value into this array, where CIL stelem.ref rechecks
                // covariance exactly. Returning the value unchanged deletes no check
                // that the reconstructed store does not perform. Without that proof the
                // element type is unknown and isinst would fabricate covariance.
                regs.ClobberVolatiles(CallEmitter.Volatile);
                regs.Set(Register.RAX, rcx);
                return HelperOutcome.Handled;
            case RuntimeHelperKind.IsInst when ElementTypeOf(rdx) is { } elemType
                && Expr.KindOf(elemType) == ValueKind.Ref && RefViewOf(rcx) is { } isInstObj:
                // IsInst against an array's element_class where the array type is
                // proven: the element type is exact, so isinst is the semantics.
                // (The stelem-proven case above elides instead, because the store
                // rechecks; here the result itself is the value.) The object may
                // arrive through a long-typed spill local whose provenance proves
                // every arm is a reference or null.
                CompareExpr.EmitOperand(ctx, isInstObj, ValueKind.Ref);
                ctx.IL.Add(CilOpCodes.Isinst, Expr.TypeToken(elemType));
                return Result(ctx, elemType);
            case RuntimeHelperKind.Cast when rdx is MarkerExpr { Marker: MarkerKind.ElementClass }:
                // `if (v && !IsInst(v, arr->klass->element_class)) throw ArrayTypeMismatch` - part of stelem.ref in CIL.
                regs.ClobberVolatiles(CallEmitter.Volatile);
                regs.Set(Register.RAX, rcx);
                return HelperOutcome.Handled;
            case RuntimeHelperKind.Cast when TypeOf(rdx) is { } t:
                if (rcx is ConstExpr { Value: 0 })
                {
                    ctx.IL.Add(CilOpCodes.Ldnull);
                    return Result(ctx, t);
                }
                CompareExpr.EmitOperand(ctx, rcx, ValueKind.Ref);
                ctx.IL.Add(resultNullTested ? CilOpCodes.Isinst : CilOpCodes.Castclass, Expr.TypeToken(t));
                if (t is GenericParameterSignature)
                    ctx.IL.Add(CilOpCodes.Unbox_Any, Expr.TypeToken(t));
                return Result(ctx, t);
            case RuntimeHelperKind.IsInst when TypeOf(rdx) is { } t && Expr.KindOf(t) == ValueKind.Ref && t is not GenericParameterSignature
                && (rcx is ConstExpr { Value: 0 } || RefViewOf(rcx) is not null):
                // Returns the object itself or null, so the CIL instruction is isinst - emitting castclass here would
                // throw where the program returns null and continue as if the check had passed.
                if (rcx is ConstExpr { Value: 0 })
                {
                    ctx.IL.Add(CilOpCodes.Ldnull);
                    return Result(ctx, t);
                }
                CompareExpr.EmitOperand(ctx, RefViewOf(rcx)!, ValueKind.Ref);
                ctx.IL.Add(CilOpCodes.Isinst, Expr.TypeToken(t));
                return Result(ctx, t);
            case RuntimeHelperKind.InterfaceLookup when rdx is MarkerExpr { Marker: MarkerKind.TypeInfo } iface:
                var slot = ArgumentLocations.ReadHelperArg(regs, 2) is ConstExpr c ? (int)c.Value : 0;
                regs.ClobberVolatiles(CallEmitter.Volatile);
                regs.Set(Register.RAX, new MarkerExpr(MarkerKind.VTableEntry, iface.Index, $"iface_vtable[{slot}]", rcx, new(0, MetadataUsageKind.MethodDef, slot)));
                return HelperOutcome.Handled;
            case RuntimeHelperKind.ExceptionFactory:
                regs.ClobberVolatiles(CallEmitter.Volatile);
                regs.Set(Register.RAX, new NativeExpr("runtime_exception") { Producer = "runtime-exception" });
                return HelperOutcome.Handled;
            case RuntimeHelperKind.Raise or RuntimeHelperKind.ThrowHelper:
                if (kind == RuntimeHelperKind.Raise && RefViewOf(rcx) is { } thrown)
                {
                    // The thrown object may arrive through a long-typed spill
                    // local; provenance proving every arm is a reference or
                    // null lets the throw name the real object instead of
                    // degrading to a fabricated null throw.
                    thrown.Emit(ctx);
                    // This helper takes an Il2CppException*. Shared code can spill
                    // that reference as object even though throw needs its refined type.
                    if (thrown.Type?.FullName == "System.Object")
                    {
                        var corlib = module.CorLibTypeFactory.CorLibScope;
                        ctx.IL.Add(CilOpCodes.Castclass, new TypeReference(module, corlib, "System", "Exception"));
                    }
                }
                else ctx.IL.Add(CilOpCodes.Ldnull);   // runtime-raised exception (null/bounds/cast) — implicit in CIL
                ctx.IL.Add(CilOpCodes.Throw);
                return HelperOutcome.Terminated;
            case RuntimeHelperKind.StringIntern when rcx is { Kind: ValueKind.Ref } and not MarkerExpr:
            {
                // string.Intern(value): the argument must already be a managed reference; a native
                // buffer or marker is not a string and declines to named residue.
                Expr.EmitAs(ctx, rcx, module.CorLibTypeFactory.String);
                var stringRef = module.CorLibTypeFactory.String.ToTypeDefOrRef();
                ctx.IL.Add(CilOpCodes.Call, new MemberReference(stringRef, "Intern",
                    MethodSignature.CreateStatic(module.CorLibTypeFactory.String, [module.CorLibTypeFactory.String])));
                return Result(ctx, module.CorLibTypeFactory.String);
            }
            case RuntimeHelperKind.TypeObject
                when rcx is MarkerExpr { Marker: MarkerKind.Il2CppType, Usage: { Kind: MetadataUsageKind.Il2CppType } typeUsage }
                     && stubs.ToSig(module, typeUsage.Index) is { } reflectedType:
            {
                // typeof(T): ldtoken + Type.GetTypeFromHandle, the source form of a runtime-type
                // descriptor turned into its reflection object.
                var corlib = module.CorLibTypeFactory.CorLibScope;
                var typeRef = corlib.CreateTypeReference("System", "Type");
                ctx.IL.Add(CilOpCodes.Ldtoken, Expr.TypeToken(reflectedType));
                ctx.IL.Add(CilOpCodes.Call, new MemberReference(typeRef, "GetTypeFromHandle",
                    MethodSignature.CreateStatic(typeRef.ToTypeSignature(false),
                        [corlib.CreateTypeReference("System", "RuntimeTypeHandle").ToTypeSignature(true)])));
                return Result(ctx, typeRef.ToTypeSignature(false));
            }
            case RuntimeHelperKind.TypeObject when TryEmitTypeObjectByvalArg(ctx, rcx):
                return HelperOutcome.Handled;
            case RuntimeHelperKind.ClassFromType
                when rcx is MarkerExpr { Marker: MarkerKind.Il2CppType, Usage: { Kind: MetadataUsageKind.Il2CppType } classUsage }
                     && stubs.ToSig(module, classUsage.Index) is { } classType
                     && mem is not null && mem.TypeDefOf(classType) is >= 0 and var classDef:
            {
                // The result is the klass descriptor for a known type: downstream loads resolve
                // against that type instead of degrading through an untyped native value.
                regs.ClobberVolatiles(CallEmitter.Volatile);
                regs.Set(Register.RAX, new MarkerExpr(MarkerKind.TypeInfo, classDef,
                    $"{classType.FullName}_TypeInfo", usage: new MetadataUsage(0, MetadataUsageKind.TypeInfo, classDef)));
                return HelperOutcome.Handled;
            }
            case RuntimeHelperKind.MonitorEnter or RuntimeHelperKind.MonitorExit
                when rcx is { Kind: ValueKind.Ref } and not MarkerExpr:
            {
                Expr.EmitAs(ctx, rcx, module.CorLibTypeFactory.Object);
                var monitor = new TypeReference(module, module.CorLibTypeFactory.CorLibScope,
                    "System.Threading", "Monitor");
                ctx.IL.Add(CilOpCodes.Call, new MemberReference(monitor,
                    kind == RuntimeHelperKind.MonitorEnter ? "Enter" : "Exit",
                    MethodSignature.CreateStatic(module.CorLibTypeFactory.Void, [module.CorLibTypeFactory.Object])));
                regs.ClobberVolatiles(CallEmitter.Volatile);
                return HelperOutcome.Handled;
            }
            default:
                Handled--;
                return HelperOutcome.NotHandled;   // operand shape not recognised: fall back to a visible native call
        }
    }

    /// <summary>
    /// The byval_arg shape: <c>lea rcx,[klass+4*ptr]</c> passed to the type-object helper.
    /// Il2CppClass embeds its Il2CppType descriptor (byval_arg) after image/gc_desc/name/
    /// namespaze, so the argument is the address of that descriptor. Returns the klass
    /// expression, or null when the shape is not proven.
    /// </summary>
    internal static Expr? ByvalArgKlass(Expr? arg, int pointerSize) =>
        arg is BinaryExpr { Op.Code: AsmResolver.PE.DotNet.Cil.CilCode.Add, Left: var inner, Right: ConstExpr offset }
            && offset.Value == 4L * pointerSize
            && inner is not (ConstExpr or NativeExpr)
            ? inner
            : null;

    private bool TryEmitTypeObjectByvalArg(EmitContext ctx, Expr rcx)
    {
        var inner = ByvalArgKlass(rcx, ArgumentLocations.PointerSize);
        // A klass pointer spilled through a long-typed local keeps its provenance in
        // the spill origin; unwrap it (bounded) before deciding.
        for (var depth = 0; depth < 3 && inner is LocalExpr local; depth++)
            inner = regs.ProvenanceMarker(local) ?? regs.GetSpillOrigin(local.Local) ?? inner;
        var corlib = module.CorLibTypeFactory.CorLibScope;
        var typeRef = corlib.CreateTypeReference("System", "Type");
        switch (inner)
        {
            // obj->klass->byval_arg: the runtime type of a proven reference, i.e. obj.GetType().
            // Emitting typeof(static type) here would fabricate: a derived instance's
            // runtime type is not its static type.
            case MarkerExpr { Marker: MarkerKind.Klass, Base: { Kind: ValueKind.Ref } receiver }
                when receiver is not MarkerExpr:
                Expr.EmitAs(ctx, receiver, module.CorLibTypeFactory.Object);
                ctx.IL.Add(CilOpCodes.Callvirt, new MemberReference(
                    module.CorLibTypeFactory.Object.ToTypeDefOrRef(), "GetType",
                    MethodSignature.CreateInstance(typeRef.ToTypeSignature(false))));
                Result(ctx, typeRef.ToTypeSignature(false));
                return true;
            // TypeInfo->byval_arg (or a klass marker carrying its TypeInfo usage): typeof(T)
            // for the exact type the usage names.
            case MarkerExpr { Usage: { Kind: MetadataUsageKind.TypeInfo } usage }
                when stubs.ToSig(module, usage.Index) is { } reflectedType:
                ctx.IL.Add(CilOpCodes.Ldtoken, Expr.TypeToken(reflectedType));
                ctx.IL.Add(CilOpCodes.Call, new MemberReference(typeRef, "GetTypeFromHandle",
                    MethodSignature.CreateStatic(typeRef.ToTypeSignature(false),
                        [corlib.CreateTypeReference("System", "RuntimeTypeHandle").ToTypeSignature(true)])));
                Result(ctx, typeRef.ToTypeSignature(false));
                return true;
            default:
                Il2CppStudio.Core.Diagnostics.ShapeCounters.Hit(
                    $"typeobject-byval-decline:inner={inner?.GetType().Name ?? "null"}/{inner?.Kind}" +
                    $":marker={(inner is MarkerExpr im ? im.Marker.ToString() : "-")}" +
                    $":origin={(rcx is BinaryExpr { Left: LocalExpr ll } ? regs.GetSpillOrigin(ll.Local)?.GetType().Name ?? "none" : "-")}");
                return false;
        }
    }

    private bool TryStructCopy(EmitContext ctx, Expr dst, Expr src, int size)
    {
        // Destination local: a stack struct slot at offset 0 or the address of a struct local.
        AsmResolver.DotNet.Code.Cil.CilLocalVariable? dstLocal = null;
        TypeSignature? dstType = null;
        if (dst is StackAddrPlaceholder sp && slots!.TryFind(sp.Key, out var stackLocal, out var off)
            && off == 0 && Expr.KindOf(stackLocal.VariableType) == ValueKind.Struct)
        {
            dstLocal = stackLocal;
            dstType = stackLocal.VariableType;
        }
        else if (dst is AddressExpr { Target: LocalExpr local }
                 && Expr.KindOf(local.Local.VariableType) == ValueKind.Struct)
        {
            dstLocal = local.Local;
            dstType = local.Local.VariableType;
        }
        if (dstLocal is null || dstType is null || mem!.ValueSize(dstType) != size) return false;

        // Source value of exactly the destination type: a struct local/field/element, its
        // address, or a stack slot the binder can materialise as that type.
        Expr? srcValue = src switch
        {
            AddressExpr { Target: var target } when target.Type is { } t
                && SignatureComparer.Default.Equals(t, dstType) => target,
            _ when src.Type is { } t && SignatureComparer.Default.Equals(t, dstType)
                && Expr.KindOf(t) == ValueKind.Struct => src,
            StackAddrPlaceholder => binder.BindValue(ctx, src, dstType),
            _ => null,
        };
        if (srcValue is null) return false;
        if (dst is StackAddrPlaceholder dstSlot)
            for (var k = dstSlot.Key; k < dstSlot.Key + size; k++) regs.ClearSlot(k);
        srcValue.Emit(ctx);
        ctx.IL.Add(CilOpCodes.Stloc, dstLocal);
        return true;
    }

    internal static bool TryEmitByteArrayStore(EmitContext ctx, Expr array, Expr index, Expr value)
    {
        if (array is NativeExpr || array.Type is not SzArrayTypeSignature { BaseType: CorLibTypeSignature element }
            || index.Kind is not (ValueKind.I4 or ValueKind.I8)
            || index is ConstExpr { Value: < 0 }
            || (element.ElementType, value) is not ((ElementType.Boolean, CompareExpr or ConstExpr { Value: 0 or 1 } or { Type.ElementType: ElementType.Boolean })
                or (ElementType.U1 or ElementType.I1, ConstExpr or { Kind: ValueKind.I4 }))) return false;

        array.Emit(ctx);
        Expr.EmitAs(ctx, index, ctx.Module.CorLibTypeFactory.Int32);
        Expr.EmitAs(ctx, value, element);
        ctx.IL.Add(CilOpCodes.Stelem, element.ToTypeDefOrRef());
        return true;
    }

    /// <summary>
    /// Emits the explicit null-check for a <see cref="RuntimeHelperKind.NullCheck"/> argument, or declines
    /// (returns false, emitting nothing) when the argument is not a proven managed reference/native value.
    /// Shape: evaluate once, dup, brtrue over <c>ldnull; throw</c>, pop the duplicate — so a null throws
    /// even when the following use is a store, return, or opaque call that would not dereference it.
    /// </summary>
    internal static bool TryEmitNullCheck(EmitContext ctx, Expr? value)
    {
        // Ref only: an I8/native value here is a reference tracked through a Reinterpret<long> slot or
        // an opaque call result. Emitting an explicit check for
        // those spills a fresh local and surfaces `if (x == 0) throw null`
        // with no original-managed-code gain, so they decline to the visible opaque call instead. Struct/float/
        // void shapes likewise decline.
        if (value is null or MarkerExpr or NativeExpr
            || value.Kind is not ValueKind.Ref)
            return false;
        value.Emit(ctx);
        ctx.IL.Add(CilOpCodes.Dup);
        var nonNull = new CilInstructionLabel();
        ctx.IL.Add(CilOpCodes.Brtrue, nonNull);
        ctx.IL.Add(CilOpCodes.Ldnull);
        ctx.IL.Add(CilOpCodes.Throw);
        nonNull.Instruction = ctx.IL.Add(CilOpCodes.Pop);
        return true;
    }

    internal static HelperOutcome EmitMemZeroThunk(EmitContext ctx, Expr rcx, int size, RegisterTracker regs,
        StructSlotTable? slots, Func<TypeSignature, int> valueSize)
    {
        if (rcx is AddressExpr { Target: FieldExpr fieldTarget }
            && Expr.KindOf(fieldTarget.Type) == ValueKind.Struct
            && valueSize(fieldTarget.Type) == size)
        {
            if (fieldTarget.Instance is not null)
            {
                fieldTarget.Instance.Emit(ctx);
                ctx.IL.Add(CilOpCodes.Ldflda, fieldTarget.Field);
            }
            else
            {
                ctx.IL.Add(CilOpCodes.Ldsflda, fieldTarget.Field);
            }
            ctx.IL.Add(CilOpCodes.Initobj, Expr.TypeToken(fieldTarget.Type));
            regs.ClobberVolatiles(CallEmitter.Volatile);
            regs.Set(Register.RAX, rcx);
            return HelperOutcome.Handled;
        }
        if (rcx is AddressExpr { Target: ArrayElementExpr elemTarget }
            && Expr.KindOf(elemTarget.Type) == ValueKind.Struct
            && valueSize(elemTarget.Type) == size)
        {
            elemTarget.Array.Emit(ctx);
            Expr.EmitAs(ctx, elemTarget.Index, ctx.Module.CorLibTypeFactory.Int32);
            ctx.IL.Add(CilOpCodes.Ldelema, Expr.TypeToken(elemTarget.Type));
            ctx.IL.Add(CilOpCodes.Initobj, Expr.TypeToken(elemTarget.Type));
            regs.ClobberVolatiles(CallEmitter.Volatile);
            regs.Set(Register.RAX, rcx);
            return HelperOutcome.Handled;
        }
        if (rcx is ArgExpr { Type: ByReferenceTypeSignature argByRef }
            && Expr.KindOf(argByRef.BaseType) == ValueKind.Struct
            && valueSize(argByRef.BaseType) == size)
        {
            rcx.Emit(ctx);
            ctx.IL.Add(CilOpCodes.Initobj, Expr.TypeToken(argByRef.BaseType));
            regs.ClobberVolatiles(CallEmitter.Volatile);
            regs.Set(Register.RAX, rcx);
            return HelperOutcome.Handled;
        }

        var local = rcx switch
        {
            AddressExpr { Target: LocalExpr value } => value.Local,
            StackAddrPlaceholder p when slots is not null && slots.TryFind(p.Key, out var stackLocal, out var offset)
                && offset == 0 => stackLocal,
            _ => null,
        };
        if (local is not null && Expr.KindOf(local.VariableType) == ValueKind.Struct
            && valueSize(local.VariableType) == size)
        {
            if (rcx is StackAddrPlaceholder stack)
                for (var i = 0; i < size; i++) regs.ClearSlot(stack.Key + i);
            ctx.IL.Add(CilOpCodes.Ldloca, local);
            ctx.IL.Add(CilOpCodes.Initobj, Expr.TypeToken(local.VariableType));
            regs.ClobberVolatiles(CallEmitter.Volatile);
            regs.Set(Register.RAX, new AddressExpr(new LocalExpr(local)));
            return HelperOutcome.Handled;
        }
        if (rcx is StackAddrPlaceholder unboundStack && size <= 256
            && (slots is null || !slots.Overlaps(unboundStack.Key, size)))
        {
            // Faithfully zero the unbound stack buffer's tracked slots so subsequent loads see 0.
            for (var i = 0; i < size; i++) regs.ClearSlot(unboundStack.Key + i);
            var pos = 0;
            while (pos + 8 <= size)
            {
                regs.SetSlot(unboundStack.Key + pos, new ConstExpr(0L, ValueKind.I8), 8);
                pos += 8;
            }
            if (pos + 4 <= size)
            {
                regs.SetSlot(unboundStack.Key + pos, new ConstExpr(0, ValueKind.I4), 4);
                pos += 4;
            }
            while (pos < size)
            {
                regs.SetSlot(unboundStack.Key + pos, new ConstExpr(0, ValueKind.I4), 1);
                pos++;
            }
            regs.ClobberVolatiles(CallEmitter.Volatile);
            regs.Set(Register.RAX, unboundStack);
            return HelperOutcome.Handled;
        }
        return HelperOutcome.NotHandled;
    }

    /// <summary>
    /// Proven managed-reference view of a helper argument: the argument
    /// itself when reference-typed, or the indirect load through a
    /// long-typed spill local whose provenance proves every arm is a
    /// reference or null. Null when neither proof holds.
    /// </summary>
    private Expr? RefViewOf(Expr? expr) =>
        expr is { Kind: ValueKind.Ref } and not MarkerExpr ? expr
        : expr is null ? null
        : regs.ProvenanceRefView(expr);

    private HelperOutcome Result(EmitContext ctx, TypeSignature type)
    {
        regs.ClobberVolatiles(CallEmitter.Volatile);
        var local = regs.NewLocal(type);
        ctx.IL.Add(CilOpCodes.Stloc, local);
        regs.Set(Register.RAX, new LocalExpr(local));
        return HelperOutcome.Handled;
    }

    private TypeSignature? TryCompareExchange(EmitContext ctx, Expr address, Expr value, Expr comparand)
    {
        var type = address switch
        {
            AddressExpr { Target: LocalExpr or ArgExpr or FieldExpr or StaticFieldExpr or ArrayElementExpr } a => a.Target.Type,
            _ => address.Type,
        };
        if (type is ByReferenceTypeSignature reference) type = reference.BaseType;
        if (type is null or GenericParameterSignature || Expr.KindOf(type) != ValueKind.Ref
            || address is not AddressExpr && address.Type is not ByReferenceTypeSignature
            || !CanPassReference(value) || !CanPassReference(comparand))
            return null;

        var interlocked = new TypeReference(module, module.CorLibTypeFactory.CorLibScope, "System.Threading", "Interlocked");
        var parameter = new GenericParameterSignature(GenericParameterType.Method, 0);
        var signature = MethodSignature.CreateStatic(parameter, 1, [new ByReferenceTypeSignature(parameter), parameter, parameter]);
        var method = new MemberReference(interlocked, "CompareExchange", signature);
        address.Emit(ctx);
        Expr.EmitAs(ctx, value, type);
        Expr.EmitAs(ctx, comparand, type);
        ctx.IL.Add(CilOpCodes.Call, new MethodSpecification(method, new GenericInstanceMethodSignature([type])));
        return type;
    }

    /// <summary>
    /// Emits an integer <c>Interlocked</c> call for a proven locked-body helper. The address
    /// must prove a by-reference integer of exactly the body's width and every value argument
    /// must already be an integer expression; anything else declines so the call stays visible
    /// instead of borrowing the operation's name for an unproven location.
    /// </summary>
    private TypeSignature? TryInterlockedInteger(EmitContext ctx, string op, int width,
        Expr address, Expr value, Expr comparand)
    {
        var type = address switch
        {
            AddressExpr { Target: LocalExpr or ArgExpr or FieldExpr or StaticFieldExpr or ArrayElementExpr } a => a.Target.Type,
            _ => address.Type,
        };
        if (type is ByReferenceTypeSignature reference) type = reference.BaseType;
        var wantKind = width == 8 ? ValueKind.I8 : ValueKind.I4;
        if (type is null || Expr.KindOf(type) != wantKind
            || address is not AddressExpr && address.Type is not ByReferenceTypeSignature)
            return null;
        var arity = op switch
        {
            "Increment" or "Decrement" or "Read" => 1,
            "Add" or "Exchange" => 2,
            "CompareExchange" => 3,
            _ => 0,
        };
        if (arity == 0) return null;
        if (arity >= 2 && value.Kind is not (ValueKind.I4 or ValueKind.I8)) return null;
        if (arity >= 3 && comparand.Kind is not (ValueKind.I4 or ValueKind.I8)) return null;

        var interlocked = new TypeReference(module, module.CorLibTypeFactory.CorLibScope,
            "System.Threading", "Interlocked");
        var parameters = new List<TypeSignature> { new ByReferenceTypeSignature(type) };
        for (var i = 1; i < arity; i++) parameters.Add(type);
        var method = new MemberReference(interlocked, op,
            MethodSignature.CreateStatic(type, parameters));
        address.Emit(ctx);
        if (arity >= 2) Expr.EmitAs(ctx, value, type);
        if (arity >= 3) Expr.EmitAs(ctx, comparand, type);
        ctx.IL.Add(CilOpCodes.Call, method);
        return type;
    }

    private static bool CanPassReference(Expr expr) =>
        expr is ConstExpr { Value: 0 }
        || expr is not (MarkerExpr or NativeExpr) && expr.Type is not ByReferenceTypeSignature && expr.Kind == ValueKind.Ref;

    /// <summary>Exact type of a TypeInfo marker, from its runtime-metadata usage (Il2CppType index).</summary>
    private TypeSignature? TypeOf(Expr e)
    {
        // A TypeInfo marker spilled through a long local keeps its identity in
        // provenance; recovering it here proves cast/isinst/object-new sites
        // whose type argument arrived through the spill.
        if (regs.ProvenanceMarker(e) is { } proven) e = proven;
        else if (e is LocalExpr local && regs.GetSpillOrigin(local.Local) is MarkerExpr spillMarker) e = spillMarker;
        return e is MarkerExpr { Marker: MarkerKind.TypeInfo, Usage: { Kind: MetadataUsageKind.TypeInfo } u } marker
            ? marker.ResolvedType ?? stubs.ToSig(module, u.Index)
            : null;
    }

    private TypeDefinition? TypeDefOf(Expr e) => e is MarkerExpr { Marker: MarkerKind.TypeInfo } m ? stubs.GetTypeDef(m.Index) : null;

    /// <summary>Element type of an element_class marker whose array type is proven, else null.</summary>
    private TypeSignature? ElementTypeOf(Expr e)
    {
        if (regs.ProvenanceMarker(e) is { } proven) e = proven;
        else if (e is LocalExpr local && regs.GetSpillOrigin(local.Local) is MarkerExpr spillMarker) e = spillMarker;
        if (e is not MarkerExpr { Marker: MarkerKind.ElementClass } marker) return null;
        if (marker.Usage is { Kind: MetadataUsageKind.TypeInfo } usage
            && stubs.ToSig(module, usage.Index) is SzArrayTypeSignature usageArray)
            return usageArray.BaseType;
        if (marker.Base?.Type is SzArrayTypeSignature baseArray)
            return baseArray.BaseType;
        return null;
    }

    internal static bool CanNameAllocation(TypeDefinition? type, ModuleDefinition module) =>
        type?.DeclaringModule == module
        || type is not { DeclaringType: not null } || type.Name?.ToString().StartsWith('<') != true;

    /// <summary>When IL2CPP passes an internal <c>il2cpp_defaults.*_class</c> global not in metadata usages, infer T from the stack slot/value.</summary>
    private TypeSignature? InferBoxType(Expr pointer)
    {
        if (pointer is AddressExpr a && a.Target.Type is { } at)
        {
            var elem = at is ByReferenceTypeSignature br ? br.BaseType : at;
            return elem.IsValueType ? elem : null;
        }
        if (pointer is StackAddrPlaceholder p)
        {
            if (slots is not null && slots.TryFind(p.Key, out var structLocal, out var off))
            {
                if (off == 0) return structLocal.VariableType;
                if (mem is not null && mem.TypeDefOf(structLocal.VariableType) is var td and >= 0
                    && mem.StructField(new LocalExpr(structLocal), td, off) is { Type: { } ft })
                    return ft;
            }
            if (regs.GetSlot(p.Key) is { } slot)
            {
                if (slot.Type is { IsValueType: true } st) return st;
                var f = module.CorLibTypeFactory;
                return slot.Kind switch
                {
                    ValueKind.I4 => f.Int32,
                    ValueKind.I8 => f.Int64,
                    ValueKind.R4 => f.Single,
                    ValueKind.R8 => f.Double,
                    ValueKind.Native => f.IntPtr,
                    _ => null,
                };
            }
        }
        return null;
    }

    /// <summary>il2cpp_value_box receives a pointer to the value; recover the value itself.</summary>
    private Expr BoxedValue(EmitContext ctx, Expr pointer, TypeSignature t) => pointer switch
    {
        AddressExpr a => a.Target,
        StackAddrPlaceholder p when Expr.KindOf(t) == ValueKind.Struct => binder.BindValue(ctx, p, t),
        StackAddrPlaceholder p => regs.GetSlot(p.Key) ?? new NativeExpr($"stack[0x{p.Key:X}]") { Producer = "stack-slot" },
        _ => new NativeExpr($"*({pointer.Describe()})") { Producer = "deref" },
    };
}
