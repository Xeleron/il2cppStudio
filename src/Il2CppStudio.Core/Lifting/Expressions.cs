using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using E = AsmResolver.PE.DotNet.Metadata.Tables.ElementType;

namespace Il2CppStudio.Core.Lifting;

/// <summary>Evaluation-stack category of a lifted value.</summary>
public enum ValueKind { I4, I8, R4, R8, Ref, Struct, Native, Void }

/// <summary>Emission context handed to expressions.</summary>
public sealed class EmitContext(CilInstructionCollection il, ModuleDefinition module, NativeIntrinsics intrinsics)
{
    /// <summary>Receives type-conversion / fallback notes for the per-assembly error log (never written into C#).</summary>
    public Action<string>? Log { get; init; }

    /// <summary>Receives informational lifter notes (ICF resolution, inlined ctors) routed to debug diagnostics instead of error logs.</summary>
    public Action<string>? InfoLog { get; init; }

    /// <summary>Known-alias canonicalisation notes for calls emitted into this method,
    /// deduplicated, in first-use order. Printed as comments in the reconstructed C#:
    /// the canonical spelling is behaviourally proven, the original spelling is not.</summary>
    public List<string> AliasNotes { get; init; } = [];

    /// <summary>Records an alias-canonicalisation note from a chosen call target, if any.</summary>
    public void RecordAliasNote(Analysis.NativeSymbol? symbol)
    {
        if (symbol?.AliasNote is { } note && !AliasNotes.Contains(note)) AliasNotes.Add(note);
    }

    /// <summary>Allocated bytes at method-lift start; budget checks measure from here.</summary>
    public long AllocatedAtStart { get; set; }

    /// <summary>Per-method allocated-bytes budget; 0 disables. See LifterDriver.LiftBudgetBytes.</summary>
    public long BudgetBytes { get; set; }

    /// <summary>Generic form of the instruction being lifted, for allocation tracing.</summary>
    public string? LastInstructionForm { get; set; }

    /// <summary>Allocates a fresh local in the method being lifted, when the lifter provides one.</summary>
    public Func<TypeSignature, CilLocalVariable>? NewLocal { get; set; }

    /// <summary>
    /// Emits a proven single-field struct value construction for a primitive
    /// value, when the memory resolver can prove the field covers the whole
    /// struct. Returns false (emitting nothing) otherwise.
    /// </summary>
    public Func<EmitContext, Expr, TypeSignature, bool>? TryEmitSingleFieldStruct { get; set; }

    /// <summary>
    /// Emits the sole field of a single-field struct value flowing into a
    /// primitive slot of the same size, when proven. False emits nothing.
    /// </summary>
    public Func<EmitContext, Expr, TypeSignature, bool>? TryEmitStructFieldValue { get; set; }

    /// <summary>
    /// Emits the exact primitive field a struct chunk's low bytes provably
    /// are, for a primitive consumer narrower than the chunk. False emits
    /// nothing.
    /// </summary>
    public Func<EmitContext, StructChunkExpr, TypeSignature, bool>? TryEmitChunkFieldValue { get; set; }

    /// <summary>Generic upstream shape of a boxing producer, for exact-box decline counting.</summary>
    public Func<Expr, TypeSignature, string>? BoxProducerShape { get; set; }

    /// <summary>Decline visibly when expression blowup exceeds the per-method budget.</summary>
    public void CheckBudget()
    {
        if (BudgetBytes <= 0) return;
        var allocated = GC.GetAllocatedBytesForCurrentThread() - AllocatedAtStart;
        if (allocated > BudgetBytes) throw new LiftBudgetException(allocated, BudgetBytes) { LastInstructionForm = LastInstructionForm };
    }

    public CilInstructionCollection IL => il;
    public ModuleDefinition Module => module;
    public NativeIntrinsics Intrinsics => intrinsics;

    /// <summary>A context emitting into a temporary instruction list (spill /
    /// phi splices) with every proof delegate of this context preserved:
    /// dropping them would turn proven field/struct forms back into native
    /// residue at exactly the join points that splice them in.</summary>
    public EmitContext CloneFor(CilInstructionCollection target) => new(target, module, intrinsics)
    {
        Log = Log,
        InfoLog = InfoLog,
        AliasNotes = AliasNotes,
        AllocatedAtStart = AllocatedAtStart,
        BudgetBytes = BudgetBytes,
        NewLocal = NewLocal,
        TryEmitSingleFieldStruct = TryEmitSingleFieldStruct,
        TryEmitStructFieldValue = TryEmitStructFieldValue,
        TryEmitChunkFieldValue = TryEmitChunkFieldValue,
        BoxProducerShape = BoxProducerShape,
    };

    public void Native(string text)
    {
        il.Add(CilOpCodes.Ldstr, text);
        il.Add(CilOpCodes.Call, intrinsics.Asm);
    }
}

/// <summary>Per-method lift budget exceeded; the body declines as visible residue.</summary>
internal sealed class LiftBudgetException(long allocated, long budget)
    : Exception($"lift budget exceeded: {allocated / (1024 * 1024):N0} MiB allocated lifting one method " +
                $"(budget {budget / (1024 * 1024):N0} MiB); body left as visible residue " +
                "(raise IL2CPPSTUDIO_LIFT_BUDGET_BYTES to lift it)")
{
    public long Allocated { get; } = allocated;
    public string? LastInstructionForm { get; init; }
}

/// <summary>A symbolic value produced while lifting a basic block (expression tree over registers/memory).</summary>
public abstract class Expr
{
    public abstract ValueKind Kind { get; }
    public virtual TypeSignature? Type => null;
    public abstract void Emit(EmitContext ctx);
    /// <summary>True for values that are only meaningful as addresses (TypeInfo, static base, ...), never as CIL values.</summary>
    public virtual bool IsMarker => false;
    public virtual string Describe() => GetType().Name;

    /// <summary>Formats the base of an unresolved native memory read.</summary>
    internal virtual string DescribeAddress() => Describe();

    /// <summary>
    /// Expanded tree size (shared subtrees counted per use, as emission would),
    /// saturated at <paramref name="cap"/>. Unrolled crypto-style bodies build
    /// expression DAGs whose expansion is exponential; the lift budget declines
    /// those visibly instead of exhausting memory emitting them.
    /// </summary>
    internal long ExpandedSizeCapped(long cap)
    {
        var memo = new Dictionary<Expr, long>(ReferenceEqualityComparer.Instance);
        var stack = new Stack<(Expr, bool)>();
        stack.Push((this, false));
        while (stack.Count > 0)
        {
            var (expr, expanded) = stack.Pop();
            if (memo.ContainsKey(expr)) continue;
            if (!expanded)
            {
                stack.Push((expr, true));
                foreach (var child in ChildrenOf(expr))
                    if (child is not null && !memo.ContainsKey(child)) stack.Push((child, false));
                continue;
            }
            long size = 1;
            foreach (var child in ChildrenOf(expr))
            {
                if (child is null) continue;
                size += memo.GetValueOrDefault(child, 1);
                if (size >= cap) { size = cap; break; }
            }
            memo[expr] = size;
        }
        return memo.GetValueOrDefault(this, 1);
    }

    private static IEnumerable<Expr> ChildrenOf(Expr expr) => expr switch
    {
        BinaryExpr b => [b.Left, b.Right],
        CompareExpr c => [c.Left, c.Right],
        UnaryExpr u => [u.Operand],
        ConvExpr c => [c.Operand],
        IsInstExpr i => [i.Operand],
        UnboxExpr u => [u.Value],
        FieldExpr f => [f.Instance],
        ArrayLengthExpr a => [a.Array],
        ArrayElementExpr a => [a.Array, a.Index],
        ArrayBoundsExpr a => [a.Array],
        ArrayDimensionLengthExpr a => [a.Array],
        Array2DElementExpr a => [a.Array, a.Index0, a.Index1],
        IndirectExpr i => [i.Pointer],
        IndirectStructExpr i => [i.Address],
        CondSelectExpr c => [c.Cond, c.TrueVal, c.FalseVal],
        AddressExpr a => [a.Target],
        StructChunkExpr s => [s.Source],
        MarkerExpr m when m.Base is not null => [m.Base],
        _ => [],
    };

    public static ITypeDefOrRef TypeToken(TypeSignature sig) =>
        sig is TypeDefOrRefSignature tdr ? tdr.Type
        : sig is CorLibTypeSignature cl ? cl.Type
        : new TypeSpecification(sig);

    public static ValueKind KindOf(TypeSignature? t)
    {
        if (t is null) return ValueKind.I8;
        if (EnumRegistry.TryGetUnderlying(t, out var underlying)) return underlying;
        return t.ElementType switch
        {
            AsmResolver.PE.DotNet.Metadata.Tables.ElementType.Boolean or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.Char
                or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.I1 or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.U1
                or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.I2 or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.U2
                or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.I4 or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.U4 => ValueKind.I4,
            AsmResolver.PE.DotNet.Metadata.Tables.ElementType.I8 or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.U8 => ValueKind.I8,
            AsmResolver.PE.DotNet.Metadata.Tables.ElementType.R4 => ValueKind.R4,
            AsmResolver.PE.DotNet.Metadata.Tables.ElementType.R8 => ValueKind.R8,
            AsmResolver.PE.DotNet.Metadata.Tables.ElementType.I or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.U
                or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.Ptr => ValueKind.Native,
            AsmResolver.PE.DotNet.Metadata.Tables.ElementType.Void => ValueKind.Void,
            AsmResolver.PE.DotNet.Metadata.Tables.ElementType.ValueType => ValueKind.Struct,
            AsmResolver.PE.DotNet.Metadata.Tables.ElementType.GenericInst => t.IsValueType ? ValueKind.Struct : ValueKind.Ref,
            AsmResolver.PE.DotNet.Metadata.Tables.ElementType.Var or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.MVar => ValueKind.Ref,
            _ => ValueKind.Ref,
        };
    }

    /// <summary>Emits <paramref name="e"/> converted to <paramref name="target"/> (numeric conversions or reinterpretation).</summary>
    /// <param name="numeric">True only for explicit conversions (cvt*): int?float is then a value conversion, not a bit move.</param>
    public static void EmitAs(EmitContext ctx, Expr e, TypeSignature target, bool numeric = false)
    {
        // Full-coverage struct chunk: the chunk provably is the whole struct value or
        // exactly one field, so a consumer asking for that exact type gets the proven
        // value, not native residue. Any other target type declines to the chunk's
        // honest native form. Kill-switch ablates the rule for measurement.
        if (e is StructChunkExpr chunk)
        {
            var proven = chunk.ProvenValue;
            var match = proven?.Type is { } provenType
                && SignatureComparer.Default.Equals(provenType, target);
            Diagnostics.ShapeCounters.Hit(
                $"struct-chunk-emitas:coverage={chunk.Coverage}:target={KindOf(target)}:match={(match ? "yes" : "no")}");
            if (match && !EnvSwitches.IsOn(EnvSwitches.NoStructFullCoverage))
            {
                proven!.Emit(ctx);
                return;
            }
            // Field-wise packed bits: a numeric/float consumer asking for the
            // chunk's register bits gets the exact reconstruction. A typed
            // struct or reference consumer still declines to native residue.
            if (!match && chunk.PackedValue is { } packed
                && KindOf(target) is ValueKind.I4 or ValueKind.I8 or ValueKind.Native
                    or ValueKind.R4 or ValueKind.R8
                && target is not ByReferenceTypeSignature
                && !EnvSwitches.IsOn(EnvSwitches.NoStructPackedChunk))
            {
                Diagnostics.ShapeCounters.Hit(
                    $"struct-chunk-packed-emitas:target={KindOf(target)}:coverage={chunk.Coverage}");
                EmitAs(ctx, packed, target, numeric);
                return;
            }
            // A primitive consumer narrower than the chunk reads its low
            // bytes: when those bytes are exactly one proven field of the
            // whole struct (lane 0 of a 16-byte value, a nullable flag),
            // emit that field instead of the chunk residue.
            if (!match && target is not ByReferenceTypeSignature
                && ctx.TryEmitChunkFieldValue?.Invoke(ctx, chunk, target) == true)
                return;
        }
        var tk = KindOf(target);
        // A ref-like struct flowing into a numeric slot is passed by its native address,
        // never boxed: emit the address of the lvalue instead of the value. This must be
        // checked before the AddressExpr unwrap below, which is exactly how entry state
        // seeds by-pointer struct parameters.
        if (e is AddressExpr addr && addr.Target.Kind == ValueKind.Struct
            && tk is ValueKind.I4 or ValueKind.I8 or ValueKind.Native
            && target is not ByReferenceTypeSignature
            && (addr.Target.Type is ByReferenceTypeSignature || StubAssemblyBuilder.IsByRefLikeType(addr.Target.Type)))
        {
            e.Emit(ctx);
            if (tk == ValueKind.I8) ctx.IL.Add(CilOpCodes.Conv_I8);
            else if (tk == ValueKind.I4) ctx.IL.Add(CilOpCodes.Conv_I4);
            return;
        }
        if (e is AddressExpr ae && target is not ByReferenceTypeSignature && tk != ValueKind.Native)
            e = ae.Target;
        // A by-ref ref-like parameter holds its native address: emit it directly for a numeric slot.
        if (e is ArgExpr or LocalExpr && e.Type is ByReferenceTypeSignature byRefValue
            && tk is ValueKind.I4 or ValueKind.I8 or ValueKind.Native
            && target is not ByReferenceTypeSignature
            && StubAssemblyBuilder.IsByRefLikeType(byRefValue))
        {
            e.Emit(ctx);
            if (tk == ValueKind.I8) ctx.IL.Add(CilOpCodes.Conv_I8);
            else if (tk == ValueKind.I4) ctx.IL.Add(CilOpCodes.Conv_I4);
            return;
        }
        if (e is not AddressExpr && e.Kind == ValueKind.Struct
            && tk is ValueKind.I4 or ValueKind.I8 or ValueKind.Native
            && target is not ByReferenceTypeSignature
            && (e.Type is ByReferenceTypeSignature || StubAssemblyBuilder.IsByRefLikeType(e.Type)))
        {
            new AddressExpr(e).Emit(ctx);
            if (tk == ValueKind.I8) ctx.IL.Add(CilOpCodes.Conv_I8);
            else if (tk == ValueKind.I4) ctx.IL.Add(CilOpCodes.Conv_I4);
            return;
        }
        var sk = e.Kind;
        // A zero reached through XMM (`xorps` + `movsd [mem], xmm0`) arrives as a float zero, not as the
        // integer constant the shortcut below was written for: boxed and reinterpreted, a reference field
        // such as a reference field on a builder struct printed as `Reinterpret<…>(0f)` instead of `null`.
        // Bit-exactness matters: -0f has a set sign bit and is not a null pointer.
        var isZero = e is ConstExpr { Value: 0 }
            || e is FloatExpr { Value: var fv } && BitConverter.DoubleToInt64Bits(fv) == 0;
        if (isZero && tk == ValueKind.Ref)
        {
            ctx.IL.Add(CilOpCodes.Ldnull);
            if (target is GenericParameterSignature)
                ctx.IL.Add(CilOpCodes.Unbox_Any, TypeToken(target));
            return;
        }
        // An all-zero primitive flowing into a struct slot is default(T):
        // every byte is proven zero, so initobj on a fresh local is exact.
        if (isZero && tk == ValueKind.Struct && target is not ByReferenceTypeSignature
            && ctx.NewLocal is { } newLocal)
        {
            var temp = newLocal(target);
            ctx.IL.Add(CilOpCodes.Ldloca, temp);
            ctx.IL.Add(CilOpCodes.Initobj, TypeToken(target));
            ctx.IL.Add(CilOpCodes.Ldloc, temp);
            return;
        }
        // Packed float lanes flowing into a float-lane struct slot
        // construct that struct from exactly the lanes it names; extra
        // register lanes are not part of the value. Fewer lanes than
        // the struct has declines rather than inventing components.
        if (tk == ValueKind.Struct && target is not ByReferenceTypeSignature
            && e is PackedFloatsExpr or PackedFloat4Expr
            && PackedFloatHelpers.TryEmitPackedFloatStructCtor(ctx, target,
                PackedFloatHelpers.ExpandPackedToFloatLanes([e])))
            return;
        // A primitive flowing into a single-field struct slot whose one field
        // covers the whole value constructs that struct exactly.
        if (tk == ValueKind.Struct && sk is ValueKind.I4 or ValueKind.I8 or ValueKind.R4 or ValueKind.R8
            && target is not ByReferenceTypeSignature
            && ctx.TryEmitSingleFieldStruct?.Invoke(ctx, e, target) == true)
            return;
        // A single-field struct flowing into a primitive slot of the same size
        // is exactly its sole field's value.
        if (sk == ValueKind.Struct && tk is ValueKind.I4 or ValueKind.I8 or ValueKind.R4 or ValueKind.R8
            or ValueKind.Native
            && ctx.TryEmitStructFieldValue?.Invoke(ctx, e, target) == true)
            return;
        if (!numeric && IsBitMove(sk, tk))
        {
            // x86 moves floats through GPRs/immediates as raw bits (mov [mem], 41F00000h == 30f); only cvt* converts.
            switch (e)
            {
                case ConstExpr c when tk == ValueKind.R4: ctx.IL.Add(CilOpCodes.Ldc_R4, BitConverter.Int32BitsToSingle(unchecked((int)c.Value))); return;
                case ConstExpr c when tk == ValueKind.R8: ctx.IL.Add(CilOpCodes.Ldc_R8, BitConverter.Int64BitsToDouble(c.Value)); return;
                case FloatExpr f when tk == ValueKind.I4: ctx.IL.Add(CilOpCodes.Ldc_I4, BitConverter.SingleToInt32Bits((float)f.Value)); return;
                case FloatExpr f when tk == ValueKind.I8: ctx.IL.Add(CilOpCodes.Ldc_I8, BitConverter.DoubleToInt64Bits(f.Value)); return;
            }
            e.Emit(ctx);
            // A raw-bit move between integer and floating-point kinds is exactly
            // BitConverter's bit reinterpretation (netstandard2.1 BCL surface):
            // emit the real managed operation instead of a native intrinsic.
            // Width changes follow x64 register semantics: narrowing takes the
            // low bits, widening a 32-bit value zero-extends.
            EmitBitReinterpret(ctx, sk, tk);
            return;
        }
        if (tk == ValueKind.Ref && sk != ValueKind.Ref)
            Diagnostics.ShapeCounters.Hit(
                $"emit-as-ref:expr={e.GetType().Name}/{sk}:typed={(e.Type is null ? "no" : "yes")}"
                + $":target={target.ElementType}");
        if (sk == ValueKind.Ref && tk is ValueKind.I4 or ValueKind.I8
                or ValueKind.R4 or ValueKind.R8 or ValueKind.Native)
            CountRefPrimitiveConsumer("emit-as", e, null);
        if (e is NativeExpr native)
            Diagnostics.ShapeCounters.Hit(
                $"native-consumer:emit-as:producer={native.Producer ?? "untagged"}"
                + $":from={sk}:to={tk}");
        e.Emit(ctx);
        Convert(ctx, sk, tk, target, e.Type, producer: e.GetType().Name, producerExpr: e);
    }

    /// <summary>
    /// Constraint-style consumer provenance for a reference value flowing
    /// into a primitive slot (the Reinterpret&lt;primitive&gt; residue
    /// family): which producer form carries the reference (field load,
    /// local, argument, ...), which consumer demands primitive bits
    /// (binary operator, ordered comparison, typed slot), and what the
    /// other operand looks like generically. A field load whose declared
    /// type is a reference has no honest primitive form unless the
    /// consumer itself is a reference operation in disguise (equality,
    /// null test); this counter names whether that is the case instead
    /// of guessing. Generic categories only, no names.
    /// </summary>
    internal static void CountRefPrimitiveConsumer(string consumer, Expr e, Expr? other)
    {
        if (!Diagnostics.ShapeCounters.Enabled) return;
        static string TypeCategory(TypeSignature? t) => t switch
        {
            null => "untyped",
            GenericParameterSignature => "typeparam",
            SzArrayTypeSignature => "array",
            _ => t.ElementType.ToString(),
        };
        static string OtherForm(Expr? o) => o switch
        {
            null => "none",
            ConstExpr { Value: 0 } => "const-zero",
            ConstExpr { Value: 1 } => "const-one",
            ConstExpr { Value: -1 } => "const-neg-one",
            ConstExpr c when c.Value > 0 && (c.Value & (c.Value + 1)) == 0 => "const-mask",
            ConstExpr c when c.Value > 0 && (c.Value & (c.Value - 1)) == 0 => "const-pow2",
            ConstExpr c when c.Value is > -0x10000 and < 0x10000 => "const-small",
            ConstExpr => "const-other",
            _ => $"{o.GetType().Name}/{o.Kind}",
        };
        Diagnostics.ShapeCounters.Hit(
            $"ref-primitive-consumer:{consumer}:producer={e.GetType().Name}"
            + $":srctype={TypeCategory(e.Type)}:other={OtherForm(other)}");
    }

    /// <summary>Integer ↔ floating-point flows that are register/memory bit moves rather than numeric conversions.</summary>
    public static bool IsBitMove(ValueKind from, ValueKind to) =>
        (from is ValueKind.I4 or ValueKind.I8 && to is ValueKind.R4 or ValueKind.R8) || (from is ValueKind.R4 or ValueKind.R8 && to is ValueKind.I4 or ValueKind.I8);

    /// <summary>
    /// Emits a raw-bit reinterpretation of the value on the stack via
    /// <c>System.BitConverter</c> bit methods — the exact managed semantics of
    /// an x64 register/memory bit move, with no native intrinsic residue.
    /// </summary>
    internal static void EmitBitReinterpret(EmitContext ctx, ValueKind from, ValueKind to)
    {
        var f = ctx.Module.CorLibTypeFactory;
        var bitConverter = new TypeReference(ctx.Module, f.CorLibScope, "System", "BitConverter");
        void Call(string name, TypeSignature ret, TypeSignature arg) =>
            ctx.IL.Add(CilOpCodes.Call,
                new MemberReference(bitConverter, name, MethodSignature.CreateStatic(ret, [arg])));
        switch ((from, to))
        {
            case (ValueKind.I4, ValueKind.R4):
                Call("Int32BitsToSingle", f.Single, f.Int32); break;
            case (ValueKind.I8, ValueKind.R4):
                ctx.IL.Add(CilOpCodes.Conv_I4);
                Call("Int32BitsToSingle", f.Single, f.Int32); break;
            case (ValueKind.I8, ValueKind.R8):
                Call("Int64BitsToDouble", f.Double, f.Int64); break;
            case (ValueKind.I4, ValueKind.R8):
                ctx.IL.Add(CilOpCodes.Conv_U8);
                Call("Int64BitsToDouble", f.Double, f.Int64); break;
            case (ValueKind.R4, ValueKind.I4):
                Call("SingleToInt32Bits", f.Int32, f.Single); break;
            case (ValueKind.R4, ValueKind.I8):
                Call("SingleToInt32Bits", f.Int32, f.Single);
                ctx.IL.Add(CilOpCodes.Conv_U8); break;
            case (ValueKind.R8, ValueKind.I8):
                Call("DoubleToInt64Bits", f.Int64, f.Double); break;
            case (ValueKind.R8, ValueKind.I4):
                Call("DoubleToInt64Bits", f.Int64, f.Double);
                ctx.IL.Add(CilOpCodes.Conv_I4); break;
            default:
                throw new ArgumentOutOfRangeException(nameof(from), $"{from} -> {to} is not a bit move");
        }
    }

    public static void Convert(EmitContext ctx, ValueKind from, ValueKind to, TypeSignature target,
        TypeSignature? sourceType = null, bool exactBox = true, string producer = "unknown",
        Expr? producerExpr = null)
    {
        var il = ctx.IL;
        var src = sourceType is ByReferenceTypeSignature sbr ? sbr.BaseType : sourceType;
        var reinterpTarget = target is ByReferenceTypeSignature brt ? brt.BaseType : target;
        // Reinterpret ceiling by generic conversion shape: which kind pair and
        // type categories still need the placeholder, so a proof slice (exact
        // cast, unbox, enum backing) targets a measured form.
        if ((from == ValueKind.Struct && to == ValueKind.Struct && src is not null
                && !SignatureComparer.Default.Equals(src, reinterpTarget))
            || (from != to && (to is ValueKind.Ref or ValueKind.Struct
                || from is ValueKind.Ref or ValueKind.Struct)))
        {
            static string Category(TypeSignature? t) => t switch
            {
                null => "untyped",
                GenericParameterSignature => "typeparam",
                SzArrayTypeSignature => "array",
                _ when t.ElementType is E.Boolean or E.Char or E.I1 or E.U1 or E.I2 or E.U2
                    or E.I4 or E.U4 or E.I8 or E.U8 or E.R4 or E.R8 => "primitive",
                _ when t.IsValueType => "struct",
                _ => t.ElementType.ToString(),
            };
            Diagnostics.ShapeCounters.Hit(
                $"convert-reinterpret:from={from}:to={to}:src={Category(src)}:target={Category(reinterpTarget)}"
                + $":same={(src is not null && SignatureComparer.Default.Equals(src, reinterpTarget) ? "yes" : "no")}");
        }
        if (from == ValueKind.Struct && to == ValueKind.Struct)
        {
            if (src is not null && !SignatureComparer.Default.Equals(src, reinterpTarget))
            {
                il.Add(CilOpCodes.Box, src.ToTypeDefOrRef());
                il.Add(CilOpCodes.Call, new MethodSpecification(ctx.Intrinsics.Reinterpret, new GenericInstanceMethodSignature([reinterpTarget])));
            }
            return;
        }
        if (from == ValueKind.Ref && to == ValueKind.Ref)
        {
            if (src is GenericParameterSignature && reinterpTarget is not GenericParameterSignature)
            {
                il.Add(CilOpCodes.Box, TypeToken(src));
                return;
            }
            if (src is not GenericParameterSignature && reinterpTarget is GenericParameterSignature)
            {
                il.Add(CilOpCodes.Unbox_Any, TypeToken(reinterpTarget));
                return;
            }
            if (src is not null && reinterpTarget is not GenericParameterSignature && reinterpTarget.ElementType != E.Object
                && !SignatureComparer.Default.Equals(src, reinterpTarget)
                && (src.ElementType == E.Object || src.FullName == "UnityEngine.Object"))
            {
                il.Add(CilOpCodes.Castclass, TypeToken(reinterpTarget));
            }
            return;
        }
        if (from == to) return;
        switch (to)
        {
            case ValueKind.I4 when from is ValueKind.I8 or ValueKind.Native or ValueKind.R4 or ValueKind.R8:
                il.Add(target.ElementType == AsmResolver.PE.DotNet.Metadata.Tables.ElementType.U4 ? CilOpCodes.Conv_U4 : CilOpCodes.Conv_I4); return;
            case ValueKind.I8 when from is ValueKind.I4 or ValueKind.Native or ValueKind.R4 or ValueKind.R8:
                il.Add(target.ElementType == AsmResolver.PE.DotNet.Metadata.Tables.ElementType.U8 ? CilOpCodes.Conv_U8 : CilOpCodes.Conv_I8); return;
            case ValueKind.R4 when from is ValueKind.I4 or ValueKind.I8 or ValueKind.R8 or ValueKind.Native:
                il.Add(CilOpCodes.Conv_R4); return;
            case ValueKind.R8 when from is ValueKind.I4 or ValueKind.I8 or ValueKind.R4 or ValueKind.Native:
                il.Add(CilOpCodes.Conv_R8); return;
            case ValueKind.Native when from is ValueKind.I4 or ValueKind.I8:
                il.Add(CilOpCodes.Conv_I); return;
            case ValueKind.Ref or ValueKind.Struct when from is not (ValueKind.Ref or ValueKind.Struct):
            case ValueKind.Struct when from == ValueKind.Ref:
            case ValueKind.Ref when from == ValueKind.Struct:
                // A typed value flowing into an object (or ValueType/Enum, or a
                // proven implemented interface) slot is exactly a boxing
                // conversion: box the source type itself, no reinterpretation.
                // The stack kind must match the source type's kind (an enum's
                // underlying kind counts), so the boxed bytes are the value's
                // own; untyped bits, kind mismatches and nullable values
                // decline to residue. Equality-compare operands opt out: a
                // native pointer compared against a small integer is not a
                // boxing conversion.
                if (exactBox && to == ValueKind.Ref && from != ValueKind.Ref
                    && TryEmitExactBox(ctx, from, src, reinterpTarget, producer, producerExpr))
                    return;
                if (from == ValueKind.Struct)
                    il.Add(CilOpCodes.Box, src is { IsValueType: true } ? src.ToTypeDefOrRef() : ctx.Module.CorLibTypeFactory.Object.Type);
                else if (from is ValueKind.I4 or ValueKind.I8 or ValueKind.R4 or ValueKind.R8 or ValueKind.Native)
                    il.Add(CilOpCodes.Box, BoxType(ctx.Module, from));
                il.Add(CilOpCodes.Call, new MethodSpecification(ctx.Intrinsics.Reinterpret, new GenericInstanceMethodSignature([reinterpTarget])));
                return;
            case ValueKind.I4 or ValueKind.I8 or ValueKind.R4 or ValueKind.R8 or ValueKind.Native when from is ValueKind.Ref or ValueKind.Struct:
                if (from == ValueKind.Struct)
                    il.Add(CilOpCodes.Box, src is { IsValueType: true } ? src.ToTypeDefOrRef() : ctx.Module.CorLibTypeFactory.Object.Type);
                il.Add(CilOpCodes.Call, new MethodSpecification(ctx.Intrinsics.Reinterpret, new GenericInstanceMethodSignature([reinterpTarget])));
                return;
        }
    }

    private static bool TryEmitExactBox(EmitContext ctx, ValueKind from, TypeSignature? src, TypeSignature target, string producer = "unknown", Expr? producerExpr = null)
    {
        string? decline = null;
        if (src is null) decline = "untyped";
        else if (!src.IsValueType) decline = "not-value-type";
        else if (KindOf(src) != from) decline = "kind-mismatch";
        else if (src is GenericInstanceTypeSignature { GenericType.FullName: "System.Nullable`1" })
            decline = "nullable";
        if (decline is not null)
        {
            Diagnostics.ShapeCounters.Hit($"exact-box-decline:{decline}:from={from}");
            CountBoxSourceShape(producer, src, target, decline);
            if (Diagnostics.ShapeCounters.Enabled && producerExpr is not null && ctx.BoxProducerShape is { } untypedShapeOf)
                Diagnostics.ShapeCounters.Hit($"exact-box-upstream:{untypedShapeOf(producerExpr, target)}");
            return false;
        }
        var isEnum = EnumRegistry.TryGetUnderlying(src!, out _);
        var plainBox = target.ElementType == E.Object
            || target.FullName == "System.ValueType"
            || (target.FullName == "System.Enum" && isEnum);
        var interfaceBox = !plainBox && ImplementsInterface(src!, target);
        if (!plainBox && !interfaceBox)
        {
            Diagnostics.ShapeCounters.Hit(
                $"exact-box-decline:target:from={from}:target={target.ElementType}");
            CountBoxSourceShape(producer, src, target, "target");
            if (Diagnostics.ShapeCounters.Enabled && producerExpr is not null && ctx.BoxProducerShape is { } shapeOf)
                Diagnostics.ShapeCounters.Hit($"exact-box-upstream:{shapeOf(producerExpr, target)}");
            else if (Diagnostics.ShapeCounters.Enabled && producerExpr is LocalExpr localProducer)
                Diagnostics.ShapeCounters.Hit(
                    $"exact-box-local-assign:{LocalAssignmentShape(ctx, localProducer.Local, target)}");
            return false;
        }
        if (EnvSwitches.IsOn(EnvSwitches.NoExactBox)) return false;
        Diagnostics.ShapeCounters.Hit(
            $"exact-box:from={from}:target={(interfaceBox ? "interface" : target.ElementType.ToString())}");
        ctx.IL.Add(CilOpCodes.Box, TypeToken(src!));
        if (interfaceBox) ctx.IL.Add(CilOpCodes.Castclass, TypeToken(target));
        return true;
    }

    // Assignment shape of a declined local producer from the
    // already-emitted instruction prefix, for lifters without a
    // register tracker (ARM64): what stored into the local and how
    // that relates to the target slot. Generic forms only; framework
    // definition names are fixed vocabulary, other names stay
    // anonymous. Counters only, gated by ShapeCounters.Enabled at
    // the call site.
    private static string LocalAssignmentShape(EmitContext ctx, CilLocalVariable local, TypeSignature target)
    {
        static string Form(TypeSignature? t)
        {
            if (t is not null)
            {
                var def = t is GenericInstanceTypeSignature g ? g.GenericType.FullName : t.FullName;
                if (def.StartsWith("System.", StringComparison.Ordinal)) return def;
            }
            return t switch
            {
                null => "untyped",
                GenericInstanceTypeSignature => "generic-instance",
                SzArrayTypeSignature => "array",
                _ when t.IsValueType => "struct",
                _ => "class",
            };
        }
        string Relation(TypeSignature? t) => t is null ? "none"
            : SignatureComparer.Default.Equals(t, target) ? "target"
            : t is GenericInstanceTypeSignature g && target is GenericInstanceTypeSignature tg
                && g.GenericType.FullName == tg.GenericType.FullName ? "same-definition"
            : !t.IsValueType && !target.IsValueType ? "ref-other" : "unrelated";
        string Describe(CilInstruction? ins) => ins?.OpCode.Code switch
        {
            null => "none",
            CilCode.Call or CilCode.Callvirt =>
                (ins.Operand as IMethodDescriptor)?.DeclaringType?.FullName == Accuracy.CilFeatures.IntrinsicTypeFullName
                    ? $"intrinsic-{(ins.Operand as IMethodDescriptor)?.Name}"
                    : $"call-{Form((ins.Operand as IMethodDescriptor)?.Signature?.ReturnType)}"
                      + $"-{Relation((ins.Operand as IMethodDescriptor)?.Signature?.ReturnType)}",
            CilCode.Ldfld or CilCode.Ldsfld =>
                $"field-{Form((ins.Operand as IFieldDescriptor)?.Signature?.FieldType)}"
                + $"-{Relation((ins.Operand as IFieldDescriptor)?.Signature?.FieldType)}",
            CilCode.Ldloc or CilCode.Ldloc_S or CilCode.Ldloc_0 or CilCode.Ldloc_1
                or CilCode.Ldloc_2 or CilCode.Ldloc_3 =>
                $"ldloc-{Form((ins.Operand as CilLocalVariable)?.VariableType)}"
                + $"-{Relation((ins.Operand as CilLocalVariable)?.VariableType)}",
            CilCode.Ldarg or CilCode.Ldarg_0 or CilCode.Ldarg_1 or CilCode.Ldarg_2
                or CilCode.Ldarg_3 or CilCode.Ldarg_S => "ldarg",
            CilCode.Newobj => "newobj",
            CilCode.Box => "box",
            CilCode.Castclass => (ins.Operand as ITypeDefOrRef)?.FullName is { } castName
                && castName.StartsWith("System.", StringComparison.Ordinal)
                ? $"castclass-{castName.Split('<')[0]}" : "castclass-class",
            CilCode.Ldc_I8 => ins.Operand is long cv
                ? $"ldc_i8-{(cv == 0 ? "zero" : cv is > 0 and < 0x100000 ? "small" : cv < 0 ? "negative" : "large")}"
                : "ldc_i8",
            CilCode.Ldnull => "ldnull",
            CilCode.Ldstr => "ldstr",
            _ => ins!.OpCode.Code.ToString().ToLowerInvariant(),
        };
        var forms = new SortedSet<string>();
        var stores = 0;
        var il = ctx.IL;
        for (var i = 0; i < il.Count; i++)
        {
            var ins = il[i];
            var isStore = ins.OpCode.Code switch
            {
                CilCode.Stloc or CilCode.Stloc_S => ReferenceEquals(ins.Operand, local),
                CilCode.Stloc_0 => local.Index == 0,
                CilCode.Stloc_1 => local.Index == 1,
                CilCode.Stloc_2 => local.Index == 2,
                CilCode.Stloc_3 => local.Index == 3,
                _ => false,
            };
            if (!isStore) continue;
            stores++;
            var form = Describe(i > 0 ? il[i - 1] : null);
            if (form.StartsWith("intrinsic-CallNative", StringComparison.Ordinal))
            {
                var nameClass = "noname";
                for (var j = i - 1; j >= Math.Max(0, i - 60); j--)
                {
                    if (il[j].OpCode.Code != CilCode.Ldstr) continue;
                    var s = il[j].Operand as string ?? "";
                    nameClass = s.StartsWith("sub_", StringComparison.Ordinal) ? "sub"
                        : s.StartsWith("arm64_indirect", StringComparison.Ordinal) ? "indirect"
                        : s.StartsWith("arm64_tail", StringComparison.Ordinal) ? "tail"
                        : s.StartsWith("il2cpp_string", StringComparison.Ordinal) ? "runtime-string"
                        : s.StartsWith("il2cpp_type", StringComparison.Ordinal) ? "runtime-type"
                        : s.StartsWith("il2cpp_class", StringComparison.Ordinal) ? "runtime-class"
                        : s.StartsWith("il2cpp_object", StringComparison.Ordinal) ? "runtime-object"
                        : s.StartsWith("il2cpp_", StringComparison.Ordinal) ? "runtime-other"
                        : "export-name";
                    break;
                }
                form += $":{nameClass}";
            }
            forms.Add(form);
        }
        return $"stores{Math.Min(stores, 8)}:{(forms.Count == 0 ? "none" : string.Join("+", forms.Take(5)))}"
            + $":local={Form(local.VariableType)}:target={Form(target)}";
    }

    /// <summary>
    /// Upstream source-value shape for an exact-box decline: which producer
    /// expression carried the value and what form its assigned type took.
    /// The remaining declines are proven absent from the source type's
    /// interface closure, so the missing evidence is where that type was
    /// assigned upstream (a field load, a call result, a slot phi), not
    /// interface provenance. Generic forms only; no type name leaves here.
    /// </summary>
    private static void CountBoxSourceShape(string producer, TypeSignature? src,
        TypeSignature target, string decline)
    {
        if (!Diagnostics.ShapeCounters.Enabled) return;
        static string Form(TypeSignature? t) => t switch
        {
            null => "untyped",
            GenericParameterSignature => "typeparam",
            GenericInstanceTypeSignature => "generic-instance",
            SzArrayTypeSignature => "array",
            _ when EnumRegistry.TryGetUnderlying(t, out _) => "enum",
            _ when t.ElementType is E.Boolean or E.Char or E.I1 or E.U1 or E.I2 or E.U2
                or E.I4 or E.U4 or E.I8 or E.U8 or E.R4 or E.R8 => "primitive",
            _ when t.IsValueType => "struct",
            _ => "class",
        };
        Diagnostics.ShapeCounters.Hit(
            $"exact-box-src:producer={producer}:srcform={Form(src)}"
            + $":srcnested={(src?.FullName.Contains('+') == true ? "yes" : "no")}"
            + $":srcsystem={(src?.FullName.StartsWith("System.", StringComparison.Ordinal) == true ? "yes" : "no")}"
            + $":targetform={Form(target)}:decline={decline}");
        // Relation between source and target generic arguments: a target
        // whose sole argument is the source type itself is the nullable /
        // wrapper shape (not a box at all); a shared argument is the
        // enumerator-to-interface shape; no shared argument means the
        // assigned source type and the slot type are unrelated, so the
        // missing evidence is the upstream assignment. Generic only.
        static string[] ArgsOf(TypeSignature? t) =>
            t is GenericInstanceTypeSignature g
                ? g.TypeArguments.Select(a => a.FullName).ToArray() : [];
        var srcArgs = ArgsOf(src);
        var targetArgs = ArgsOf(target);
        var relation = src is not null && targetArgs.Length == 1 && targetArgs[0] == src.FullName
            ? "target-of-source"
            : srcArgs.Intersect(targetArgs).Any() ? "shared-arg"
            : targetArgs.Length == 0 ? "target-non-generic" : "unrelated";
        // Fixed BCL vocabulary categories: which well-known generic
        // interface the target definition is, and whether the source is
        // a nested enumerator struct. System names only; no sample
        // identifier is counted or emitted.
        static string TargetCategory(TypeSignature t)
        {
            var def = t.FullName.Split('<')[0];
            return def switch
            {
                "System.Collections.Generic.IEnumerator`1" => "generic-enumerator",
                "System.Collections.Generic.IEnumerable`1" => "generic-enumerable",
                "System.Collections.Generic.ICollection`1" => "generic-collection",
                "System.Collections.Generic.IReadOnlyCollection`1" => "readonly-collection",
                "System.Collections.Generic.IReadOnlyList`1" => "readonly-list",
                "System.Collections.Generic.IList`1" => "generic-list",
                "System.IEquatable`1" => "equatable",
                "System.IComparable`1" => "comparable",
                "System.IDisposable" => "disposable",
                "System.Collections.IEnumerator" => "enumerator",
                "System.Collections.IEnumerable" => "enumerable",
                _ when def.StartsWith("System.", StringComparison.Ordinal) => "other-system",
                _ => "other",
            };
        }
        static string SourceCategory(TypeSignature? t)
        {
            if (t is null) return "untyped";
            var def = t is GenericInstanceTypeSignature g ? g.GenericType.FullName : t.FullName;
            return def.EndsWith("+Enumerator", StringComparison.Ordinal) ? "nested-enumerator"
                : def.Contains('+') ? "nested-other"
                : def.StartsWith("System.", StringComparison.Ordinal) ? "system" : "other";
        }
        Diagnostics.ShapeCounters.Hit(
            $"exact-box-category:src={SourceCategory(src)}:target={TargetCategory(target)}:decline={decline}");
        var targetArgForm = targetArgs.Length == 0 ? "none"
            : target is GenericInstanceTypeSignature gt
                ? string.Join("+", gt.TypeArguments.Select(a => Form(a))) : "none";
        Diagnostics.ShapeCounters.Hit(
            $"exact-box-targetarg:{targetArgForm}:decline={decline}:relation={relation}");
        Diagnostics.ShapeCounters.Hit(
            $"exact-box-relation:{relation}:decline={decline}"
            + $":targetsystem={(target.FullName.StartsWith("System.", StringComparison.Ordinal) ? "yes" : "no")}"
            + $":targetnested={(target.FullName.Contains('+') ? "yes" : "no")}"
            + $":srcargs{Math.Min(srcArgs.Length, 4)}:targetargs{Math.Min(targetArgs.Length, 4)}");
        // BCL definition identity for system sources/targets (fixed
        // framework vocabulary, generic arguments stripped): which exact
        // framework pair declines, so a missing interface-closure hop or
        // a wrapper shape is named instead of guessed. Non-system
        // definitions stay anonymous. Arg composition: whether a target
        // argument is built from the source arguments (the
        // enumerator-to-enumerator-of-pair shape) or vice versa.
        static string BclDef(TypeSignature? t)
        {
            if (t is null) return "untyped";
            var def = t is GenericInstanceTypeSignature g ? g.GenericType.FullName : t.FullName;
            return def.StartsWith("System.", StringComparison.Ordinal) ? def : "other";
        }
        var composition = targetArgs.Any(a => srcArgs.Length > 0
                && srcArgs.All(s => a.Contains(s, StringComparison.Ordinal)))
            ? "target-arg-of-src-args"
            : srcArgs.Any(a => targetArgs.Length > 0
                && targetArgs.All(s => a.Contains(s, StringComparison.Ordinal)))
                ? "src-arg-of-target-args" : "none";
        Diagnostics.ShapeCounters.Hit(
            $"exact-box-bcl:src={BclDef(src)}:target={BclDef(target)}"
            + $":composition={composition}:decline={decline}");
    }

    /// <summary>
    /// True only when both definitions resolve in-module and the source type's
    /// interface closure (direct and inherited interfaces) contains the target
    /// interface by exact full name. Unresolvable or generic-argument-mismatched
    /// pairs decline; nothing is assumed from the flow alone.
    /// </summary>
    private static bool ImplementsInterface(TypeSignature src, TypeSignature target)
    {
        if (ResolveDefinition(target) is { } targetDef && !targetDef.IsInterface)
        {
            Diagnostics.ShapeCounters.Hit("exact-box-interface-decline:target-not-interface");
            return false;
        }
        if (ResolveDefinition(src) is not { } srcDef)
        {
            // Primitive and enum sources have no in-module definition, but
            // their BCL interface sets are fixed: an exact full-name match
            // against that set is the proof, nothing is inferred from flow.
            if (PrimitiveImplementsInterface(src, target.FullName)) return true;
            // Source-side provenance: the metadata interface closure of the
            // external definition, carried across modules by the registry,
            // is the same declaration its own stub module emits. An exact
            // closure match proves the box; anything else still declines.
            if (InterfaceRegistry.Implements(src, target.FullName))
            {
                Diagnostics.ShapeCounters.Hit("exact-box-interface:registry");
                return true;
            }
            Diagnostics.ShapeCounters.Hit(
                $"exact-box-interface-decline:src-unresolved:targetresolved{(ResolveDefinition(target) is null ? "no" : "yes")}");
            return false;
        }
        // An external generic interface target has no in-module definition,
        // but the source definition's interface list is itself the proof:
        // a match there names an implemented interface with exact generic
        // arguments (substituting the source instance's arguments for its
        // type parameters), so no target resolution is needed. A class
        // target can never match through the interface list.
        var seen = new HashSet<string>(StringComparer.Ordinal);
        var queue = new Queue<TypeDefinition>();
        queue.Enqueue(srcDef);
        while (queue.Count > 0)
        {
            var def = queue.Dequeue();
            foreach (var implementation in def.Interfaces)
            {
                var iface = implementation.Interface;
                if (iface is null) continue;
                var ifaceSig = iface is TypeSpecification spec ? spec.Signature : null;
                var substituted = ifaceSig is null ? null : SubstituteSourceArgs(ifaceSig, src);
                if (iface.FullName == target.FullName
                    || substituted is not null && substituted.FullName == target.FullName)
                {
                    Diagnostics.ShapeCounters.Hit(
                        $"exact-box-interface:generic{(target is GenericInstanceTypeSignature ? "yes" : "no")}");
                    return true;
                }
                if (seen.Add(iface.FullName)
                    && (iface as TypeDefinition ?? (ifaceSig is null ? null : ResolveDefinition(ifaceSig))) is { } ifaceDef)
                    queue.Enqueue(ifaceDef);
            }
            if (def.BaseType is TypeDefinition baseDef && seen.Add("base:" + baseDef.FullName))
                queue.Enqueue(baseDef);
        }
        // The in-module walk cannot follow inheritance through an external
        // interface definition; the metadata closure can, with the same
        // exact-name proof.
        if (InterfaceRegistry.Implements(src, target.FullName))
        {
            Diagnostics.ShapeCounters.Hit("exact-box-interface:registry-closure");
            return true;
        }
        Diagnostics.ShapeCounters.Hit(
            $"exact-box-interface-decline:not-implemented:ifaces{Math.Min(seen.Count, 8)}");
        return false;
    }

    /// <summary>
    /// Substitutes a generic source instance's type arguments for the type
    /// parameters in an implemented-interface signature, so
    /// <c>Pair&lt;int&gt; : IEquatable&lt;Pair&lt;T&gt;&gt;</c> compares as
    /// <c>IEquatable&lt;Pair&lt;int&gt;&gt;</c>. Non-generic sources and
    /// signatures without type parameters return unchanged.
    /// </summary>
    internal static TypeSignature SubstituteSourceArgs(TypeSignature sig, TypeSignature src)
    {
        if (src is not GenericInstanceTypeSignature instance) return sig;
        return sig switch
        {
            GenericParameterSignature { ParameterType: GenericParameterType.Type, Index: var index }
                when index >= 0 && index < instance.TypeArguments.Count =>
                instance.TypeArguments[index],
            GenericInstanceTypeSignature generic => new GenericInstanceTypeSignature(
                generic.GenericType, generic.IsValueType,
                generic.TypeArguments.Select(a => SubstituteSourceArgs(a, src)).ToArray()),
            SzArrayTypeSignature array => new SzArrayTypeSignature(
                SubstituteSourceArgs(array.BaseType, src)),
            _ => sig,
        };
    }

    /// <summary>
    /// Fixed BCL interface sets for primitive and enum values (the
    /// netstandard2.1 surface): comparable/convertible/formattable plus the
    /// generic comparable/equatable of the type itself. IntPtr/UIntPtr only
    /// claim equatable, whose presence is profile-stable.
    /// </summary>
    private static bool PrimitiveImplementsInterface(TypeSignature src, string targetFullName)
    {
        if (EnumRegistry.TryGetUnderlying(src, out _))
            return targetFullName is "System.IComparable" or "System.IFormattable" or "System.IConvertible";
        var self = src.FullName;
        return self switch
        {
            "System.Boolean" or "System.Char" =>
                targetFullName is "System.IComparable" or "System.IConvertible"
                || targetFullName == $"System.IComparable`1<{self}>"
                || targetFullName == $"System.IEquatable`1<{self}>",
            "System.SByte" or "System.Byte" or "System.Int16" or "System.UInt16"
                or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64"
                or "System.Single" or "System.Double" =>
                targetFullName is "System.IComparable" or "System.IFormattable" or "System.IConvertible"
                || targetFullName == $"System.IComparable`1<{self}>"
                || targetFullName == $"System.IEquatable`1<{self}>",
            "System.IntPtr" or "System.UIntPtr" =>
                targetFullName == $"System.IEquatable`1<{self}>",
            _ => false,
        };
    }

    // Definition-backed types only: resolving an external reference here
    // would search assemblies on a hot emission path and prove nothing the
    // in-module stub definitions do not already state.
    private static TypeDefinition? ResolveDefinition(TypeSignature type) => type switch
    {
        TypeDefOrRefSignature { Type: TypeDefinition def } => def,
        GenericInstanceTypeSignature { GenericType: TypeDefinition def } => def,
        _ => null,
    };

    private static ITypeDefOrRef BoxType(ModuleDefinition m, ValueKind k) => k switch
    {
        ValueKind.I4 => m.CorLibTypeFactory.Int32.Type,
        ValueKind.R4 => m.CorLibTypeFactory.Single.Type,
        ValueKind.R8 => m.CorLibTypeFactory.Double.Type,
        ValueKind.Native => m.CorLibTypeFactory.IntPtr.Type,
        _ => m.CorLibTypeFactory.Int64.Type,
    };
}

public sealed class ConstExpr(long value, ValueKind kind, bool fromFloatBits = false) : Expr
{
    public long Value => value;
    public bool FromFloatBits => fromFloatBits;
    internal ulong? DataAddress { get; set; }
    public override ValueKind Kind => kind;
    public override void Emit(EmitContext ctx)
    {
        if (kind == ValueKind.I8) ctx.IL.Add(CilOpCodes.Ldc_I8, value);
        else ctx.IL.Add(CilOpCodes.Ldc_I4, unchecked((int)value));
    }
    public override string Describe() => $"0x{value:X}";
}

public sealed class FloatExpr(double value, bool single, bool fullXmmZero = false) : Expr
{
    public double Value => value;
    public bool FullXmmZero => fullXmmZero;
    public override ValueKind Kind => single ? ValueKind.R4 : ValueKind.R8;
    public override void Emit(EmitContext ctx)
    {
        if (single) ctx.IL.Add(CilOpCodes.Ldc_R4, (float)value);
        else ctx.IL.Add(CilOpCodes.Ldc_R8, value);
    }
}

public sealed class ArgExpr(AsmResolver.DotNet.Collections.Parameter parameter, TypeSignature type) : Expr
{
    public AsmResolver.DotNet.Collections.Parameter Parameter => parameter;
    public override TypeSignature Type => type;
    public override ValueKind Kind => KindOf(type);
    public override void Emit(EmitContext ctx) => ctx.IL.Add(CilOpCodes.Ldarg, parameter);
    public override string Describe() => parameter.Name ?? "this";
}

/// <summary>
/// A struct lvalue reached through a native pointer expression (webassembly struct parameters, unboxed buffers):
/// the lvalue's address is exactly what <see cref="Address"/> emits, and reading the value is <c>ldobj T</c>.
/// </summary>
public sealed class IndirectStructExpr(TypeSignature type, Expr address) : Expr
{
    public Expr Address => address;
    public override TypeSignature Type => type;
    public override ValueKind Kind => ValueKind.Struct;
    public override void Emit(EmitContext ctx)
    {
        Address.Emit(ctx);
        ctx.IL.Add(CilOpCodes.Ldobj, type.ToTypeDefOrRef());
    }
}

/// <summary>A value read through a native pointer of known static type (webassembly by-reference parameters).</summary>
public sealed class IndirectExpr(Expr pointer, TypeSignature type) : Expr
{
    public Expr Pointer => pointer;
    public override TypeSignature Type => type;
    public override ValueKind Kind => KindOf(type);
    public override void Emit(EmitContext ctx)
    {
        pointer.Emit(ctx);
        EmitLoad(ctx, type);
    }

    /// <summary>Emits <c>ldind.*</c> for the primitive the signature names (or <c>ldobj</c> for structs).</summary>
    public static void EmitLoad(EmitContext ctx, TypeSignature type)
    {
        var il = ctx.IL;
        if (type is GenericParameterSignature) { il.Add(CilOpCodes.Ldobj, Expr.TypeToken(type)); return; }
        if (KindOf(type) == ValueKind.Struct) { il.Add(CilOpCodes.Ldobj, type.ToTypeDefOrRef()); return; }
        if (KindOf(type) == ValueKind.Ref) { il.Add(CilOpCodes.Ldind_Ref); return; }
        switch (type.ElementType)
        {
            case E.Boolean or E.U1: il.Add(CilOpCodes.Ldind_U1); return;
            case E.I1: il.Add(CilOpCodes.Ldind_I1); return;
            case E.Char or E.U2: il.Add(CilOpCodes.Ldind_U2); return;
            case E.I2: il.Add(CilOpCodes.Ldind_I2); return;
            case E.I4: il.Add(CilOpCodes.Ldind_I4); return;
            case E.U4: il.Add(CilOpCodes.Ldind_U4); return;
            case E.I8 or E.U8: il.Add(CilOpCodes.Ldind_I8); return;
            case E.R4: il.Add(CilOpCodes.Ldind_R4); return;
            case E.R8: il.Add(CilOpCodes.Ldind_R8); return;
            case E.I or E.U or E.Ptr: il.Add(CilOpCodes.Ldind_I); return;
            default: il.Add(CilOpCodes.Ldobj, type.ToTypeDefOrRef()); return;
        }
    }

    /// <summary>Emits <c>stind.*</c> for the primitive the signature names (or <c>stobj</c> for structs).</summary>
    public static void EmitStore(EmitContext ctx, TypeSignature type)
    {
        var il = ctx.IL;
        if (type is GenericParameterSignature) { il.Add(CilOpCodes.Stobj, Expr.TypeToken(type)); return; }
        if (KindOf(type) == ValueKind.Struct) { il.Add(CilOpCodes.Stobj, type.ToTypeDefOrRef()); return; }
        if (KindOf(type) == ValueKind.Ref) { il.Add(CilOpCodes.Stind_Ref); return; }
        switch (type.ElementType)
        {
            case E.Boolean or E.I1 or E.U1: il.Add(CilOpCodes.Stind_I1); return;
            case E.Char or E.I2 or E.U2: il.Add(CilOpCodes.Stind_I2); return;
            case E.I4 or E.U4: il.Add(CilOpCodes.Stind_I4); return;
            case E.I8 or E.U8: il.Add(CilOpCodes.Stind_I8); return;
            case E.R4: il.Add(CilOpCodes.Stind_R4); return;
            case E.R8: il.Add(CilOpCodes.Stind_R8); return;
            case E.I or E.U or E.Ptr: il.Add(CilOpCodes.Stind_I); return;
            default: il.Add(CilOpCodes.Stobj, type.ToTypeDefOrRef()); return;
        }
    }
}

public sealed class LocalExpr(CilLocalVariable local) : Expr
{
    public CilLocalVariable Local => local;
    public override TypeSignature Type => local.VariableType;
    public override ValueKind Kind => KindOf(local.VariableType);
    public override void Emit(EmitContext ctx) => ctx.IL.Add(CilOpCodes.Ldloc, local);
    internal override string DescribeAddress() => local.Index >= 0 ? $"V_{local.Index}" : Describe();
}

/// <summary>Address of a stack slot holding a struct (hidden return buffers, by-ref struct arguments).</summary>
public sealed class StackAddrExpr(int offset, CilLocalVariable? local) : Expr
{
    public int Offset => offset;
    public CilLocalVariable? Local => local;
    public override ValueKind Kind => ValueKind.Native;
    public override void Emit(EmitContext ctx)
    {
        if (local is not null) ctx.IL.Add(CilOpCodes.Ldloc, local);
        else
        {
            ctx.Native($"&stack[0x{offset:X}]");
            ctx.IL.Add(CilOpCodes.Conv_I);
        }
    }
}

public sealed class FieldExpr(Expr instance, IFieldDescriptor fieldRef, TypeSignature type) : Expr
{
    public Expr Instance => instance;
    public IFieldDescriptor Field => fieldRef;
    public override TypeSignature Type => type;
    public override ValueKind Kind => KindOf(type);
    internal override string DescribeAddress() =>
        $"{instance.DescribeAddress()}.{fieldRef.DeclaringType?.FullName}::{fieldRef.Name}";
    public override void Emit(EmitContext ctx)
    {
        if (instance is LocalExpr { Kind: ValueKind.Struct } l) ctx.IL.Add(CilOpCodes.Ldloca, l.Local);
        else if (instance is ThisStructExpr) ctx.IL.Add(CilOpCodes.Ldarg_0);   // ldarg.0 is a T&, valid for ldfld
        else if (instance is IndirectStructExpr ise) ise.Address.Emit(ctx);
        else instance.Emit(ctx);
        ctx.IL.Add(CilOpCodes.Ldfld, fieldRef);
    }
}

public sealed class StaticFieldExpr(IFieldDescriptor fieldRef, TypeSignature type) : Expr
{
    public IFieldDescriptor Field => fieldRef;
    public override TypeSignature Type => type;
    public override ValueKind Kind => KindOf(type);
    internal override string DescribeAddress() => $"{fieldRef.DeclaringType?.FullName}::{fieldRef.Name}";
    public override void Emit(EmitContext ctx) => ctx.IL.Add(CilOpCodes.Ldsfld, fieldRef);
}

public sealed class StringExpr(string value, TypeSignature stringType) : Expr
{
    public string Value => value;
    public override TypeSignature Type => stringType;
    public override ValueKind Kind => ValueKind.Ref;
    public override void Emit(EmitContext ctx) => ctx.IL.Add(CilOpCodes.Ldstr, value);
    public override string Describe() => $"\"{value}\"";
}

public sealed class ArrayLengthExpr(Expr array) : Expr
{
    public Expr Array => array;
    public override ValueKind Kind => ValueKind.I4;
    public override void Emit(EmitContext ctx)
    {
        array.Emit(ctx);
        ctx.IL.Add(CilOpCodes.Ldlen);
        ctx.IL.Add(CilOpCodes.Conv_I4);
    }
}

public sealed class ArrayElementExpr(Expr array, Expr index, TypeSignature elementType) : Expr
{
    public Expr Array => array;
    public Expr Index => index;
    public override TypeSignature Type => elementType;
    public override ValueKind Kind => KindOf(elementType);
    internal override string DescribeAddress() => $"{array.DescribeAddress()}[{index.DescribeAddress()}]";
    public override void Emit(EmitContext ctx)
    {
        array.Emit(ctx);
        EmitAs(ctx, index, ctx.Module.CorLibTypeFactory.Int32);
        ctx.IL.Add(CilOpCodes.Ldelem, elementType.ToTypeDefOrRef());
    }
}

/// <summary>Bounds pointer of a multi-dimensional array; only dimension-length loads consume it.</summary>
public sealed class ArrayBoundsExpr(Expr array, TypeSignature arrayType) : Expr
{
    public Expr Array => array;
    public TypeSignature ArrayType => arrayType;
    public override ValueKind Kind => ValueKind.Native;
    internal override string DescribeAddress() => $"{array.DescribeAddress()}->bounds";
    public override void Emit(EmitContext ctx) => ctx.Native(DescribeAddress());
}

/// <summary><c>array.GetLength(dimension)</c> recovered from a bounds-entry length load.</summary>
public sealed class ArrayDimensionLengthExpr(Expr array, int dimension) : Expr
{
    public Expr Array => array;
    public int Dimension => dimension;
    public override ValueKind Kind => ValueKind.I4;
    internal override string DescribeAddress() => $"{array.DescribeAddress()}.GetLength({dimension})";
    public override void Emit(EmitContext ctx)
    {
        array.Emit(ctx);
        ctx.IL.Add(CilOpCodes.Ldc_I4, dimension);
        var sig = MethodSignature.CreateInstance(
            ctx.Module.CorLibTypeFactory.Int32, [ctx.Module.CorLibTypeFactory.Int32]);
        var arrayType = new TypeReference(ctx.Module, "System", "Array");
        ctx.IL.Add(CilOpCodes.Callvirt, new MemberReference(arrayType, "GetLength", sig));
    }
}

/// <summary><c>array[i, j]</c> recovered from an inlined rank-2 element load.</summary>
public sealed class Array2DElementExpr(Expr array, Expr index0, Expr index1, TypeSignature elementType) : Expr
{
    public Expr Array => array;
    public Expr Index0 => index0;
    public Expr Index1 => index1;
    public override TypeSignature Type => elementType;
    public override ValueKind Kind => KindOf(elementType);
    internal override string DescribeAddress() =>
        $"{array.DescribeAddress()}[{index0.DescribeAddress()}, {index1.DescribeAddress()}]";
    public override void Emit(EmitContext ctx)
    {
        array.Emit(ctx);
        EmitAs(ctx, index0, ctx.Module.CorLibTypeFactory.Int32);
        EmitAs(ctx, index1, ctx.Module.CorLibTypeFactory.Int32);
        var sig = MethodSignature.CreateInstance(elementType,
            [ctx.Module.CorLibTypeFactory.Int32, ctx.Module.CorLibTypeFactory.Int32]);
        ctx.IL.Add(CilOpCodes.Call, new MemberReference(array.Type!.ToTypeDefOrRef(), "Get", sig));
    }
}

public sealed class UnboxExpr(Expr value, TypeSignature targetType) : Expr
{
    public Expr Value => value;
    public override TypeSignature Type => targetType;
    public override ValueKind Kind => KindOf(targetType);
    internal override string DescribeAddress() => $"unbox({value.DescribeAddress()}, {targetType.Name})";
    public override void Emit(EmitContext ctx)
    {
        value.Emit(ctx);
        ctx.IL.Add(CilOpCodes.Unbox_Any, TypeToken(targetType));
    }
}

public sealed class BinaryExpr(CilOpCode op, Expr left, Expr right, ValueKind kind) : Expr
{
    public Expr Left => left;
    public Expr Right => right;
    public CilOpCode Op => op;
    public override ValueKind Kind => kind;
    internal override string DescribeAddress() => $"({op.Mnemonic} {left.DescribeAddress()}, {right.DescribeAddress()})";
    public override void Emit(EmitContext ctx)
    {
        if (left.Kind == ValueKind.Ref && kind != ValueKind.Ref)
            CountRefPrimitiveConsumer($"binary:{op.Code}", left, right);
        if (right.Kind == ValueKind.Ref && kind != ValueKind.Ref)
            CountRefPrimitiveConsumer($"binary:{op.Code}", right, left);
        foreach (var operand in new[] { left, right })
            if (operand is NativeExpr nativeOperand)
                Diagnostics.ShapeCounters.Hit(
                    $"native-consumer:binary:{op.Code}"
                    + $":producer={nativeOperand.Producer ?? "untagged"}:kind={kind}");
        EmitOperand(ctx, left);
        EmitOperand(ctx, right);
        ctx.IL.Add(op);
    }
    private void EmitOperand(EmitContext ctx, Expr e)
    {
        var target = kind switch
        {
            ValueKind.I4 => ctx.Module.CorLibTypeFactory.Int32,
            ValueKind.R4 => ctx.Module.CorLibTypeFactory.Single,
            ValueKind.R8 => ctx.Module.CorLibTypeFactory.Double,
            _ => ctx.Module.CorLibTypeFactory.Int64,
        };
        // A struct chunk operand's low bytes may be a proven field of the
        // whole struct; EmitAs owns that proof, direct emission would leave
        // the chunk as native residue.
        if (e is StructChunkExpr)
        {
            EmitAs(ctx, e, target);
            return;
        }
        e.Emit(ctx);
        if (e.Kind != kind)
            Convert(ctx, e.Kind, kind, target);
    }
}

public sealed class UnaryExpr(CilOpCode op, Expr operand) : Expr
{
    public CilOpCode Op => op;
    public Expr Operand => operand;
    public override ValueKind Kind => operand.Kind;
    public override void Emit(EmitContext ctx) { operand.Emit(ctx); ctx.IL.Add(op); }
}

public sealed class ConvExpr(Expr operand, TypeSignature target) : Expr
{
    public override TypeSignature Type => target;
    public override ValueKind Kind => KindOf(target);
    public Expr Operand => operand;
    public override void Emit(EmitContext ctx) => EmitAs(ctx, operand, target, numeric: true);
}

/// <summary>A boolean comparison (result of cmp/test + condition code).</summary>
public sealed class CompareExpr(Condition cond, Expr left, Expr right) : Expr
{
    public Condition Condition => cond;
    public Expr Left => left;
    public Expr Right => right;
    public override ValueKind Kind => ValueKind.I4;
    public override void Emit(EmitContext ctx)
    {
        var il = ctx.IL;
        // Unordered/ordered tests go through IsNaN so each operand is evaluated exactly once.
        if (cond is Condition.Unordered or Condition.Ordered)
        {
            var fk = left.Kind == ValueKind.R8 || right.Kind == ValueKind.R8 ? ValueKind.R8 : ValueKind.R4;
            EmitIsNaN(ctx, left, fk);
            EmitIsNaN(ctx, right, fk);
            if (cond == Condition.Unordered)
            {
                il.Add(CilOpCodes.Or);
            }
            else
            {
                // !(IsNaN(a) || IsNaN(b)) via the two booleans already on the stack.
                il.Add(CilOpCodes.Or);
                il.Add(CilOpCodes.Ldc_I4_0);
                il.Add(CilOpCodes.Ceq);
            }
            return;
        }
        // EqOrUnordered is (a == b) || IsNaN(a) || IsNaN(b) and OrderedNe is its negation; no single
        // CIL comparison expresses either, so the operands are emitted again for the IsNaN terms.
        // Producers materialize non-trivial operands into locals first (see BranchTranslator), so the
        // repeated emission reads locals rather than re-evaluating a computation.
        if (cond is Condition.EqOrUnordered or Condition.OrderedNe)
        {
            var fk = left.Kind == ValueKind.R8 || right.Kind == ValueKind.R8 ? ValueKind.R8 : ValueKind.R4;
            EmitOperand(ctx, left, fk);
            EmitOperand(ctx, right, fk);
            il.Add(CilOpCodes.Ceq);
            EmitIsNaN(ctx, left, fk);
            il.Add(CilOpCodes.Or);
            EmitIsNaN(ctx, right, fk);
            il.Add(CilOpCodes.Or);
            if (cond == Condition.OrderedNe)
            {
                il.Add(CilOpCodes.Ldc_I4_0);
                il.Add(CilOpCodes.Ceq);
            }
            return;
        }
        // A managed reference is null or a valid object address, so an
        // unsigned ordered comparison of a reference against zero (or
        // one) is exactly a null test: GtUn/GeUn against 0/1 is
        // non-null, LeUn/LtUn against 0/1 is null. The field-load form
        // (ldfld feeding Reinterpret<primitive> before an ldc.i8 zero)
        // is this shape; emitting the reference comparison restores the
        // source operation instead of reinterpreting the pointer bits.
        // Signed comparisons and other constants decline: they would
        // need an address-range proof this slice does not claim.
        if (cond is Condition.GtUn or Condition.LeUn
                or Condition.GeUn or Condition.LtUn
            && !EnvSwitches.IsOn(EnvSwitches.NoRefNullCompare))
        {
            var (refSide, constSide, refFirst) =
                left.Kind == ValueKind.Ref && right is ConstExpr
                    ? (left, (ConstExpr)right, true)
                    : right.Kind == ValueKind.Ref && left is ConstExpr
                        ? (right, (ConstExpr)left, false)
                        : (null, null, false);
            var threshold = cond is Condition.GtUn or Condition.LeUn ? 0 : 1;
            // The constant-first zero forms (0 >u ref, 0 <=u ref) are
            // constants, not null tests, and decline here so the
            // reference producer's own effects stay exactly as lifted.
            // An unconstrained type parameter declines: the reference
            // comparison has no clean source form for it (the exported
            // form does not compile), so it stays visible residue.
            if (refSide is not null && constSide!.Value == threshold
                && refSide.Type is not GenericParameterSignature
                && (refFirst || cond is Condition.GeUn or Condition.LtUn))
            {
                // refFirst: GtUn/GeUn = non-null, LeUn/LtUn = null.
                // constFirst one-forms swap: 1 >=u ref is null,
                // 1 <u ref is non-null.
                var isNullTest = refFirst
                    ? cond is Condition.LeUn or Condition.LtUn
                    : cond is Condition.GeUn;
                Diagnostics.ShapeCounters.Hit(
                    $"ref-null-compare:{cond}:producer={refSide.GetType().Name}"
                    + $":side={(refFirst ? "left" : "right")}");
                refSide.Emit(ctx);
                il.Add(CilOpCodes.Ldnull);
                il.Add(CilOpCodes.Ceq);
                if (!isNullTest)
                {
                    il.Add(CilOpCodes.Ldc_I4_0);
                    il.Add(CilOpCodes.Ceq);
                }
                return;
            }
        }
        var k = OperandKind(left, right, cond);
        if (k != ValueKind.Ref)
        {
            if (left.Kind == ValueKind.Ref)
                CountRefPrimitiveConsumer($"compare:{cond}", left, right);
            if (right.Kind == ValueKind.Ref)
                CountRefPrimitiveConsumer($"compare:{cond}", right, left);
        }
        foreach (var operand in new[] { left, right })
            if (operand is NativeExpr nativeOperand)
                Diagnostics.ShapeCounters.Hit(
                    $"native-consumer:compare:{cond}"
                    + $":producer={nativeOperand.Producer ?? "untagged"}:kind={k}");
        EmitOperand(ctx, left, k);
        EmitOperand(ctx, right, k);
        switch (cond)
        {
            case Condition.Eq: il.Add(CilOpCodes.Ceq); break;
            case Condition.Ne: il.Add(CilOpCodes.Ceq); il.Add(CilOpCodes.Ldc_I4_0); il.Add(CilOpCodes.Ceq); break;
            case Condition.Lt: il.Add(CilOpCodes.Clt); break;
            case Condition.LtUn: il.Add(CilOpCodes.Clt_Un); break;
            case Condition.Gt: il.Add(CilOpCodes.Cgt); break;
            case Condition.GtUn: il.Add(CilOpCodes.Cgt_Un); break;
            // Ordered <= / >=. On floats, negating the unordered-inclusive cgt.un / clt.un
            // keeps NaN false (C# <= / >=); on integers those opcodes are unsigned compares,
            // so signed <= / >= negate the signed cgt / clt instead.
            case Condition.Le: il.Add(k is ValueKind.R4 or ValueKind.R8 ? CilOpCodes.Cgt_Un : CilOpCodes.Cgt); il.Add(CilOpCodes.Ldc_I4_0); il.Add(CilOpCodes.Ceq); break;
            case Condition.LeUn: il.Add(CilOpCodes.Cgt_Un); il.Add(CilOpCodes.Ldc_I4_0); il.Add(CilOpCodes.Ceq); break;
            case Condition.Ge: il.Add(k is ValueKind.R4 or ValueKind.R8 ? CilOpCodes.Clt_Un : CilOpCodes.Clt); il.Add(CilOpCodes.Ldc_I4_0); il.Add(CilOpCodes.Ceq); break;
            case Condition.GeUn: il.Add(CilOpCodes.Clt_Un); il.Add(CilOpCodes.Ldc_I4_0); il.Add(CilOpCodes.Ceq); break;
            // Unordered-inclusive <= / >= (x86 be after a float compare, ARM le/hs): !(a > b) / !(a < b).
            case Condition.LeOrUnordered: il.Add(CilOpCodes.Cgt); il.Add(CilOpCodes.Ldc_I4_0); il.Add(CilOpCodes.Ceq); break;
            case Condition.GeOrUnordered: il.Add(CilOpCodes.Clt); il.Add(CilOpCodes.Ldc_I4_0); il.Add(CilOpCodes.Ceq); break;
        }
    }

    private static void EmitIsNaN(EmitContext ctx, Expr e, ValueKind floatKind)
    {
        EmitOperand(ctx, e, floatKind);
        var module = ctx.Module;
        var f = module.CorLibTypeFactory;
        var isDouble = floatKind == ValueKind.R8;
        var type = new TypeReference(module, f.CorLibScope, "System", isDouble ? "Double" : "Single");
        var sig = MethodSignature.CreateStatic(f.Boolean, [isDouble ? f.Double : f.Single]);
        ctx.IL.Add(CilOpCodes.Call, new MemberReference(type, "IsNaN", sig));
    }

    public static ValueKind OperandKind(Expr a, Expr b) => OperandKind(a, b, Condition.Eq);

    public static ValueKind OperandKind(Expr a, Expr b, Condition cond)
    {
        if (cond is Condition.Eq or Condition.Ne && (a.Kind == ValueKind.Ref || b.Kind == ValueKind.Ref)) return ValueKind.Ref;
        if (a.Kind is ValueKind.R4 or ValueKind.R8 || b.Kind is ValueKind.R4 or ValueKind.R8)
            return a.Kind == ValueKind.R8 || b.Kind == ValueKind.R8 ? ValueKind.R8 : ValueKind.R4;
        if (a.Kind == ValueKind.I8 || b.Kind == ValueKind.I8 || a.Kind == ValueKind.Native || b.Kind == ValueKind.Native) return ValueKind.I8;
        return ValueKind.I4;
    }

    public static void EmitOperand(EmitContext ctx, Expr e, ValueKind k)
    {
        if (k == ValueKind.Ref)
        {
            if (e is ConstExpr { Value: 0 }) { ctx.IL.Add(CilOpCodes.Ldnull); return; }
            e.Emit(ctx);
            if (e.Kind != ValueKind.Ref) EmitAsObject(ctx, e.Kind, e.Type);
            return;
        }
        var f = ctx.Module.CorLibTypeFactory;
        EmitAs(ctx, e, k switch { ValueKind.I4 => f.Int32, ValueKind.R4 => f.Single, ValueKind.R8 => f.Double, _ => f.Int64 });
    }

    private static void EmitAsObject(EmitContext ctx, ValueKind from, TypeSignature? sourceType) =>
        Convert(ctx, from, ValueKind.Ref, ctx.Module.CorLibTypeFactory.Object, sourceType, exactBox: false);
}

/// <summary>
/// Comparison conditions. On float operands the truth sets over {less, equal, greater, unordered}
/// are: Eq {equal}, Ne {less, greater, unordered}, Lt {less}, LtUn {less, unordered},
/// Gt {greater}, GtUn {greater, unordered}, Le {less, equal}, Ge {greater, equal},
/// LeOrUnordered {less, equal, unordered}, GeOrUnordered {greater, equal, unordered},
/// EqOrUnordered {equal, unordered}, OrderedNe {less, greater}, Unordered {unordered},
/// Ordered {less, equal, greater}. LeUn/GeUn are the unsigned-integer &lt;= / &gt;= conditions;
/// on float operands their emission coincides with ordered Le/Ge, so float producers use Le/Ge.
/// </summary>
public enum Condition
{
    Eq, Ne, Lt, LtUn, Gt, GtUn, Le, LeUn, Ge, GeUn,
    LeOrUnordered, GeOrUnordered, EqOrUnordered, OrderedNe, Unordered, Ordered,
}

/// <summary>Value with no CIL equivalent; emitted as NativeIntrinsics.Asm("...") so the output stays honest.</summary>
public sealed class NativeExpr(string text, ValueKind kind = ValueKind.I8) : Expr
{
    public string Text => text;
    internal string? AsmText { get; init; }

    /// <summary>
    /// Generic category of the creation site that produced this residue
    /// (global-read, unknown-register, stack-slot, deref, ...), for the
    /// opt-in shape counters only. The payload text alone does not identify
    /// its producer: a bare identifier with a digit, for example, is the
    /// templated form of several unrelated producers, so near-flip shapes
    /// cannot be ranked or proven without this tag. Never emitted.
    /// </summary>
    internal string? Producer { get; init; }

    /// <summary>Generic producer detail for counters (e.g. a deref's inner
    /// base form and displacement class); never emitted.</summary>
    internal string? ProducerDetail { get; init; }

    public override ValueKind Kind => kind == ValueKind.I8 ? ValueKind.I8 : kind;
    public override void Emit(EmitContext ctx)
    {
        if (Diagnostics.ShapeCounters.Enabled)
            Diagnostics.ShapeCounters.Hit(
                $"native-producer:{Producer ?? "untagged"}:kind={kind}:text={TextClass(AsmText ?? text)}");
        ctx.Native(AsmText ?? text);
        if (kind is ValueKind.I4) ctx.IL.Add(CilOpCodes.Conv_I4);
        else if (kind is ValueKind.Native) ctx.IL.Add(CilOpCodes.Conv_I);
        else if (kind is ValueKind.R4) ctx.IL.Add(CilOpCodes.Conv_R4);
        else if (kind is ValueKind.R8) ctx.IL.Add(CilOpCodes.Conv_R8);
    }
    public override string Describe() => text;
    internal override string DescribeAddress() => AsmText ?? text;

    /// <summary>Generic payload class for counters; carries no identifier from the payload.</summary>
    internal static string TextClass(string payload) =>
        payload.StartsWith("global_", StringComparison.Ordinal) ? "global"
        : payload.StartsWith("*(", StringComparison.Ordinal) ? "deref"
        : payload.StartsWith("stack[", StringComparison.Ordinal)
            || payload.StartsWith("&stack[", StringComparison.Ordinal) ? "stack"
        : payload.StartsWith("stack_arg", StringComparison.Ordinal) ? "stack-arg"
        : payload.StartsWith("arg", StringComparison.Ordinal)
            && payload.Length > 3 && payload[3..].All(char.IsDigit) ? "arg"
        : payload.Contains(' ') ? "instruction"
        : payload.Contains('(') ? "call-shape"
        : payload.Length <= 5 && payload.Any(char.IsDigit) ? "register-like"
        : "bare-id";
}

/// <summary>Address-only runtime values (Il2CppClass*, static field base, MethodInfo*, vtable slot) used for pattern matching.</summary>
/// <remarks><paramref name="usage"/> is the originating runtime-metadata global (exact Il2CppType / method spec), when known.</remarks>
public sealed class MarkerExpr(MarkerKind marker, int index, string text, Expr? baseExpr = null, Registration.MetadataUsage? usage = null) : Expr
{
    public MarkerKind Marker => marker;
    public int Index => index;
    public Expr? Base => baseExpr;
    public Registration.MetadataUsage? Usage => usage;
    internal bool IsEntryMethodInfo { get; init; }
    internal MarkerExpr? Origin { get; init; }
    internal TypeSignature? ResolvedType { get; init; }
    public override bool IsMarker => true;
    public override ValueKind Kind => ValueKind.Native;
    public override void Emit(EmitContext ctx)
    {
        ctx.Native(text);
        ctx.IL.Add(CilOpCodes.Conv_I);
    }
    public override string Describe() => text;
}

/// <summary>Typed <c>isinst</c> reference cast (returns the operand typed as <paramref name="type"/>, or <c>null</c>).</summary>
public sealed class IsInstExpr(Expr operand, TypeSignature type) : Expr
{
    public Expr Operand => operand;
    public override TypeSignature Type => type;
    public override ValueKind Kind => ValueKind.Ref;
    internal override string DescribeAddress() => $"isinst({operand.DescribeAddress()}, {type.Name})";
    public override void Emit(EmitContext ctx)
    {
        if (operand.Kind == ValueKind.Ref) operand.Emit(ctx);
        else EmitAs(ctx, operand, ctx.Module.CorLibTypeFactory.Object);
        ctx.IL.Add(CilOpCodes.Isinst, TypeToken(type));
    }
    public override string Describe() => $"({operand.Describe()} as {type.Name})";
}

/// <summary>Deferred ternary value emitted as a CIL branch only when consumed (avoids eager spills on constant address offsets).</summary>
public sealed class CondSelectExpr(Expr cond, Expr trueVal, Expr falseVal, TypeSignature type) : Expr
{
    public Expr Cond => cond;
    public Expr TrueVal => trueVal;
    public Expr FalseVal => falseVal;
    public override TypeSignature Type => type;
    public override ValueKind Kind => KindOf(type);

    public override void Emit(EmitContext ctx)
    {
        var elseLbl = new CilInstructionLabel();
        var endLbl = new CilInstructionLabel();
        cond.Emit(ctx);
        ctx.IL.Add(CilOpCodes.Brfalse, elseLbl);
        EmitAs(ctx, trueVal, type);
        ctx.IL.Add(CilOpCodes.Br, endLbl);
        elseLbl.Instruction = ctx.IL.Add(CilOpCodes.Nop);
        EmitAs(ctx, falseVal, type);
        endLbl.Instruction = ctx.IL.Add(CilOpCodes.Nop);
    }

    public override string Describe() => $"({cond.Describe()} ? {trueVal.Describe()} : {falseVal.Describe()})";
}

/// <summary>128-bit constant read from a contiguous read-only pool slot (e.g., <c>ldr q0</c>).</summary>
public sealed class Const128Expr(ulong lo, ulong hi) : Expr
{
    public ulong Lo => lo;
    public ulong Hi => hi;
    public override ValueKind Kind => ValueKind.I8;
    public override void Emit(EmitContext ctx) => ctx.IL.Add(CilOpCodes.Ldc_I8, unchecked((long)lo));
    public override string Describe() => $"0x{hi:X16}_{lo:X16}";
}

public enum MarkerKind { TypeInfo, StaticFields, MethodInfo, Klass, VTableEntry, FieldInfo, Il2CppType, ElementClass, InitFlag, RgctxData, MethodPointer }
