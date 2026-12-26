using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Registration;
using E = AsmResolver.PE.DotNet.Metadata.Tables.ElementType;

namespace Il2CppStudio.Core.Lifting.AsmJs;

/// <summary>
/// Direct AST-to-CIL lifter for Unity pre-5.6 WebGL Emscripten <c>asm.js</c> builds.
/// Parses each decompiled <c>asm.js</c> function, resolves <c>STATIC_BASE</c>/metadata-v16
/// lazy init blocks and <c>FUNCTION_TABLE</c> calls, reconstructs stack-allocated structs
/// (like <c>Color</c>/<c>Vector3</c>), and emits clean verifiable CIL via <see cref="MemoryResolver"/>.
/// </summary>
public sealed partial class AsmJsLifter(NativeSymbolizer sym, StubAssemblyBuilder stubs, AsmJsBinaryImage asmJs, IDiagnosticSink sink)
    : IMethodLifter
{
    private readonly Dictionary<string, int> _typeIndex = MemoryResolver.BuildTypeIndex(sym.Model);

    public bool SupportsParallelLifting => false;

    public LiftResult Lift(int methodIndex)
    {
        var def = stubs.GetMethodDef(methodIndex);
        if (def is null)
            return new LiftResult(methodIndex, false, 0, 0, 0, 0, 0, "no stub method");

        var va = sym.Map.GetMethodVa(methodIndex);
        var donorSpec = -1;
        if (va == 0 && !def.IsAbstract && sym.Map.TryGetGenericDonor(methodIndex, out var donorVa, out var specIdx))
        {
            va = donorVa;
            donorSpec = specIdx;
        }
        if (va == 0)
            return new LiftResult(methodIndex, false, 0, 0, 0, 0, 0, "no asm.js slot");

        if (!asmJs.TryGetFunctionSource(va, out var fnName, out var source))
            return new LiftResult(methodIndex, false, 0, 0, 0, 0, 0, $"missing asm.js body at 0x{va:X}");

        var imageIdx = stubs.ImageOfType(sym.Metadata.Methods[methodIndex].DeclaringType);
        if (imageIdx < 0)
            return new LiftResult(methodIndex, false, 0, 0, 0, 0, 0, "no declaring image");

        var stub = stubs.GetModule(imageIdx);
        var module = stub.Module;
        var body = def.CilMethodBody = new CilMethodBody { InitializeLocals = true };
        var mname = sym.MethodName(methodIndex);

        var ctx = new EmitContext(body.Instructions, module, stub.Intrinsics)
        {
            Log = msg => sink.Verbose(DiagnosticCategory.Lifting, DiagnosticCodes.LiftCompleted,
                $"{mname}: {msg}", new() { MethodName = mname, Rva = va }),
        };

        try
        {
            var ast = AsmJsParser.ParseFunction(source);
            var prevAbi = ArgumentLocations.Abi;
            ArgumentLocations.Abi = NativeAbi.Wasm32;
            try
            {
                var emitter = new MethodEmitter(this, sym, stubs, asmJs, stub, module, def, ctx, methodIndex, ast);
                emitter.Emit();
                stub.MarkLifted(methodIndex);
                body.Instructions.OptimizeMacros();
                if (donorSpec >= 0)
                    GenericBodyReparameterizer.Apply(body, module, sym.Registration, stubs, donorSpec);
                var fallbacks = emitter.Fallbacks;
                var unresolved = emitter.UnresolvedCalls;
                var elided = emitter.ElidedChecks;
                return new LiftResult(methodIndex, true, Math.Max(1, ast.Body.Count), body.Instructions.Count, fallbacks, unresolved, elided, null)
                { AliasNotes = ctx.AliasNotes, Ledger = Provenance.LedgerBuilder.FromCounts(null, Math.Max(1, ast.Body.Count), fallbacks, unresolved, elided) };
            }
            finally
            {
                ArgumentLocations.Abi = prevAbi;
            }
        }
        catch (Exception ex)
        {
            body.Instructions.Clear();
            body.Instructions.Add(CilOpCodes.Ldstr, $"asm.js lift ({fnName}): {ex.Message}");
            body.Instructions.Add(CilOpCodes.Call, stub.Intrinsics.Stmt);
            FallbackReturn(body, def);
            sink.Warn(DiagnosticCategory.Lifting, DiagnosticCodes.LiftFailed,
                $"{mname}: {ex.Message}", new() { MethodName = mname, Rva = va });
            return new LiftResult(methodIndex, false, 1, body.Instructions.Count, 1, 0, 0, ex.Message);
        }
    }

    private static void FallbackReturn(CilMethodBody body, MethodDefinition def)
    {
        var ret = def.Signature?.ReturnType;
        var kind = Expr.KindOf(ret);
        switch (kind)
        {
            case ValueKind.Void: break;
            case ValueKind.R4: body.Instructions.Add(CilOpCodes.Ldc_R4, 0f); break;
            case ValueKind.R8: body.Instructions.Add(CilOpCodes.Ldc_R8, 0d); break;
            case ValueKind.I8: body.Instructions.Add(CilOpCodes.Ldc_I8, 0L); break;
            case ValueKind.Ref: body.Instructions.Add(CilOpCodes.Ldnull); break;
            case ValueKind.Struct when ret is not null:
                var loc = new CilLocalVariable(ret);
                body.LocalVariables.Add(loc);
                body.Instructions.Add(CilOpCodes.Ldloca, loc);
                body.Instructions.Add(CilOpCodes.Initobj, ret.ToTypeDefOrRef());
                body.Instructions.Add(CilOpCodes.Ldloc, loc);
                break;
            default: body.Instructions.Add(CilOpCodes.Ldc_I4_0); break;
        }
        body.Instructions.Add(CilOpCodes.Ret);
    }

    private sealed partial class MethodEmitter
    {
        private readonly AsmJsLifter _owner;
        private readonly NativeSymbolizer _sym;
        private readonly GlobalMetadata _md;
        private readonly Il2CppRegistration _reg;
        private readonly StubAssemblyBuilder _stubs;
        private readonly AsmJsBinaryImage _asmJs;
        private readonly StubModule _stub;
        private readonly ModuleDefinition _module;
        private readonly CorLibTypeFactory _f;
        private readonly MethodDefinition _def;
        private readonly EmitContext _ctx;
        private readonly int _methodIndex;
        private readonly AsmJsFunction _ast;
        private readonly MemoryResolver _mem;
        private readonly MethodShape _shape;

        private readonly Dictionary<string, JsVal> _vars = new(StringComparer.Ordinal);
        private readonly Dictionary<string, CilLocalVariable> _boundLocals = new(StringComparer.Ordinal);
        private readonly Dictionary<int, MetadataUsage> _globalUsages = [];
        private readonly Dictionary<int, FrameSlot> _slots = [];
        private readonly List<BreakTarget> _breakStack = [];
        private readonly Dictionary<string, BreakTarget> _labeledTargets = new(StringComparer.Ordinal);

        private CilLocalVariable? _retBuf;
        private Expr? _retBufExpr;
        private int _frameOffset;
        private bool _reachable = true;

        public int Fallbacks { get; private set; }
        public int UnresolvedCalls { get; private set; }
        public int ElidedChecks { get; private set; }

        private sealed record JsVal(Expr Expr, ValueKind Kind, TypeSignature? Pointee = null, int Disp = 0)
        {
            public JsVal WithDisp(int d) => this with { Disp = Disp + d };
        }

        private sealed class FrameSlot(int offset)
        {
            public int Offset { get; } = offset;
            public int Size { get; set; }
            public TypeSignature? StructType { get; set; }
            public CilLocalVariable? Local { get; set; }
            public bool ScalarUsed { get; set; }
            public int? ConstBits { get; set; }
        }

        private sealed record BreakTarget(CilInstructionLabel BreakLabel, CilInstructionLabel? ContinueLabel, string? Label);

        private sealed class FrameAddrExpr(int offset) : Expr
        {
            public int Offset { get; } = offset;
            public override ValueKind Kind => ValueKind.I4;
            public override void Emit(EmitContext ctx) => ctx.IL.Add(CilOpCodes.Ldc_I4_0);
            public override string Describe() => $"sp+0x{Offset:X}";
        }

        private sealed class FramePairExpr(Expr low, Expr high) : Expr
        {
            public Expr Low { get; } = low;
            public Expr High { get; } = high;
            public override ValueKind Kind => ValueKind.I8;
            public override void Emit(EmitContext ctx)
            {
                Expr.EmitAs(ctx, Low, ctx.Module.CorLibTypeFactory.UInt32);
                ctx.IL.Add(CilOpCodes.Conv_U8);
                Expr.EmitAs(ctx, High, ctx.Module.CorLibTypeFactory.UInt32);
                ctx.IL.Add(CilOpCodes.Conv_U8);
                ctx.IL.Add(CilOpCodes.Ldc_I4, 32);
                ctx.IL.Add(CilOpCodes.Shl);
                ctx.IL.Add(CilOpCodes.Or);
            }
        }

        public MethodEmitter(
            AsmJsLifter owner,
            NativeSymbolizer sym,
            StubAssemblyBuilder stubs,
            AsmJsBinaryImage asmJs,
            StubModule stub,
            ModuleDefinition module,
            MethodDefinition def,
            EmitContext ctx,
            int methodIndex,
            AsmJsFunction ast)
        {
            _owner = owner;
            _sym = sym;
            _md = sym.Metadata;
            _reg = sym.Registration;
            _stubs = stubs;
            _asmJs = asmJs;
            _stub = stub;
            _module = module;
            _f = module.CorLibTypeFactory;
            _def = def;
            _ctx = ctx;
            _methodIndex = methodIndex;
            _ast = ast;
            _mem = new MemoryResolver(_md, _sym.Model, _reg, _sym.Names, _stubs, _module, _owner._typeIndex, pointerSize: 4);
            _shape = MethodShape.Create(_md, _reg, _stubs, _mem, _module, methodIndex, -1);

            BindParameters();
            BindDeclaredLocals();
        }

        private void BindParameters()
        {
            var jsIdx = 0;
            var ilArgIdx = 0;

            if (_shape.HasReturnBuffer)
            {
                _retBuf = NewLocal(_shape.ReturnType);
                _retBufExpr = new LocalExpr(_retBuf);
                if (jsIdx < _ast.Parameters.Count)
                {
                    _vars[_ast.Parameters[jsIdx]] = new JsVal(new AddressExpr(_retBufExpr), ValueKind.I4, _shape.ReturnType);
                    jsIdx++;
                }
            }

            if (!_shape.IsStatic)
            {
                var thisParam = _def.Parameters.ThisParameter;
                if (jsIdx < _ast.Parameters.Count && thisParam is not null)
                {
                    Expr thisExpr = _shape.DeclaringIsValueType
                        ? new ThisStructExpr(_stubs.TypeRefFor(_module, _md.Methods[_methodIndex].DeclaringType)!.ToTypeSignature(true))
                        : new ArgExpr(thisParam, thisParam.ParameterType);
                    _vars[_ast.Parameters[jsIdx]] = new JsVal(thisExpr, thisExpr.Kind);
                    jsIdx++;
                }
            }
            else if (_md.Version.StaticMethodsTakeDummyThis)
            {
                if (jsIdx < _ast.Parameters.Count)
                {
                    _vars[_ast.Parameters[jsIdx]] = new JsVal(new ConstExpr(0, ValueKind.I4), ValueKind.I4);
                    jsIdx++;
                }
            }

            foreach (var paramType in _shape.Parameters)
            {
                if (jsIdx >= _ast.Parameters.Count || ilArgIdx >= _def.Parameters.Count) break;
                var ilParam = _def.Parameters[ilArgIdx++];
                var pName = _ast.Parameters[jsIdx++];

                if (paramType is ByReferenceTypeSignature br)
                {
                    _vars[pName] = new JsVal(new ArgExpr(ilParam, paramType), ValueKind.I4, br.BaseType);
                }
                else if (MethodShape.PassedByPointer(paramType, _mem))
                {
                    _vars[pName] = new JsVal(new IndirectStructExpr(paramType, new ArgExpr(ilParam, paramType)), ValueKind.I4, paramType);
                }
                else if (Expr.KindOf(paramType) == ValueKind.I8 && jsIdx < _ast.Parameters.Count)
                {
                    var argExpr = new ArgExpr(ilParam, paramType);
                    var loName = pName;
                    var hiName = _ast.Parameters[jsIdx++];
                    _vars[loName] = new JsVal(new ConvExpr(argExpr, _f.UInt32), ValueKind.I4);
                    _vars[hiName] = new JsVal(new Lifting.BinaryExpr(CilOpCodes.Shr_Un, argExpr, new ConstExpr(32, ValueKind.I4), ValueKind.I8), ValueKind.I4);
                }
                else
                {
                    var argExpr = new ArgExpr(ilParam, paramType);
                    _vars[pName] = new JsVal(argExpr, argExpr.Kind);
                }
            }

            // Remaining parameter is trailing const MethodInfo* (if present).
            while (jsIdx < _ast.Parameters.Count)
            {
                _vars[_ast.Parameters[jsIdx++]] = new JsVal(new ConstExpr(0, ValueKind.I4), ValueKind.I4);
            }
        }

        private void BindDeclaredLocals()
        {
            foreach (var (name, init) in _ast.Locals)
            {
                if (init is null) continue;
                var val = EvalConstOrZero(init);
                _vars[name] = val;
            }
        }

        private JsVal EvalConstOrZero(AsmJsExpr expr)
        {
            if (expr is VarExpr v && _asmJs.FloatZeroVars.Contains(v.Name))
                return new JsVal(new FloatExpr(0f, single: true), ValueKind.R4);
            if (expr is UnaryExpr { Op: "+", Operand: FloatLitExpr fl })
                return new JsVal(new FloatExpr(fl.Value, single: false), ValueKind.R8);
            if (expr is UnaryExpr { Op: "+", Operand: IntLitExpr il })
                return new JsVal(new FloatExpr(il.Value, single: false), ValueKind.R8);
            if (expr is FloatLitExpr f)
                return new JsVal(new FloatExpr(f.Value, single: false), ValueKind.R8);
            if (expr is IntLitExpr i)
                return new JsVal(new ConstExpr(i.Value, ValueKind.I4), ValueKind.I4);
            return new JsVal(new ConstExpr(0, ValueKind.I4), ValueKind.I4);
        }

        public void Emit()
        {
            EmitStmtList(_ast.Body);
            if (_reachable)
                EmitReturnValue(null);
        }

        // ------------------------------------------------------------------ statements

        private void EmitStmtList(IReadOnlyList<AsmJsStmt> stmts)
        {
            for (var i = 0; i < stmts.Count; i++)
            {
                if (!_reachable) break;
                var remaining = i + 1 < stmts.Count ? stmts.Skip(i + 1) : [];
                EmitStmt(stmts[i], remaining);
            }
        }

    }
}
