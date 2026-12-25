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

public sealed partial class AsmJsLifter
{
    private sealed partial class MethodEmitter
    {
        private void EmitStmt(AsmJsStmt stmt, IEnumerable<AsmJsStmt> afterStmts)
        {
            if (!_reachable) return;
            switch (stmt)
            {
                case EmptyStmt:
                    return;

                case BlockStmt b:
                    EmitStmtList(b.Statements);
                    return;

                case ExprStmt e:
                    EmitExpr(e.Expr, discard: true);
                    return;

                case ReturnStmt r:
                    EmitReturnValue(r.Value);
                    _reachable = false;
                    return;

                case BreakStmt br:
                    if (FindBreakTarget(br.Label) is { } bt)
                    {
                        _ctx.IL.Add(CilOpCodes.Br, bt.BreakLabel);
                        _reachable = false;
                    }
                    return;

                case ContinueStmt cont:
                    if (FindContinueTarget(cont.Label) is { ContinueLabel: { } ct })
                    {
                        _ctx.IL.Add(CilOpCodes.Br, ct);
                        _reachable = false;
                    }
                    return;

                case LabeledStmt ls:
                    EmitLabeledStmt(ls, afterStmts);
                    return;

                case IfStmt ifs:
                    EmitIfStmt(ifs, afterStmts);
                    return;

                case WhileStmt ws:
                    EmitWhileStmt(ws, label: null);
                    return;

                case DoWhileStmt dws:
                    EmitDoWhileStmt(dws, label: null);
                    return;

                case ForStmt fs:
                    EmitForStmt(fs, label: null);
                    return;

                case SwitchStmt sw:
                    EmitSwitchStmt(sw);
                    return;
            }
        }

        private void EmitLabeledStmt(LabeledStmt ls, IEnumerable<AsmJsStmt> afterStmts)
        {
            switch (ls.Statement)
            {
                case WhileStmt ws:
                    EmitWhileStmt(ws, ls.Label);
                    return;
                case DoWhileStmt dws:
                    EmitDoWhileStmt(dws, ls.Label);
                    return;
                case ForStmt fs:
                    EmitForStmt(fs, ls.Label);
                    return;
                default:
                {
                    var endLabel = new CilInstructionLabel();
                    var target = new BreakTarget(endLabel, null, ls.Label);
                    _breakStack.Add(target);
                    _labeledTargets[ls.Label] = target;
                    try
                    {
                        EmitStmt(ls.Statement, afterStmts);
                    }
                    finally
                    {
                        _labeledTargets.Remove(ls.Label);
                        _breakStack.RemoveAt(_breakStack.Count - 1);
                    }
                    endLabel.Instruction = _ctx.IL.Add(CilOpCodes.Nop);
                    _reachable = true;
                    return;
                }
            }
        }

        private void EmitIfStmt(IfStmt ifs, IEnumerable<AsmJsStmt> afterStmts)
        {
            if (TryHandleInitBlock(ifs))
            {
                ElidedChecks++;
                if (ifs.Else is not null)
                    EmitStmt(ifs.Else, afterStmts);
                return;
            }

            if (IsCctorGuard(ifs))
            {
                ElidedChecks++;
                return;
            }

            if (TryEvalConstInt(ifs.Condition, out var constCond))
            {
                if (constCond != 0) EmitStmt(ifs.Then, afterStmts);
                else if (ifs.Else is not null) EmitStmt(ifs.Else, afterStmts);
                return;
            }

            var readsAfter = CollectVarReads(afterStmts);
            var mutatedInBranch = new HashSet<string>(StringComparer.Ordinal);
            CollectVarWrites(ifs.Then, mutatedInBranch);
            if (ifs.Else is not null) CollectVarWrites(ifs.Else, mutatedInBranch);
            mutatedInBranch.IntersectWith(readsAfter);
            if (_asmJs.StackTopVar is { } stv) mutatedInBranch.Remove(stv);

            // Snapshot variable map before branching
            var entryVars = new Dictionary<string, JsVal>(_vars, StringComparer.Ordinal);
            var entryFrame = _frameOffset;

            var elseLabel = new CilInstructionLabel();
            var endLabel = new CilInstructionLabel();

            EmitBranchIfFalse(ifs.Condition, elseLabel);

            // Then branch
            EmitStmt(ifs.Then, afterStmts);
            var thenReachable = _reachable;
            var thenVars = new Dictionary<string, JsVal>(_vars, StringComparer.Ordinal);
            var thenFrame = _frameOffset;

            // If no Else, check if mutated variables need merge locals before jumping/falling through
            Dictionary<string, CilLocalVariable>? mergeLocals = null;
            if (ifs.Else is null)
            {
                if (thenReachable)
                {
                    foreach (var v in mutatedInBranch)
                    {
                        if (thenVars.TryGetValue(v, out var tv) && (!entryVars.TryGetValue(v, out var ev) || !SameJsVal(tv, ev))
                            && CanMaterialize(tv))
                        {
                            mergeLocals ??= new(StringComparer.Ordinal);
                            var loc = GetOrCreateMergeLocal(v, tv, entryVars.GetValueOrDefault(v));
                            mergeLocals[v] = loc;
                            Expr.EmitAs(_ctx, tv.Expr, loc.VariableType);
                            _ctx.IL.Add(CilOpCodes.Stloc, loc);
                        }
                    }
                    var afterThen = _ctx.IL.Add(CilOpCodes.Br, endLabel);
                    _ = afterThen;
                }
                elseLabel.Instruction = _ctx.IL.Add(CilOpCodes.Nop);

                if (mergeLocals is not null)
                {
                    foreach (var (v, loc) in mergeLocals)
                    {
                        if (entryVars.TryGetValue(v, out var ev) && CanMaterialize(ev))
                        {
                            Expr.EmitAs(_ctx, ev.Expr, loc.VariableType);
                            _ctx.IL.Add(CilOpCodes.Stloc, loc);
                        }
                    }
                }

                endLabel.Instruction = _ctx.IL.Add(CilOpCodes.Nop);
                RestoreAndMergeVars(entryVars, thenVars, entryVars, thenReachable, elseReachable: true, mergeLocals);
                _frameOffset = entryFrame;
                _reachable = true;
                return;
            }

            // Has Else branch: materialize mutated variables on the Then side (deferred insertion? No—emit Then merge right before Br endLabel if Then could mutate them, using entryVars hint!)
            if (thenReachable && mutatedInBranch.Count > 0)
            {
                foreach (var v in mutatedInBranch)
                {
                    if (thenVars.TryGetValue(v, out var tv) && (!entryVars.TryGetValue(v, out var ev) || !SameJsVal(tv, ev))
                        && CanMaterialize(tv))
                    {
                        mergeLocals ??= new(StringComparer.Ordinal);
                        var loc = GetOrCreateMergeLocal(v, tv, entryVars.GetValueOrDefault(v));
                        mergeLocals[v] = loc;
                        Expr.EmitAs(_ctx, tv.Expr, loc.VariableType);
                        _ctx.IL.Add(CilOpCodes.Stloc, loc);
                    }
                }
            }
            if (thenReachable)
                _ctx.IL.Add(CilOpCodes.Br, endLabel);

            elseLabel.Instruction = _ctx.IL.Add(CilOpCodes.Nop);
            ReplaceVars(_vars, entryVars);
            _frameOffset = entryFrame;
            _reachable = true;

            EmitStmt(ifs.Else, afterStmts);
            var elseReachable = _reachable;
            var elseVars = new Dictionary<string, JsVal>(_vars, StringComparer.Ordinal);
            var elseFrame = _frameOffset;

            if (elseReachable && mutatedInBranch.Count > 0)
            {
                foreach (var v in mutatedInBranch)
                {
                    if (!elseVars.TryGetValue(v, out var elv) || !CanMaterialize(elv)) continue;
                    CilLocalVariable? loc = null;
                    if (mergeLocals is not null && mergeLocals.TryGetValue(v, out var existing))
                    {
                        loc = existing;
                    }
                    else if (thenReachable && (!thenVars.TryGetValue(v, out var tv) || !SameJsVal(tv, elv)))
                    {
                        // Only mutated in Else (Then kept entry): we still need merge local only if Then reads aren't broken;
                        // since Then wasn't emitted to store it, store in Else only if Then also wrote entry—otherwise allocate before If wasn't done.
                        // However if Then didn't mutate v, entryVars[v] may be a constant; materializing into fresh local only works if Then stored it too.
                        // Keep symbolic if only Else reachable; if both reachable, materialize only when mergeLocals already created OR fall back to Else local only if Then never assigned.
                        if (!thenVars.ContainsKey(v))
                        {
                            mergeLocals ??= new(StringComparer.Ordinal);
                            loc = GetOrCreateMergeLocal(v, elv, null);
                            mergeLocals[v] = loc;
                        }
                    }
                    if (loc is not null)
                    {
                        Expr.EmitAs(_ctx, elv.Expr, loc.VariableType);
                        _ctx.IL.Add(CilOpCodes.Stloc, loc);
                    }
                }
            }

            endLabel.Instruction = _ctx.IL.Add(CilOpCodes.Nop);
            RestoreAndMergeVars(entryVars, thenVars, elseVars, thenReachable, elseReachable, mergeLocals);
            _frameOffset = thenReachable ? thenFrame : elseFrame;
            _reachable = thenReachable || elseReachable;
        }

        private void RestoreAndMergeVars(
            Dictionary<string, JsVal> entryVars,
            Dictionary<string, JsVal> thenVars,
            Dictionary<string, JsVal> elseVars,
            bool thenReachable,
            bool elseReachable,
            Dictionary<string, CilLocalVariable>? mergeLocals)
        {
            if (thenReachable && !elseReachable)
            {
                ReplaceVars(_vars, thenVars);
                return;
            }
            if (!thenReachable && elseReachable)
            {
                ReplaceVars(_vars, elseVars);
                return;
            }
            _vars.Clear();
            foreach (var (k, tv) in thenVars)
            {
                if (mergeLocals is not null && mergeLocals.TryGetValue(k, out var ml))
                {
                    _vars[k] = new JsVal(new LocalExpr(ml), Expr.KindOf(ml.VariableType), tv.Pointee, tv.Disp);
                    continue;
                }
                if (elseVars.TryGetValue(k, out var ev) && SameJsVal(tv, ev))
                    _vars[k] = tv;
                else if (entryVars.TryGetValue(k, out var ov))
                    _vars[k] = ov;
            }
            if (mergeLocals is not null)
            {
                foreach (var (k, ml) in mergeLocals)
                {
                    if (!_vars.ContainsKey(k))
                        _vars[k] = new JsVal(new LocalExpr(ml), Expr.KindOf(ml.VariableType));
                }
            }
        }

        private CilLocalVariable GetOrCreateMergeLocal(string name, JsVal primary, JsVal? fallback)
        {
            var type = PickStorageType(primary, fallback);
            if (_boundLocals.TryGetValue(name, out var existing) && SignatureComparer.Default.Equals(existing.VariableType, type))
                return existing;
            var loc = NewLocal(type);
            _boundLocals[name] = loc;
            return loc;
        }

        private void EmitWhileStmt(WhileStmt ws, string? label)
        {
            var mutated = new HashSet<string>(StringComparer.Ordinal);
            CollectVarWrites(ws.Body, mutated);
            if (_asmJs.StackTopVar is { } stv) mutated.Remove(stv);
            PreMaterializeLoopVars(mutated);

            var condLabel = new CilInstructionLabel();
            var breakLabel = new CilInstructionLabel();
            var target = new BreakTarget(breakLabel, condLabel, label);
            _breakStack.Add(target);
            if (label is not null) _labeledTargets[label] = target;

            try
            {
                condLabel.Instruction = _ctx.IL.Add(CilOpCodes.Nop);
                EmitBranchIfFalse(ws.Condition, breakLabel);
                EmitStmt(ws.Body, []);
                if (_reachable)
                    _ctx.IL.Add(CilOpCodes.Br, condLabel);
            }
            finally
            {
                if (label is not null) _labeledTargets.Remove(label);
                _breakStack.RemoveAt(_breakStack.Count - 1);
            }
            breakLabel.Instruction = _ctx.IL.Add(CilOpCodes.Nop);
            _reachable = true;
        }

        private void EmitDoWhileStmt(DoWhileStmt dws, string? label)
        {
            // Emscripten `do { ... } while (0);` is a breakable single-pass block, not a loop.
            if (TryEvalConstInt(dws.Condition, out var c) && c == 0)
            {
                var breakLbl = new CilInstructionLabel();
                var target = new BreakTarget(breakLbl, breakLbl, label);
                _breakStack.Add(target);
                if (label is not null) _labeledTargets[label] = target;
                try
                {
                    EmitStmt(dws.Body, []);
                }
                finally
                {
                    if (label is not null) _labeledTargets.Remove(label);
                    _breakStack.RemoveAt(_breakStack.Count - 1);
                }
                breakLbl.Instruction = _ctx.IL.Add(CilOpCodes.Nop);
                _reachable = true;
                return;
            }

            var mutated = new HashSet<string>(StringComparer.Ordinal);
            CollectVarWrites(dws.Body, mutated);
            if (_asmJs.StackTopVar is { } stv) mutated.Remove(stv);
            PreMaterializeLoopVars(mutated);

            var topLabel = new CilInstructionLabel();
            var condLabel = new CilInstructionLabel();
            var breakLabel = new CilInstructionLabel();
            var loopTarget = new BreakTarget(breakLabel, condLabel, label);
            _breakStack.Add(loopTarget);
            if (label is not null) _labeledTargets[label] = loopTarget;

            try
            {
                topLabel.Instruction = _ctx.IL.Add(CilOpCodes.Nop);
                EmitStmt(dws.Body, []);
                condLabel.Instruction = _ctx.IL.Add(CilOpCodes.Nop);
                if (_reachable)
                {
                    EmitBranchIfTrue(dws.Condition, topLabel);
                }
            }
            finally
            {
                if (label is not null) _labeledTargets.Remove(label);
                _breakStack.RemoveAt(_breakStack.Count - 1);
            }
            breakLabel.Instruction = _ctx.IL.Add(CilOpCodes.Nop);
            _reachable = true;
        }

        private void EmitForStmt(ForStmt fs, string? label)
        {
            if (fs.Init is not null)
                EmitExpr(fs.Init, discard: true);

            var mutated = new HashSet<string>(StringComparer.Ordinal);
            CollectVarWrites(fs.Body, mutated);
            if (fs.Step is not null) CollectExprVarWrites(fs.Step, mutated);
            if (_asmJs.StackTopVar is { } stv) mutated.Remove(stv);
            PreMaterializeLoopVars(mutated);

            var condLabel = new CilInstructionLabel();
            var stepLabel = new CilInstructionLabel();
            var breakLabel = new CilInstructionLabel();
            var target = new BreakTarget(breakLabel, fs.Step is not null ? stepLabel : condLabel, label);
            _breakStack.Add(target);
            if (label is not null) _labeledTargets[label] = target;

            try
            {
                condLabel.Instruction = _ctx.IL.Add(CilOpCodes.Nop);
                if (fs.Condition is not null)
                    EmitBranchIfFalse(fs.Condition, breakLabel);
                EmitStmt(fs.Body, []);
                stepLabel.Instruction = _ctx.IL.Add(CilOpCodes.Nop);
                if (fs.Step is not null && _reachable)
                    EmitExpr(fs.Step, discard: true);
                if (_reachable)
                    _ctx.IL.Add(CilOpCodes.Br, condLabel);
            }
            finally
            {
                if (label is not null) _labeledTargets.Remove(label);
                _breakStack.RemoveAt(_breakStack.Count - 1);
            }
            breakLabel.Instruction = _ctx.IL.Add(CilOpCodes.Nop);
            _reachable = true;
        }

        private void EmitSwitchStmt(SwitchStmt sw)
        {
            var disc = EmitExpr(sw.Discriminant, discard: false)?.Expr ?? new ConstExpr(0, ValueKind.I4);
            var discLocal = NewLocal(_f.Int32);
            Expr.EmitAs(_ctx, disc, _f.Int32);
            _ctx.IL.Add(CilOpCodes.Stloc, discLocal);

            var breakLabel = new CilInstructionLabel();
            var target = new BreakTarget(breakLabel, null, null);
            _breakStack.Add(target);

            var caseLabels = new CilInstructionLabel[sw.Cases.Count];
            CilInstructionLabel? defaultLabel = null;
            for (var i = 0; i < sw.Cases.Count; i++)
            {
                caseLabels[i] = new CilInstructionLabel();
                if (sw.Cases[i].Value is null) defaultLabel = caseLabels[i];
            }

            try
            {
                for (var i = 0; i < sw.Cases.Count; i++)
                {
                    if (sw.Cases[i].Value is not { } cv) continue;
                    _ctx.IL.Add(CilOpCodes.Ldloc, discLocal);
                    _ctx.IL.Add(CilOpCodes.Ldc_I4, unchecked((int)cv));
                    _ctx.IL.Add(CilOpCodes.Beq, caseLabels[i]);
                }
                _ctx.IL.Add(CilOpCodes.Br, defaultLabel ?? breakLabel);

                for (var i = 0; i < sw.Cases.Count; i++)
                {
                    caseLabels[i].Instruction = _ctx.IL.Add(CilOpCodes.Nop);
                    _reachable = true;
                    EmitStmtList(sw.Cases[i].Body);
                }
            }
            finally
            {
                _breakStack.RemoveAt(_breakStack.Count - 1);
            }
            breakLabel.Instruction = _ctx.IL.Add(CilOpCodes.Nop);
            _reachable = true;
        }

        private void PreMaterializeLoopVars(HashSet<string> vars)
        {
            foreach (var v in vars)
            {
                if (!_vars.TryGetValue(v, out var cur) || !CanMaterialize(cur)) continue;
                if (cur.Expr is LocalExpr) continue;
                var type = PickStorageType(cur, null);
                var loc = _boundLocals.TryGetValue(v, out var ex) && SignatureComparer.Default.Equals(ex.VariableType, type)
                    ? ex : NewLocal(type);
                _boundLocals[v] = loc;
                Expr.EmitAs(_ctx, cur.Expr, loc.VariableType);
                _ctx.IL.Add(CilOpCodes.Stloc, loc);
                _vars[v] = new JsVal(new LocalExpr(loc), Expr.KindOf(loc.VariableType), cur.Pointee, cur.Disp);
            }
        }

        private bool CanMaterialize(JsVal v) =>
            v.Expr is not FrameAddrExpr && v.Expr is not AddressExpr && !v.Expr.IsMarker && v.Expr is not IndirectStructExpr;

        private TypeSignature PickStorageType(JsVal primary, JsVal? fallback)
        {
            var e = primary.Expr;
            if (e is CompareExpr || e.Type?.ElementType == E.Boolean) return _f.Boolean;
            if (e.Type is { } t && Expr.KindOf(t) is ValueKind.Ref or ValueKind.Struct or ValueKind.R4 or ValueKind.R8 or ValueKind.I8)
                return t;
            return primary.Kind switch
            {
                ValueKind.R4 => _f.Single,
                ValueKind.R8 => _f.Double,
                ValueKind.I8 => _f.Int64,
                ValueKind.Ref => fallback?.Expr.Type ?? _f.Object,
                _ => _f.Int32,
            };
        }

        // ------------------------------------------------------------------ metadata v16 init block & cctor guard elimination

        private bool TryHandleInitBlock(IfStmt ifs)
        {
            var thenStmts = ifs.Then is BlockStmt b ? b.Statements : (IReadOnlyList<AsmJsStmt>)[ifs.Then];
            if (thenStmts.Count == 0) return false;

            var pendingWrites = new List<(int ByteAddr, MetadataUsage Usage)>();
            var pendingVars = new Dictionary<string, MetadataUsage>(StringComparer.Ordinal);

            foreach (var s in thenStmts)
            {
                if (s is EmptyStmt) continue;
                if (s is not ExprStmt es) return false;
                if (!MatchInitStmtExpr(es.Expr, pendingVars, pendingWrites)) return false;
            }

            if (pendingWrites.Count == 0) return false;
            foreach (var (addr, usage) in pendingWrites)
                _globalUsages[addr] = usage;

            // If there is no Else block, apply any local variable init values directly if needed later.
            if (ifs.Else is null)
            {
                foreach (var (vName, u) in pendingVars)
                    _vars[vName] = new JsVal(ExprForUsage(u), ValueKind.I4);
            }
            return true;
        }

        private bool MatchInitStmtExpr(
            AsmJsExpr expr,
            Dictionary<string, MetadataUsage> pendingVars,
            List<(int ByteAddr, MetadataUsage Usage)> pendingWrites)
        {
            if (expr is CallExpr call && IsHelper(call, out var kind) && kind is AsmJsHelperKind.ClassInit or AsmJsHelperKind.NullCheck)
                return true;

            if (expr is not AssignExpr assign) return false;

            if (assign.Target is VarExpr v)
            {
                if (TryResolveInitValue(assign.Value, pendingVars, out var usage))
                {
                    pendingVars[v.Name] = usage;
                    return true;
                }
                return false;
            }

            if (assign.Target is IndexExpr { Target: VarExpr arr } idx
                && _asmJs.HeapViews.TryGetValue(arr.Name, out var view)
                && TryEvalConstInt(idx.Index, out var elemIdx))
            {
                var byteAddr = unchecked((int)((uint)elemIdx << ViewShift(view)));
                if (TryResolveInitValue(assign.Value, pendingVars, out var usage))
                {
                    pendingWrites.Add((byteAddr, usage));
                    return true;
                }
                // Flag store: a[1067344] = 1
                if (TryEvalConstInt(assign.Value, out _))
                    return true;
            }
            return false;
        }

        private bool TryResolveInitValue(AsmJsExpr expr, Dictionary<string, MetadataUsage> pendingVars, out MetadataUsage usage)
        {
            expr = StripIntCoercion(expr);
            if (expr is CallExpr call && IsHelper(call, out var kind) && call.Args.Count >= 1 && TryEvalConstInt(call.Args[0], out var argIdx))
            {
                if (TryUsageFromHelper(kind, unchecked((int)argIdx), out usage))
                    return true;
            }
            if (expr is VarExpr v && pendingVars.TryGetValue(v.Name, out usage))
                return true;
            usage = default;
            return false;
        }

        private bool IsCctorGuard(IfStmt ifs)
        {
            if (ifs.Else is not null) return false;
            var thenStmts = ifs.Then is BlockStmt b ? b.Statements : (IReadOnlyList<AsmJsStmt>)[ifs.Then];
            var sawHelper = false;
            var isCctorCond = IsCctorCondition(ifs.Condition);
            foreach (var s in thenStmts)
            {
                if (s is EmptyStmt) continue;
                if (s is ExprStmt { Expr: CallExpr call })
                {
                    if (IsHelper(call, out var kind) && kind is AsmJsHelperKind.ClassInit or AsmJsHelperKind.NullCheck)
                    {
                        sawHelper = true;
                        continue;
                    }
                    if (isCctorCond && call.Args.Count == 1 && call.Callee is VarExpr)
                    {
                        sawHelper = true;
                        continue;
                    }
                }
                return false;
            }
            return sawHelper;
        }

        private static bool IsCctorCondition(AsmJsExpr cond) => cond switch
        {
            CondExpr c => IsCctorCondition(c.Condition) || IsCctorCondition(c.Then),
            BinaryExpr { Op: "&", Right: IntLitExpr { Value: 256 } } => true,
            BinaryExpr { Op: "==" or "===" or "!=" or "!==" } b => IsCctorCondition(b.Left) || IsCctorCondition(b.Right),
            _ => false,
        };

        private bool IsHelper(CallExpr call, out AsmJsHelperKind kind)
        {
            if (call.Callee is VarExpr v)
            {
                kind = _asmJs.ClassifyHelper(v.Name);
                return kind != AsmJsHelperKind.None;
            }
            kind = AsmJsHelperKind.None;
            return false;
        }

        private bool TryUsageFromHelper(AsmJsHelperKind kind, int rawIndex, out MetadataUsage usage)
        {
            switch (kind)
            {
                case AsmJsHelperKind.V16MethodInfo when _reg.TryResolveV16EncodedMethodIndex(unchecked((uint)rawIndex), out var mk, out var mt):
                    usage = new MetadataUsage(0, mk, mt);
                    return true;
                case AsmJsHelperKind.V16TypeInfo:
                    usage = new MetadataUsage(0, MetadataUsageKind.TypeInfo, rawIndex);
                    return true;
                case AsmJsHelperKind.V16StringLiteral:
                    usage = new MetadataUsage(0, MetadataUsageKind.StringLiteral, rawIndex);
                    return true;
                default:
                    usage = default;
                    return false;
            }
        }

        private Expr ExprForUsage(MetadataUsage u) => u.Kind switch
        {
            MetadataUsageKind.StringLiteral => new StringExpr(_md.GetStringLiteral(u.Index), _f.String),
            MetadataUsageKind.TypeInfo => new MarkerExpr(MarkerKind.TypeInfo, u.Index, _sym.DescribeUsage(u), usage: u),
            MetadataUsageKind.Il2CppType => new MarkerExpr(MarkerKind.Il2CppType, u.Index, _sym.DescribeUsage(u), usage: u),
            MetadataUsageKind.MethodDef or MetadataUsageKind.MethodRef => new MarkerExpr(MarkerKind.MethodInfo, u.Index, _sym.DescribeUsage(u), usage: u),
            MetadataUsageKind.FieldInfo or MetadataUsageKind.FieldRva => new MarkerExpr(MarkerKind.FieldInfo, u.Index, _sym.DescribeUsage(u), usage: u),
            _ => new MarkerExpr(MarkerKind.TypeInfo, u.Index, _sym.DescribeUsage(u), usage: u),
        };

    }
}
