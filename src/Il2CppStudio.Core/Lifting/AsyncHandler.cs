using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Iced.Intel;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Disassembly;
using Il2CppStudio.Core.Lifting.Runtime;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Core.Lifting;

// A Windows catch funclet is a separate function. There is no SetException
// in the parent instruction stream to rediscover after CIL emission.
internal sealed partial record AsyncHandler(FieldDefinition State, FieldDefinition Builder, IMethodDefOrRef SetException)
{
    internal IReadOnlyList<Region> Regions { get; init; } = [];
    internal static bool IsCandidate(MethodDefinition method) =>
        method.Name == "MoveNext" && !method.IsStatic && method.Parameters.Count == 0
        && method.Signature?.ReturnType.FullName == "System.Void"
        && method.DeclaringType is { GenericParameters.Count: 0 } owner
        && owner.Fields.Any(f => f.Name?.Value is "<>t__builder" or "__t__builder");

    // All offsets passed here are reported instance offsets, never a
    // synthesized layout. A hidden MethodInfo must resolve at the call VA.
    internal static string? Plan(MethodDefinition method, Func<FieldDefinition, int> offset,
        X64ExceptionInfo eh, string? wrapper, DisassembledFunction parent, DisassembledFunction funclet, ulong imageBase,
        Func<ulong, MetadataUsage?> usage, Func<int, TypeSignature> typeOf,
        Func<ulong, MetadataUsage?, IMethodDefOrRef?> resolve, Func<ulong, bool> assignableFrom,
        Func<ulong, RuntimeHelperKind> helper, out HandlerEmissionPlan? plan,
        Func<uint, DisassembledFunction>? decode = null)
    {
        plan = null;
        if (RequiresTree(eh))
            return PlanTree(method, offset, eh, wrapper, parent, funclet, imageBase, usage, typeOf,
                resolve, assignableFrom, helper, out plan, decode);
        if (eh.TryBlocks.Count > 1)
        {
            // Disjoint siblings may coalesce only after proving identical effects.
            if (eh.TryBlocks.Any(b => b.Catches is not [{ HandlerRva: > 0 }])) return "regions:clauses";
            var first = eh.TryBlocks[0].Catches[0];
            HandlerEmissionPlan? common = null;
            var parts = new List<(uint StartRva, uint EndRva)>();
            foreach (var part in eh.TryBlocks)
            {
                var sibling = part.Catches[0];
                if (sibling.TypeDescriptorRva != first.TypeDescriptorRva) return "regions:descriptor";
                var codeForPart = sibling.HandlerRva == first.HandlerRva ? funclet : decode?.Invoke(sibling.HandlerRva);
                if (codeForPart is null) return "regions:funclet";
                if (Plan(method, offset, eh with { TryBlocks = [part] }, wrapper, parent, codeForPart, imageBase,
                    usage, typeOf, resolve, assignableFrom, helper, out var proof) is { } reason)
                    return "regions:" + reason;
                common ??= proof!;
                if (common.ContinuationRva != proof!.ContinuationRva || common.CatchTypeUsage?.Index != proof.CatchTypeUsage?.Index
                    || !SignatureComparer.Default.Equals(common.Async!.SetException, proof.Async!.SetException))
                    return "regions:handler-mismatch";
                parts.AddRange(proof.ProtectedRanges);
            }
            parts.Sort((a, b) => a.StartRva.CompareTo(b.StartRva));
            if (parts.Zip(parts.Skip(1)).Any(p => p.First.EndRva != p.Second.StartRva)) return "regions:gap";
            plan = common! with { ProtectedRanges = [(parts[0].StartRva, parts[^1].EndRva)] };
            ShapeCounters.Hit("async:eh:variant:adjacent-regions");
            return null;
        }
        return PlanCatch(method, offset, eh, wrapper, parent, funclet, imageBase, usage, typeOf, resolve,
            assignableFrom, helper, out plan);
    }

    private static string? PlanCatch(MethodDefinition method, Func<FieldDefinition, int> offset,
        X64ExceptionInfo eh, string? wrapper, DisassembledFunction parent, DisassembledFunction funclet, ulong imageBase,
        Func<ulong, MetadataUsage?> usage, Func<int, TypeSignature> typeOf,
        Func<ulong, MetadataUsage?, IMethodDefOrRef?> resolve, Func<ulong, bool> assignableFrom,
        Func<ulong, RuntimeHelperKind> helper, out HandlerEmissionPlan? plan, ulong? cleanupLoad = null)
    {
        plan = null;
        if (!IsCandidate(method) || method.DeclaringType is not { IsExplicitLayout: false } owner
            || owner.Fields.Where(f => f.Name?.Value is "<>1__state" or "__1__state").ToArray() is not [var state]
            || owner.Fields.Where(f => f.Name?.Value is "<>t__builder" or "__t__builder").ToArray() is not [var builder]
            || state.IsStatic || builder.IsStatic || state.Signature?.FieldType.FullName != "System.Int32"
            || builder.Signature?.FieldType is not { IsValueType: true } builderType) return "machine-fields";
        var corlib = method.DeclaringModule!.CorLibTypeFactory.CorLibScope;
        var definition = builderType is GenericInstanceTypeSignature generic ? generic.GenericType : builderType.ToTypeDefOrRef();
        var custom = !IsBuilder(builderType);
        // The field signature fixes the closed owner, including its assembly.
        // Never reinterpret a misplaced corlib type as a custom builder.
        if (!custom && (definition is not TypeReference reference || !Equals(reference.Scope, corlib)))
            return "non-bcl-builder";
        if (custom && definition is not (TypeDefinition or TypeReference { Scope: not null }))
            return "custom-builder-type";
        var stateOffset = offset(state);
        var builderOffset = offset(builder);
        if (stateOffset < 0 || builderOffset < 0 || Math.Abs((long)stateOffset - builderOffset) < 4
            || owner.Fields.Any(f => !f.IsStatic && f != state && f != builder
                && (offset(f) < 0 || offset(f) == stateOffset || offset(f) == builderOffset))) return "field-layout";
        if (eh.TryBlocks is not [{ Catches: [var clause] } block]) return "additional-eh";
        if (clause.TypeDescriptorRva == 0 || wrapper is not (".?AUIl2CppExceptionWrapper@@" or ".?AVIl2CppExceptionWrapper@@"))
            return "catch-object";
        const uint isConst = 1, isReference = 8;
        if ((clause.Adjectives & ~(isConst | isReference)) != 0) return "catch-object:flags";
        if (clause.CatchObjectDisplacement <= 0) return "catch-object:slot";
        var byRef = (clause.Adjectives & isReference) != 0;
        if (parent.Truncated || funclet.Truncated || funclet.StartVa != imageBase + clause.HandlerRva
            || !Contiguous(parent) || !Contiguous(funclet))
        {
            ShapeCounters.Hit(parent.Truncated || funclet.Truncated ? "async:eh:decode:truncated"
                : funclet.StartVa != imageBase + clause.HandlerRva ? "async:eh:decode:entry"
                : !Contiguous(parent) ? "async:eh:decode:parent-gap" : "async:eh:decode:funclet-gap");
            return "decode";
        }
        if (clause.ContinuationRvas is not [var continuation]) return "continuation-count";
        var ranges = eh.ProtectedRanges(block);
        if (ranges is not [var range] || range.StartRva >= range.EndRva || range.EndRva > continuation
            || imageBase + range.StartRva < parent.StartVa || imageBase + continuation >= parent.EndVa
            || !parent.Instructions.Any(i => i.IP == imageBase + range.StartRva)
            || !parent.Instructions.Any(i => i.IP == imageBase + range.EndRva)
            || eh.IpStates.Zip(eh.IpStates.Skip(1)).Any(p => p.First.IpRva >= p.Second.IpRva))
            return "protected-range";
        if (!ParentFrame(parent.Instructions, imageBase + range.StartRva, imageBase + continuation,
            clause.CatchObjectDisplacement, out var home, cleanupLoad)) return "parent-frame";

        var code = funclet.Instructions;
        var at = 0;
        Instruction Peek() => at < code.Count ? code[at] : default;
        Instruction Next() => at < code.Count ? code[at++] : default;
        bool Load(Register reg, long disp) => Memory(Next(), reg, Register.RBP, disp);
        bool Global(Register reg, out MetadataUsage? token)
        {
            token = null;
            var ins = Next();
            return ins.Code == Code.Mov_r64_rm64 && ins.Op0Register == reg && ins.MemoryBase == Register.RIP
                && (token = usage(ins.IPRelativeMemoryAddress)) is not null;
        }
        if (code.Any(i => i.SegmentPrefix != Register.None || i.HasLockPrefix)) return "funclet-prefix";
        // Optional home of the establisher argument belongs to the funclet,
        // outside the parent frame. No later operation reads that scratch slot.
        if (Peek() is { Code: Code.Mov_rm64_r64, Op0Kind: OpKind.Memory, Op1Register: Register.RDX } save
            && Address(save, Register.RSP, 16)) at++;
        if (Next() is not { Code: Code.Push_r64, Op0Register: Register.RBP }
            || !Adjust(Next(), Mnemonic.Sub, Register.RSP, out var space) || space < 32 || space % 16 != 0
            || !Copy(Next(), Register.RBP, Register.RDX)) return "funclet-frame";

        // IsInst takes the object, while Class::IsAssignableFrom takes its
        // klass. The latter requires an exported identity, never just an
        // unknown boolean call followed by a test.
        var slot = clause.CatchObjectDisplacement;
        // A reference catch stores a pointer to the wrapper in the slot.
        // Require the extra load of its first word at every object use.
        bool Object(Register reg) => Load(reg, slot) && (!byRef || Memory(Next(), reg, reg, 0));
        var isInst = Peek().Op0Register == Register.RCX;
        if (isInst ? !Object(Register.RCX) : !Object(Register.RAX)
                || !Memory(Next(), Register.RDX, Register.RAX, 0)) return "dispatch-object";
        if (!Global(isInst ? Register.RDX : Register.RCX, out var type)
            || type is not { Kind: MetadataUsageKind.TypeInfo } token
            || typeOf(token.Index) is not { FullName: "System.Exception", IsValueType: false } exception
            || exception.ToTypeDefOrRef() is not TypeReference caughtType || !Equals(caughtType.Scope, corlib))
            return "dispatch-type";
        var test = Next();
        if (test.Code != Code.Call_rel32_64 || (isInst ? helper(test.NearBranchTarget) != RuntimeHelperKind.IsInst
            : !assignableFrom(test.NearBranchTarget))) return "dispatch-identity";
        var check = Next();
        var branch = Next();
        var result = isInst ? Register.RAX : Register.AL;
        if (check.Mnemonic != Mnemonic.Test || check.Op0Register != result || check.Op1Register != result
            || branch.Mnemonic != Mnemonic.Je) return "dispatch-branch";

        // A closed register trace for the match path. Accept either a
        // reload of the original object or IsInst's non-null result.
        var receiver = Register.None;
        var wroteState = false;
        var addressed = false;
        var caught = false;
        var hidden = false;
        MetadataUsage? marker = null;
        while (Peek().Code != Code.Call_rel32_64)
        {
            var ins = Peek();
            if (!hidden && Zero(ins, Register.R8D))
                hidden = true;
            else if (!hidden && ins.Op0Register == Register.R8)
            {
                if (!Global(Register.R8, out marker) || marker?.Kind is not (MetadataUsageKind.MethodDef or MetadataUsageKind.MethodRef))
                    return "method-info";
                hidden = true;
                continue;
            }
            else if (!caught && ins.Op0Register == Register.RDX)
            {
                if (isInst && receiver != Register.RAX && Copy(ins, Register.RDX, Register.RAX)) at++;
                else if (!Object(Register.RDX)) return "exception-argument";
                caught = true;
                continue;
            }
            else if (receiver == Register.None)
            {
                receiver = ins.Op0Register;
                if (receiver is not (Register.RAX or Register.RCX)
                    || !Memory(ins, receiver, Register.RBP, home)) return "receiver";
            }
            else if (!wroteState)
            {
                if (ins.Code != Code.Mov_rm32_imm32 || ins.Op0Kind != OpKind.Memory
                    || !Address(ins, receiver, stateOffset) || ins.Immediate32 != unchecked((uint)-2)) return "state";
                wroteState = true;
            }
            else if (!addressed)
            {
                if (!(ins.Code == Code.Lea_r64_m && ins.Op0Register == Register.RCX && Address(ins, receiver, builderOffset)
                    || receiver == Register.RCX && Adjust(ins, Mnemonic.Add, Register.RCX, out var add) && add == builderOffset))
                    return "builder";
                addressed = true;
            }
            else return "handler-extra";
            at++;
        }
        if (!addressed) return "builder";
        if (!caught) return "exception-argument";
        if (!hidden) return "method-info";
        var call = Next();
        if (call.Code != Code.Call_rel32_64 || resolve(call.NearBranchTarget, marker) is not { } set
            || set.Signature is not { HasThis: true, GenericParameterCount: 0, ParameterTypes: [var argument] } signature
            || !(set.Name == "SetException" && signature.ReturnType.FullName == "System.Void"
                || custom && set.Name == "TrySetException" && signature.ReturnType.FullName == "System.Boolean")
            || !SignatureComparer.Default.Equals(argument, exception)
            || !SignatureComparer.Default.Equals(set.DeclaringType, builderType.ToTypeDefOrRef())) return "method-identity";

        // FH4 returns the sole continuation index (0) or the exact PC.
        var pc = Next();
        if (!Zero(pc, Register.EAX) && !(pc.Code == Code.Lea_r64_m && pc.Op0Register == Register.RAX
            && pc.MemoryBase == Register.RIP && pc.IPRelativeMemoryAddress == imageBase + continuation))
            return "continuation-value";
        var jump = Next();
        if (jump.Mnemonic != Mnemonic.Jmp || jump.Op0Kind != OpKind.NearBranch64
            || branch.NearBranchTarget != Peek().IP || !Object(Register.RCX)) return "miss-object";
        var context = Next();
        if (!Zero(context, Register.EDX) && !(context.Code == Code.Lea_r64_m && context.Op0Register == Register.RDX
            && context.MemoryBase == Register.RIP)) return "raise-context";
        var raise = Next();
        if (raise.Code != Code.Call_rel32_64 || helper(raise.NearBranchTarget) != RuntimeHelperKind.Raise)
            return "miss-raise";
        while (Peek().Mnemonic is Mnemonic.Nop or Mnemonic.Int3) at++;
        if (jump.NearBranchTarget != Peek().IP || !Adjust(Next(), Mnemonic.Add, Register.RSP, out var restored) || restored != space
            || Next() is not { Code: Code.Pop_r64, Op0Register: Register.RBP } || Next().Code != Code.Retnq
            || code.Skip(at).Any(i => i.Mnemonic is not (Mnemonic.Nop or Mnemonic.Int3))) return "epilogue";

        if (parent.ReturnPaddingBytes > 0 || funclet.ReturnPaddingBytes > 0)
            ShapeCounters.Hit("async:eh:variant:return-padding");
        if (byRef) ShapeCounters.Hit("async:eh:variant:reference-catch");
        if ((clause.Adjectives & isConst) != 0) ShapeCounters.Hit("async:eh:variant:const-catch");
        if (custom) ShapeCounters.Hit("async:eh:variant:custom-builder");
        if (set.Name == "TrySetException") ShapeCounters.Hit("async:eh:variant:try-setexception");
        plan = new HandlerEmissionPlan("none", [], ranges, continuation, type, "mov-rdx", 0)
        {
            Async = new AsyncHandler(state, builder, set),
        };
        return null;
    }

    private static bool IsBuilder(TypeSignature type) => type switch
    {
        GenericInstanceTypeSignature { TypeArguments.Count: 1 } g =>
            g.GenericType.FullName == "System.Runtime.CompilerServices.AsyncTaskMethodBuilder`1",
        _ => type.FullName is "System.Runtime.CompilerServices.AsyncVoidMethodBuilder"
            or "System.Runtime.CompilerServices.AsyncTaskMethodBuilder",
    };

    private static bool Contiguous(DisassembledFunction fn) => fn.Instructions.Count > 0
        && fn.Instructions[0].IP == fn.StartVa && fn.Instructions[^1].NextIP <= fn.EndVa
        && fn.EndVa - fn.Instructions[^1].NextIP == (ulong)fn.ReturnPaddingBytes
        && (fn.ReturnPaddingBytes == 0 || fn.Instructions[^1].Code == Code.Retnq)
        && !fn.Instructions.Zip(fn.Instructions.Skip(1)).Any(p => p.First.NextIP != p.Second.IP);

    private static bool Memory(Instruction ins, Register destination, Register source, long displacement) =>
        ins.Code == Code.Mov_r64_rm64 && ins.Op0Register == destination && ins.Op1Kind == OpKind.Memory
        && Address(ins, source, displacement);

    private static bool Address(Instruction ins, Register source, long displacement) =>
        ins.MemoryBase == source && ins.MemoryIndex == Register.None && (long)ins.MemoryDisplacement64 == displacement;

    private static bool Copy(Instruction ins, Register destination, Register source) =>
        ins.Mnemonic == Mnemonic.Mov && ins.Op0Register == destination && ins.Op1Register == source;

    private static bool Zero(Instruction ins, Register destination) =>
        ins.Mnemonic == Mnemonic.Xor && ins.Op0Register == destination && ins.Op1Register == destination;

    private static bool Adjust(Instruction ins, Mnemonic op, Register destination, out int bytes)
    {
        bytes = 0;
        return ins.Mnemonic == op && ins.Op0Register == destination
            && ins.Op1Kind is OpKind.Immediate8to64 or OpKind.Immediate32to64
            && (bytes = (int)ins.GetImmediate(1)) is > 0 and <= 65536;
    }

    // Win64 MoveNext has no explicit parameters or return buffer. Require
    // the entry RCX spill into its caller-provided home, one fixed frame,
    // no overlap or address-taking of the home, and a shared bare exit.
    private static bool ParentFrame(IReadOnlyList<Instruction> code, ulong start, ulong exit, int slot, out int home,
        ulong? cleanupLoad = null)
    {
        home = 0;
        var at = 0;
        Instruction Peek() => at < code.Count ? code[at] : default;
        bool Spill(int disp) => Peek() is { Code: Code.Mov_rm64_r64, Op0Kind: OpKind.Memory, Op1Register: Register.RCX,
            SegmentPrefix: Register.None } store && Address(store, Register.RSP, disp);
        var saved = Spill(8);
        if (saved) at++;
        var pushes = new Stack<Register>();
        while (Peek() is { Code: Code.Push_r64, Op0Register: Register.RBP or Register.RBX or Register.RSI or Register.RDI
            or Register.R12 or Register.R13 or Register.R14 or Register.R15 } push)
        {
            pushes.Push(push.Op0Register);
            at++;
        }
        if (!Adjust(Peek(), Mnemonic.Sub, Register.RSP, out var frame) || slot < 32 || slot + 8L > frame) return false;
        at++;
        home = frame + 8 * (pushes.Count + 1);
        if (home % 16 != 0) return false;
        if (!saved)
        {
            if (!Spill(home)) return false;
            at++;
        }
        var first = Peek().IP;
        if (first > start) return false;
        var boundaries = code.Select(i => i.IP).ToHashSet();
        var info = new InstructionInfoFactory();
        for (; at < code.Count && code[at].IP < exit; at++)
        {
            var ins = code[at];
            if (ins.IP == cleanupLoad)
            {
                if (!Memory(ins, Register.RAX, Register.RSP, home)) return false;
                continue;
            }
            if (ins.FlowControl is FlowControl.ConditionalBranch or FlowControl.UnconditionalBranch)
            {
                if (ins.Op0Kind != OpKind.NearBranch64 || ins.NearBranchTarget < first || ins.NearBranchTarget > exit
                    || !boundaries.Contains(ins.NearBranchTarget))
                    return false;
            }
            else if (ins.FlowControl == FlowControl.Call && (ins.NearBranchTarget < code[0].IP
                || ins.NearBranchTarget >= code[^1].NextIP)) continue;
            else if (ins.FlowControl != FlowControl.Next) return false;
            // A derived stack address could bypass all direct slot checks.
            // Decline escapes and implicit stack changes, including partial
            // register aliases. Only bounded, non-indexed accesses remain.
            if (info.GetInfo(ins).GetUsedRegisters().Any(r => r.Register.GetFullRegister() == Register.RSP
                    && (r.Access != OpAccess.Read || ins.MemoryBase != Register.RSP))
                || ins.Op1Register.GetFullRegister() == Register.RSP
                || ins.MemoryBase == Register.RSP && (ins.MemoryIndex != Register.None || ins.Mnemonic == Mnemonic.Lea
                    || ins.MemorySize.GetSize() == 0 || ins.MemoryDisplacement64 > (ulong)frame
                    || (long)ins.MemoryDisplacement64 + ins.MemorySize.GetSize() > frame)) return false;
        }
        if (Peek().IP != exit || !Adjust(Peek(), Mnemonic.Add, Register.RSP, out var restored) || restored != frame) return false;
        at++;
        while (pushes.TryPop(out var reg))
        {
            if (Peek().Code != Code.Pop_r64 || Peek().Op0Register != reg) return false;
            at++;
        }
        return Peek().Code == Code.Retnq && code.Skip(at + 1).All(i => i.Mnemonic is Mnemonic.Nop or Mnemonic.Int3);
    }
}
