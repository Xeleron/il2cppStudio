namespace Il2CppStudio.Core.Lifting.Runtime;

/// <summary>IL2CPP runtime/codegen helpers that generated code calls and that have a CIL meaning.</summary>
public enum RuntimeHelperKind
{
    Unknown,
    /// <summary>Il2CppCodeGenWriteBarrier(void** fieldAddress, void* value) — GC bookkeeping after a reference store; no CIL.</summary>
    WriteBarrier,
    /// <summary>il2cpp_codegen_object_new(Il2CppClass*) → <c>newobj</c> (fused with the following .ctor call).</summary>
    ObjectNew,
    /// <summary>SZArrayNew(Il2CppClass* arrayClass, length) → <c>newarr</c>.</summary>
    ArrayNew,
    /// <summary>Box(Il2CppClass*, void* value) → <c>box</c>.</summary>
    Box,
    /// <summary>Castclass/IsInst family (object, Il2CppClass*) → <c>castclass</c> / <c>isinst</c>.</summary>
    Cast,
    /// <summary>
    /// Type test that <b>returns the object itself or null</b> (<c>obj is T ? obj : null</c>, including the
    /// <c>System.Object</c> shortcut) → <c>isinst</c>, never <c>castclass</c>: failing must yield null, not throw.
    /// </summary>
    IsInst,
    /// <summary>il2cpp_codegen_raise_exception(Exception*, MethodInfo*) → <c>throw</c>.</summary>
    Raise,
    /// <summary>Creates a runtime exception (InvalidCast, IndexOutOfRange, …) that is raised immediately — implicit in CIL.</summary>
    ExceptionFactory,
    /// <summary>Argument-less no-return helper (ThrowNullReference / ThrowIndexOutOfRange) — implicit in CIL.</summary>
    ThrowHelper,
    /// <summary>il2cpp_codegen_initialize_runtime_metadata(uintptr_t*) — runtime plumbing.</summary>
    MetadataInit,
    /// <summary>il2cpp_runtime_class_init(Il2CppClass*) — static constructor trigger; implicit in CIL.</summary>
    ClassInit,
    /// <summary><c>mov rax,[rcx+static_fields]</c> getter: returns the TypeInfo's static-fields block for the
    /// klass passed in rcx (proven body: one load + ret). Distinct from MetadataInit — the RCX is a klass
    /// pointer, not a metadata-usage pointer, and RAX must become the static_fields marker so downstream
    /// field loads resolve to static fields instead of degrading through <c>->klass</c>/vtable markers.</summary>
    StaticFieldsLoad,
    /// <summary>Checked inline-add thunk <c>lea eax,[rcx+rdx]; ret</c> — 32-bit add of the first two args.</summary>
    CheckedAdd,
    /// <summary>il2cpp_object_unbox(Il2CppObject*) — returns pointer to boxed value data at obj+0x10.</summary>
    Unbox,
    /// <summary>GetInterfaceInvokeDataFromVTableSlowPath(obj, iface, slot) — resolves VirtualInvokeData* for interface dispatch.</summary>
    InterfaceLookup,
    /// <summary>Compiler/runtime scope guard cleanup helper (e.g. finally-block IDisposable guard) — implicit in foreach.</summary>
    ScopeCleanup,
    /// <summary>Bounds-checked array element address helper (arr, index) → <c>ref arr[index]</c>.</summary>
    ArrayElementAddress,
    /// <summary>Bounds-checked struct array element copy helper (arr, dst, index) → <c>dst = arr[index]</c>, returns <c>dst</c>.</summary>
    ArrayElementCopy,
    /// <summary><c>memset(dst, 0, size)</c> zeroing a stack struct before passing by <c>out</c> or field writes.</summary>
    MemZero,
    /// <summary>Bounds-checked __thiscall reference array store helper <c>arr[index] = value</c> (<c>ret 8</c>).</summary>
    ArrayElementStore,
    /// <summary>Out-of-line Win32 <c>VirtFuncInvoker/VirtActionInvoker(slot, obj, …)</c> virtual dispatch thunk.</summary>
    VirtSlotCall,
    /// <summary>Win64 virtual-slot tail thunk: receiver in rdx→rcx, slot either passed in rcx
    /// (<c>movzx edx,cx; add rdx,rdx; mov rax,[r9]; mov r8,[rax+rdx*8+vtable]; jmp r8</c>) or baked in as a
    /// fixed displacement (<c>mov rcx,rdx; mov rdx,[rdx]; mov rax,[rdx+disp]; jmp rax</c>). The register
    /// layout at the call site is (slot, receiver) or (receiver) respectively, and the tail jump passes
    /// the remaining caller registers (MethodInfo in rdx after the shuffle) through unchanged.</summary>
    VirtSlotTailCall,
    /// <summary>Out-of-line Win32 <c>InterfaceFuncInvoker/InterfaceActionInvoker(slot, iface, obj, …)</c> interface dispatch thunk.</summary>
    IfaceSlotCall,
    /// <summary>
    /// Interface invoker that <b>is</b> the dispatch: <c>(slot, iface, obj)</c>, scans the interface table and tail-jumps to
    /// the implementation, so the call site never sees its own return. Args match an invoker; only 0-parameter members
    /// can be re-emitted, because the tail jump passes the caller's registers through unchanged.
    /// </summary>
    IfaceSlotTailCall,
    /// <summary>
    /// Array-store covariance check <c>if (value != null &amp;&amp; !IsInst(value, arr-&gt;klass-&gt;element_class)) throw ArrayTypeMismatch</c>.
    /// Only validates and may throw; the CIL <c>stelem.ref</c> performs the same check, so it carries no CIL of its own.
    /// </summary>
    ArrayStoreCheck,
    /// <summary>Atomic reference compare-and-exchange followed by the IL2CPP GC write barrier.</summary>
    ReferenceCompareExchange,
    /// <summary>Interface slot lookup returning the slot's MethodInfo*, as used to construct closed delegates.</summary>
    InterfaceMethodInfo,
    /// <summary>A Win64 stack probe that takes its size in RAX, preserves registers and returns with the original RSP.</summary>
    Win64StackProbe,
    /// <summary>Looks up a native internal call by its managed method name and returns the function pointer.</summary>
    ResolveInternalCall,
    /// <summary>A two-argument wrapper around <c>memset(dst, 0, byteCount)</c>.</summary>
    MemZeroThunk,
    /// <summary>
    /// Null-check gate: <c>if (arg == null) ThrowNullRef(); return;</c> — no return value of its own; the checked
    /// value stays in its register. The following non-null dereference performs the same check in CIL, but the
    /// argument itself must still be evaluated (it may have side effects), so this is not a free elision.
    /// </summary>
    NullCheck,
    ArrayElementStoreByte,
    /// <summary>Bounds-checked Win64 2D reference-array getter <c>arr[i, j]</c> (rcx=arr, rdx=i, r8=j).</summary>
    Array2DElementLoad,
    /// <summary>Bounds-checked Win64 2D reference-array setter <c>arr[i, j] = value</c> (rcx=arr, rdx=i, r8=j, r9=value).</summary>
    Array2DElementStore,
    /// <summary>Allocates a managed string from a NUL-terminated UTF-8 buffer; result is a typed <c>string</c>.</summary>
    StringNew,
    /// <summary>Allocates a managed string from a UTF-8 buffer and explicit length; result is a typed <c>string</c>.</summary>
    StringNewLength,
    /// <summary>Allocates a managed string from a UTF-16 buffer and explicit length; result is a typed <c>string</c>.</summary>
    StringNewUtf16,
    /// <summary>Interns a managed string (<c>string.Intern</c>); argument and result are typed <c>string</c>.</summary>
    StringIntern,
    /// <summary>Returns the reflection <c>System.Type</c> object for a runtime type descriptor.</summary>
    TypeObject,
    /// <summary>Returns the class descriptor for a runtime type descriptor; result is a klass marker when the type is known.</summary>
    ClassFromType,
    /// <summary>Acquires a monitor on a managed object (<c>Monitor.Enter</c>).</summary>
    MonitorEnter,
    /// <summary>Releases a monitor on a managed object (<c>Monitor.Exit</c>).</summary>
    MonitorExit,
    /// <summary>Bounded struct copy by byte size: <c>memcpy(dst, src, size)</c> for size at most 15,
    /// dispatched through a size jump table; returns <c>dst</c>. Emitted as a struct assignment only
    /// when both sides prove the same struct type of exactly that size.</summary>
    StructCopy,
    /// <summary>Full memory barrier (<c>lock or dword [rsp],0; ret</c> body) → <c>Interlocked.MemoryBarrier()</c>.</summary>
    MemoryBarrier,
    /// <summary>Checked subtract thunk <c>sub ecx,edx; mov eax,ecx; ret</c> — 32-bit subtract of the first two args.</summary>
    CheckedSubtract,
    /// <summary>Checked subtract thunk <c>sub rcx,rdx; mov rax,rcx; ret</c> — 64-bit subtract of the first two args.</summary>
    CheckedSubtract64,
    /// <summary>Integer <c>Interlocked</c> accessor thunk (exact locked body; operation and width
    /// are recorded per address in the map). Emitted as the matching <c>Interlocked</c> call only
    /// when the address argument proves a by-reference integer of that width.</summary>
    InterlockedInteger,
}

/// <summary>Classification of one helper address with the evidence used (logged for verification).</summary>
public sealed record RuntimeHelperInfo(ulong Va, RuntimeHelperKind Kind, string Evidence, int CallSites);
