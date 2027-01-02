using System.Collections.Concurrent;
using System.Reflection;
using System.Reflection.PortableExecutable;
using System.Runtime.CompilerServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Il2CppStudio.Core.Decompilation;
using Il2CppStudio.Core.Metadata;

namespace Il2CppStudio.Core.Workspace;

/// <summary>
/// Reference set for a generated project: pristine Unity BCL assemblies (mscorlib, System, System.Core …) from the
/// editor install, and stub DLLs (exact signatures from metadata) for every other dependency, written once into
/// <c>&lt;export&gt;/_references</c>. Works for a single-assembly export as well as an export-all.
/// </summary>
public static class ProjectReferences
{
    /// <summary>Materializes every unique reference across all target assemblies once in a flat parallel pass.</summary>
    public static void WarmAll(
        Il2CppWorkspace ws,
        IEnumerable<AssemblyModel> assemblies,
        string referencesDir,
        BclReferenceProvider sharedBcl,
        ConcurrentDictionary<string, Lazy<string?>> materialized)
    {
        var profile = EnvSwitches.IsOn(EnvSwitches.ProfileExport);
        var swTotal = System.Diagnostics.Stopwatch.StartNew();
        var fullRefDir = Path.GetFullPath(referencesDir);
        var uniqueDeps = new Dictionary<string, AssemblyModel>(StringComparer.OrdinalIgnoreCase);
        foreach (var asm in assemblies)
        {
            foreach (var dep in DependenciesOf(ws, asm))
                if (dep.Name != asm.Name)
                    uniqueDeps.TryAdd(dep.Name, dep);
        }

        var tasks = new List<Lazy<string?>>();
        foreach (var name in sharedBcl.IsCoreClr ? new[] { "System.Private.CoreLib", "System.Runtime", "mscorlib" } : new[] { "mscorlib", "System", "System.Core" })
        {
            if (sharedBcl.Find(name) is { } p)
                tasks.Add(GetOrCreateBclLazy(p, fullRefDir, materialized, ws.Model, sharedBcl));
        }

        foreach (var dep in uniqueDeps.Values)
        {
            if (SkipDuplicateUnsafe(dep.Name, sharedBcl)) continue;
            if (BclReferenceProvider.IsBclAssembly(dep.Name) && sharedBcl.Find(dep.Name) is { } pristine)
            {
                tasks.Add(GetOrCreateBclLazy(pristine, fullRefDir, materialized, ws.Model, sharedBcl));
                continue;
            }
            var target = SafePath.ContainedPath(fullRefDir, dep.ImageName);
            tasks.Add(materialized.GetOrAdd(target, _ => new Lazy<string?>(
                () => WriteStubReference(ws, dep, fullRefDir, target),
                LazyThreadSafetyMode.ExecutionAndPublication)));
        }

        var depsMs = swTotal.ElapsedMilliseconds;
        if (tasks.Count > 1)
            Parallel.ForEach(tasks, static lazy => _ = lazy.Value);
        else if (tasks.Count == 1)
            _ = tasks[0].Value;
        if (profile)
            Console.Error.WriteLine(
                $"  ProjectRefs WarmAll: deps {depsMs}ms, materialize {swTotal.ElapsedMilliseconds - depsMs}ms, {uniqueDeps.Count} unique deps, {tasks.Count} tasks");
    }

    public static IReadOnlyList<string> Materialize(
        Il2CppWorkspace ws,
        AssemblyModel asm,
        string referencesDir,
        BclReferenceProvider? sharedBcl = null,
        ConcurrentDictionary<string, Lazy<string?>>? materialized = null)
    {
        var bcl = sharedBcl ?? new BclReferenceProvider(
            ws.Options.BclReferenceDirectory, ws.Environment.UnityVersion, null, Diagnostics.NullDiagnosticSink.Instance,
            isCoreClr: BclReferenceProvider.IsCoreClrModel(ws.Model));
        var fullRefDir = Path.GetFullPath(referencesDir);
        var paths = new List<string>();
        var coreBcl = new List<(string Pristine, Lazy<string?>? Lazy)>();
        foreach (var name in bcl.IsCoreClr ? new[] { "System.Private.CoreLib", "System.Runtime", "mscorlib" } : new[] { "mscorlib", "System", "System.Core" })
        {
            if (bcl.Find(name) is not { } p) continue;
            if (materialized is not null)
                coreBcl.Add((p, GetOrCreateBclLazy(p, fullRefDir, materialized, ws.Model, bcl)));
            else
                paths.Add(PublicizedCopyCore(p, fullRefDir, Path.GetFullPath(Path.Combine(fullRefDir, Path.GetFileName(p))),
                    SkipPublicizingFor(ws.Model, Path.GetFileNameWithoutExtension(p), bcl),
                    OriginalFieldNamesFor(ws.Model, Path.GetFileNameWithoutExtension(p))));
        }

        var depEntries = new List<(string? PristineFallback, Lazy<string?> Lazy)>();
        var uncachedStubs = new List<(AssemblyModel Dep, string Target)>();
        foreach (var dep in DependenciesOf(ws, asm).Where(d => d.Name != asm.Name))
        {
            if (SkipDuplicateUnsafe(dep.Name, bcl)) continue;
            if (BclReferenceProvider.IsBclAssembly(dep.Name) && bcl.Find(dep.Name) is { } pristine)
            {
                if (materialized is not null)
                    depEntries.Add((pristine, GetOrCreateBclLazy(pristine, fullRefDir, materialized, ws.Model, bcl)));
                else
                    paths.Add(PublicizedCopyCore(pristine, fullRefDir, Path.GetFullPath(Path.Combine(fullRefDir, Path.GetFileName(pristine))),
                        SkipPublicizingFor(ws.Model, Path.GetFileNameWithoutExtension(pristine), bcl),
                        OriginalFieldNamesFor(ws.Model, Path.GetFileNameWithoutExtension(pristine))));
                continue;
            }
            var target = SafePath.ContainedPath(fullRefDir, dep.ImageName);
            if (materialized is not null)
            {
                var lazy = materialized.GetOrAdd(target, _ => new Lazy<string?>(
                    () => WriteStubReference(ws, dep, fullRefDir, target),
                    LazyThreadSafetyMode.ExecutionAndPublication));
                depEntries.Add((null, lazy));
            }
            else
            {
                uncachedStubs.Add((dep, target));
            }
        }

        if (materialized is not null)
        {
            var pending = new List<Lazy<string?>>();
            foreach (var (_, lazy) in coreBcl)
                if (lazy is { IsValueCreated: false }) pending.Add(lazy);
            foreach (var (_, lazy) in depEntries)
                if (!lazy.IsValueCreated) pending.Add(lazy);
            if (pending.Count > 1)
                Parallel.ForEach(pending, lazy => _ = lazy.Value);

            foreach (var (pristine, lazy) in coreBcl)
                paths.Add(lazy?.Value ?? pristine);
            foreach (var (fallback, lazy) in depEntries)
                if ((lazy.Value ?? fallback) is { } resolved)
                    paths.Add(resolved);
        }
        else if (uncachedStubs.Count > 0)
        {
            var resolved = new string?[uncachedStubs.Count];
            if (uncachedStubs.Count > 1)
                Parallel.For(0, uncachedStubs.Count, i => resolved[i] = WriteStubReference(ws, uncachedStubs[i].Dep, fullRefDir, uncachedStubs[i].Target));
            else
                resolved[0] = WriteStubReference(ws, uncachedStubs[0].Dep, fullRefDir, uncachedStubs[0].Target);
            foreach (var r in resolved)
                if (r is not null) paths.Add(r);
        }
        return paths;
    }

    /// <summary>Collects the simple names of every assembly scope named in the module's type signatures.</summary>
    private static void CollectSignatureScopes(ModuleDefinition module, HashSet<string> scopeNames,
        ISet<string>? onlyDeclaringFullNames = null) =>
        WalkTypeSignatures(module, n => scopeNames.Add(n), null, onlyDeclaringFullNames);

    /// <summary>
    /// Collects the full names of types from the given stub-discovered assemblies that this module
    /// references, from signatures and from method-body member references.
    /// </summary>
    private static void CollectReferencedTypes(ModuleDefinition module, HashSet<string> stubDepNames, HashSet<string> typeFullNames,
        Dictionary<string, string>? duplicateHomes = null, string? rootAssemblyName = null, HashSet<string>? preferredHomes = null)
    {
        void NoteType(string? fullName, string? scopeName)
        {
            if (fullName is null || scopeName is null) return;
            if (stubDepNames.Contains(scopeName)) typeFullNames.Add(fullName);
            if (duplicateHomes is null || preferredHomes is null || rootAssemblyName is null) return;
            if (!duplicateHomes.TryGetValue(fullName, out var home)) return;
            if (home.Equals(rootAssemblyName, StringComparison.OrdinalIgnoreCase)) return;
            if (home.Equals(scopeName, StringComparison.OrdinalIgnoreCase)) return;
            preferredHomes.Add(home);
        }
        WalkTypeSignatures(module, null, tr => NoteType(tr.FullName, AssemblyScopeName(tr.Scope)), null);
        foreach (var type in module.GetAllTypes())
        {
            foreach (var m in type.Methods)
            {
                if (m.CilMethodBody is null) continue;
                foreach (var ins in m.CilMethodBody.Instructions)
                {
                    if (ins.Operand is IMemberDescriptor md && md.DeclaringType is { } dt)
                    {
                        var (fullName, scopeName) = DeclaringKey(dt);
                        NoteType(fullName, scopeName);
                    }
                }
            }
        }
    }

    private static string? AssemblyScopeName(IResolutionScope? scope) => scope switch
    {
        AssemblyReference ar => ar.Name?.Value,
        ITypeDescriptor td => AssemblyScopeName(td.Scope),
        _ => null,
    };

    private static (string? FullName, string? ScopeName) DeclaringKey(ITypeDescriptor tdr) => tdr switch
    {
        TypeReference tr => (tr.FullName, AssemblyScopeName(tr.Scope)),
        TypeSpecification ts => DeclaringKeyFromSignature(ts.Signature),
        // Same-module definition: the owning assembly is the module being walked, never a stub dependency.
        TypeDefinition td => (td.FullName, null),
        _ => (null, null),
    };

    private static (string? FullName, string? ScopeName) DeclaringKeyFromSignature(TypeSignature? sig)
    {
        switch (sig)
        {
            case GenericInstanceTypeSignature gi:
                return gi.GenericType switch
                {
                    TypeReference tr => (tr.FullName, AssemblyScopeName(tr.Scope)),
                    ITypeDefOrRef tdr => DeclaringKey(tdr),
                    var other => (other.FullName, null),
                };
            case TypeDefOrRefSignature s:
                return DeclaringKey(s.Type);
            case ByReferenceTypeSignature br:
                return DeclaringKeyFromSignature(br.BaseType);
            case PointerTypeSignature ptr:
                return DeclaringKeyFromSignature(ptr.BaseType);
            case SzArrayTypeSignature sz:
                return DeclaringKeyFromSignature(sz.BaseType);
            case ArrayTypeSignature arr:
                return DeclaringKeyFromSignature(arr.BaseType);
            default:
                return (null, null);
        }
    }

    private static void WalkTypeSignatures(ModuleDefinition module, Action<string>? onScopeName,
        Action<TypeReference>? onTypeReference, ISet<string>? onlyDeclaringFullNames)
    {
        void FromTypeDefOrRef(ITypeDefOrRef? tdr)
        {
            switch (tdr)
            {
                case TypeReference tr:
                    if (AssemblyScopeName(tr.Scope) is { } n) onScopeName?.Invoke(n);
                    onTypeReference?.Invoke(tr);
                    break;
                case TypeSpecification ts:
                    FromSignature(ts.Signature);
                    break;
            }
        }

        void FromSignature(TypeSignature? sig)
        {
            switch (sig)
            {
                case null:
                    break;
                case TypeDefOrRefSignature s:
                    FromTypeDefOrRef(s.Type);
                    break;
                case GenericInstanceTypeSignature gi:
                    FromTypeDefOrRef(gi.GenericType);
                    foreach (var a in gi.TypeArguments) FromSignature(a);
                    break;
                case ByReferenceTypeSignature br:
                    FromSignature(br.BaseType);
                    break;
                case PointerTypeSignature ptr:
                    FromSignature(ptr.BaseType);
                    break;
                case SzArrayTypeSignature sz:
                    FromSignature(sz.BaseType);
                    break;
                case ArrayTypeSignature arr:
                    FromSignature(arr.BaseType);
                    break;
                case PinnedTypeSignature pin:
                    FromSignature(pin.BaseType);
                    break;
                case TypeSpecificationSignature tsp:
                    FromSignature(tsp.BaseType);
                    break;
            }
        }

        foreach (var type in module.GetAllTypes())
        {
            if (onlyDeclaringFullNames is not null && !onlyDeclaringFullNames.Contains(type.FullName)) continue;
            FromTypeDefOrRef(type.BaseType);
            foreach (var iface in type.Interfaces) FromTypeDefOrRef(iface.Interface);
            foreach (var f in type.Fields) FromSignature(f.Signature?.FieldType);
            foreach (var p in type.Properties)
            {
                if (p.Signature is { } ps)
                    foreach (var pt in ps.ParameterTypes) FromSignature(pt);
            }
            foreach (var m in type.Methods)
            {
                if (m.Signature is not { } msig) continue;
                FromSignature(msig.ReturnType);
                foreach (var pt in msig.ParameterTypes) FromSignature(pt);
            }
        }
    }

    /// <summary>
    /// The assemblies a generated project needs: the metadata reference closure plus every assembly scope the emitted
    /// stub actually names. IL2CPP builds do not always list statically referenced assemblies in the metadata reference
    /// table (merged plugin images can reference none while their code still calls into third-party libraries), so the
    /// stub's own assembly references are the authoritative set — missing them leaves the project with CS0246 usings.
    /// </summary>
    // DependenciesOf re-parses stub modules with AsmResolver; export calls it per assembly
    // (WarmAll + per-assembly project write), so memoize per workspace. Callers only
    // enumerate the result; a copy is returned so the cached list cannot be mutated.
    private static readonly ConditionalWeakTable<Il2CppWorkspace, ConcurrentDictionary<string, List<AssemblyModel>>> DependenciesCache = new();

    internal static List<AssemblyModel> DependenciesOf(Il2CppWorkspace ws, AssemblyModel asm)
    {
        var cache = DependenciesCache.GetOrCreateValue(ws);
        if (cache.TryGetValue(asm.Name, out var cached)) return [.. cached];
        // The stub-signature sweep is a pure function of the binary, the
        // metadata and this build, so it is also cached content-addressed
        // across runs; a validated hit skips re-parsing every dependency stub.
        var diskKey = DependenciesDiskKey(ws, asm);
        if (diskKey is not null && TryReadDependenciesDiskCache(diskKey, ws, out var diskResult))
        {
            cache[asm.Name] = diskResult;
            return [.. diskResult];
        }
        var result = DependenciesOfUncached(ws, asm);
        cache[asm.Name] = result;
        if (diskKey is not null) TryWriteDependenciesDiskCache(diskKey, result);
        return [.. result];
    }

    private static readonly ConditionalWeakTable<Il2CppWorkspace, string> WorkspaceContentKeys = new();

    private static string? DependenciesDiskKey(Il2CppWorkspace ws, AssemblyModel asm)
    {
        if (EnvSwitches.IsOn(EnvSwitches.NoCache) || ws.Binary is null)
            return null;
        try
        {
            var contentKey = WorkspaceContentKeys.GetValue(ws,
                static w => Registration.RegistrationCache.ComputeKey(w.Binary!, w.Metadata));
            Span<byte> mvid = stackalloc byte[16];
            typeof(ProjectReferences).Assembly.ManifestModule.ModuleVersionId.TryWriteBytes(mvid);
            return SecureCache.ContentKey("project-deps-v1",
                System.Text.Encoding.UTF8.GetBytes(contentKey),
                System.Text.Encoding.UTF8.GetBytes(asm.Name),
                mvid.ToArray());
        }
        catch
        {
            return null;
        }
    }

    private static string DependenciesDiskPath(string key) =>
        Path.Combine(SecureCache.Root, "project-deps-cache", SafePath.SanitizeSegment(key) + ".txt");

    private static bool TryReadDependenciesDiskCache(string key, Il2CppWorkspace ws, out List<AssemblyModel> result)
    {
        result = [];
        var path = DependenciesDiskPath(key);
        if (!File.Exists(path) || SecureCache.IsSymlink(path)) return false;
        try
        {
            var lines = File.ReadAllLines(path);
            if (lines.Length < 2 || lines[0] != key) return false;
            var byName = new Dictionary<string, AssemblyModel>(StringComparer.Ordinal);
            foreach (var a in ws.Model.Assemblies) byName.TryAdd(a.Name, a);
            var list = new List<AssemblyModel>(lines.Length - 1);
            foreach (var name in lines.Skip(1))
            {
                if (!byName.TryGetValue(name, out var dep)) return false;
                list.Add(dep);
            }
            result = list;
            return true;
        }
        catch
        {
            result = [];
            return false;
        }
    }

    private static void TryWriteDependenciesDiskCache(string key, List<AssemblyModel> result)
    {
        var path = DependenciesDiskPath(key);
        var tmp = path + "." + Guid.NewGuid().ToString("N") + ".tmp";
        try
        {
            SecureCache.CreatePrivateDirectory(Path.GetDirectoryName(path)!);
            File.WriteAllLines(tmp, new[] { key }.Concat(result.Select(a => a.Name)));
            SecureCache.RestrictFile(tmp);
            File.Move(tmp, path, overwrite: true);
        }
        catch
        {
            try { if (File.Exists(tmp)) File.Delete(tmp); } catch { /* best-effort temp cleanup */ }
        }
    }

    private static List<AssemblyModel> DependenciesOfUncached(Il2CppWorkspace ws, AssemblyModel asm)
    {
        var closure = new List<AssemblyModel>(AssemblyClosure.Of(ws.Model, asm));
        var known = closure.Select(a => a.Name).ToHashSet(StringComparer.OrdinalIgnoreCase);
        var image = ws.Stubs.FindImage(asm.ImageName);
        if (image < 0) return closure;
        byte[]? bytes;
        try { bytes = ws.Decompiler.GetStubImage(image); }
        catch (InvalidOperationException) { return closure; }
        if (bytes is null) return closure;

        Dictionary<string, AssemblyModel> bySimpleName = new(StringComparer.OrdinalIgnoreCase);
        foreach (var a in ws.Model.Assemblies)
        {
            bySimpleName.TryAdd(a.Name, a);
            bySimpleName.TryAdd(Path.GetFileNameWithoutExtension(a.ImageName), a);
        }
        AsmResolver.DotNet.ModuleDefinition module;
        try { module = AsmResolver.DotNet.ModuleDefinition.FromBytes(bytes); }
        catch (Exception ex) when (ex is BadImageFormatException or InvalidOperationException) { return closure; }
        var stubDeps = new List<AssemblyModel>();
        foreach (var reference in module.AssemblyReferences)
        {
            if (reference.Name?.Value is not { } name) continue;
            if (!known.Add(name)) continue;
            if (bySimpleName.TryGetValue(name, out var dep) && dep.Name != asm.Name)
            {
                closure.Add(dep);
                stubDeps.Add(dep);
            }
        }
        // Assemblies named only in the signatures of the types this assembly actually references from its
        // direct dependencies are missing too (e.g. an interface in ProxyCallCallback's Invoke signature
        // lives in a third assembly — CS0012 when this assembly binds that delegate). Expand along exactly
        // those referenced types, over every direct dependency (metadata closure and stub-discovered
        // alike): collect the assemblies named in their signatures, nothing broader (the dependencies'
        // full closures would pull in every implementation-only reference wholesale).
        if (stubDeps.Count > 0 || closure.Count > 1)
        {
            var directDeps = closure.Where(d => !ReferenceEquals(d, asm)).ToList();
            var directNames = directDeps.Select(d => d.Name).ToHashSet(StringComparer.OrdinalIgnoreCase);
            var referencedTypes = new HashSet<string>(StringComparer.Ordinal);
            var duplicateHomes = DuplicateTypeHomesFor(ws.Model);
            var preferredHomes = new HashSet<string>(StringComparer.OrdinalIgnoreCase);
            CollectReferencedTypes(module, directNames, referencedTypes, duplicateHomes, asm.Name, preferredHomes);
            // Per-dependency signature-scope collection is independent; run it
            // in parallel and apply results in the original dependency order
            // (scope names sorted) so the closure order stays deterministic.
            var depScopes = new HashSet<string>?[directDeps.Count];
            Parallel.For(0, directDeps.Count, i =>
            {
                var dep = directDeps[i];
                var depImage = ws.Stubs.FindImage(dep.ImageName);
                if (depImage < 0) return;
                var depBytes = ws.Decompiler.GetStubImage(depImage);
                if (depBytes is null) return;
                var scopeNames = new HashSet<string>(StringComparer.OrdinalIgnoreCase);
                try
                {
                    var depModule = AsmResolver.DotNet.ModuleDefinition.FromBytes(depBytes);
                    CollectSignatureScopes(depModule, scopeNames, referencedTypes);
                }
                catch (Exception ex) when (ex is BadImageFormatException or InvalidOperationException) { return; }
                depScopes[i] = scopeNames;
            });
            foreach (var scopeNames in depScopes)
            {
                if (scopeNames is null) continue;
                foreach (var scopeName in scopeNames.OrderBy(n => n, StringComparer.OrdinalIgnoreCase))
                {
                    if (!known.Add(scopeName)) continue;
                    if (bySimpleName.TryGetValue(scopeName, out var dep2) && dep2.Name != asm.Name)
                        closure.Add(dep2);
                }
            }
            // A type duplicated across assemblies is publicized only in its home assembly; the other copies stay
            // internal. Add the home assembly when this stub references a non-home copy, so the compiler binds the
            // accessible definition instead of failing with CS0122 (or CS0433 if both copies were public).
            foreach (var homeName in preferredHomes)
            {
                if (!known.Add(homeName)) continue;
                if (bySimpleName.TryGetValue(homeName, out var home) && home.Name != asm.Name)
                    closure.Add(home);
            }
        }
        return closure;
    }

    private static readonly ConcurrentDictionary<string, bool> MscorlibHasUnsafe = new(StringComparer.Ordinal);

    /// <summary>
    /// Unity's mscorlib already declares <c>System.Runtime.CompilerServices.Unsafe</c>; referencing the standalone
    /// assembly as well makes every use ambiguous (CS0433), so only add it when the BCL really lacks the type.
    /// </summary>
    internal static bool SkipDuplicateUnsafe(string name, BclReferenceProvider bcl)
    {
        if (name.Equals("System.Private.CoreLib", StringComparison.OrdinalIgnoreCase))
            return !bcl.IsCoreClr && bcl.Find("mscorlib") is not null;
        if (!name.Equals("System.Runtime.CompilerServices.Unsafe", StringComparison.OrdinalIgnoreCase)) return false;
        var corlibPath = bcl.IsCoreClr ? bcl.Find("System.Private.CoreLib") : bcl.Find("mscorlib");
        if (corlibPath is null) return false;
        return MscorlibHasUnsafe.GetOrAdd(Path.GetFullPath(corlibPath), static path =>
        {
            try
            {
                return AsmResolver.DotNet.ModuleDefinition.FromFile(path).GetAllTypes().Any(t =>
                    t.Namespace == "System.Runtime.CompilerServices" && t.Name == "Unsafe");
            }
            catch
            {
                return false;
            }
        });
    }

    private static Lazy<string?> GetOrCreateBclLazy(string pristine, string fullRefDir, ConcurrentDictionary<string, Lazy<string?>> materialized, MetadataModel model, BclReferenceProvider bcl)
    {
        var target = Path.GetFullPath(Path.Combine(fullRefDir, Path.GetFileName(pristine)));
        return materialized.GetOrAdd(target, _ => new Lazy<string?>(
            () => PublicizedCopyCore(pristine, fullRefDir, target, SkipPublicizingFor(model, Path.GetFileNameWithoutExtension(pristine), bcl),
                OriginalFieldNamesFor(model, Path.GetFileNameWithoutExtension(pristine))),
            LazyThreadSafetyMode.ExecutionAndPublication));
    }

    private static string? WriteStubReference(Il2CppWorkspace ws, AssemblyModel dep, string referencesDir, string target)
    {
        var image = ws.Stubs.FindImage(dep.ImageName);
        if (image >= 0 && ws.Decompiler.GetStubImage(image) is { } bytes)
        {
            var key = ws.Stubs.GetVerifiedAssemblyPublicKey(image);
            WriteAtomic(target, referencesDir, PublicizeCached(bytes,
                SkipPublicizingFor(ws.Model, dep.Name), key, isIl2CppStub: true));
            return target;
        }
        return File.Exists(target) ? target : null;
    }

    /// <summary>Publicized copy of a pristine BCL assembly (IL2CPP also inlines BCL internals such as DateTime._dateData).</summary>
    private static string PublicizedCopy(string pristine, string referencesDir, ConcurrentDictionary<string, Lazy<string?>>? materialized)
    {
        var target = Path.GetFullPath(Path.Combine(referencesDir, Path.GetFileName(pristine)));
        if (materialized is not null)
        {
            return materialized.GetOrAdd(target, _ => new Lazy<string?>(() => PublicizedCopyCore(pristine, referencesDir, target), LazyThreadSafetyMode.ExecutionAndPublication)).Value
                ?? pristine;
        }
        return PublicizedCopyCore(pristine, referencesDir, target);
    }

    private static string PublicizedCopyCore(string pristine, string referencesDir, string target, ISet<string>? skipTypeFullNames = null,
        IReadOnlyDictionary<string, IReadOnlyList<string>>? originalFieldNames = null)
    {
        if (File.Exists(target)) return target;
        try
        {
            WriteAtomic(target, referencesDir, PublicizeCached(File.ReadAllBytes(pristine), skipTypeFullNames, null, isIl2CppStub: false, originalFieldNames));
            return target;
        }
        // A reference copy that cannot be publicized must not kill the export: fall back to the
        // pristine assembly, whose private members then fail visibly at compile time instead.
        catch (Exception ex) when (ex is BadImageFormatException or InvalidOperationException or AggregateException) { return pristine; }
    }

    /// <summary>
    /// Content-addressed cache for publicized references: the publicizer is a
    /// pure function of (input bytes, skip set, public key, stub flag, this
    /// build), so a warm export reuses the exact bytes a cold export produced
    /// instead of re-parsing and re-writing every BCL/stub reference. Keyed by
    /// SHA-256 over all inputs plus the Core MVID; IL2CPPSTUDIO_NO_CACHE=1
    /// disables it together with the decompile cache (cold measurement).
    /// </summary>
    private static byte[] PublicizeCached(byte[] bytes, ISet<string>? skipTypeFullNames, byte[]? publicKey, bool isIl2CppStub,
        IReadOnlyDictionary<string, IReadOnlyList<string>>? originalFieldNames = null)
    {
        if (EnvSwitches.IsOn(EnvSwitches.NoCache))
            return ReferencePublicizer.Publicize(bytes, skipTypeFullNames, publicKey, isIl2CppStub, originalFieldNames);
        try
        {
            var skipTag = skipTypeFullNames is null
                ? ""
                : string.Join("\n", skipTypeFullNames.OrderBy(n => n, StringComparer.Ordinal));
            var renameTag = originalFieldNames is null
                ? ""
                : string.Join("\n", originalFieldNames.OrderBy(kv => kv.Key, StringComparer.Ordinal)
                    .Select(kv => kv.Key + "=" + string.Join(",", kv.Value)));
            var mvid = typeof(ProjectReferences).Assembly.ManifestModule.ModuleVersionId.ToByteArray();
            var key = SecureCache.ContentKey(
                $"reference-publicize-v2\0{(isIl2CppStub ? "stub" : "bcl")}\0{skipTag}\0{renameTag}",
                bytes, publicKey ?? [], mvid);
            var dir = Path.Combine(SecureCache.Root, "reference-cache");
            var path = Path.Combine(dir, key + ".dll");
            if (File.Exists(path) && !SecureCache.IsSymlink(path))
                return File.ReadAllBytes(path);
            var publicized = ReferencePublicizer.Publicize(bytes, skipTypeFullNames, publicKey, isIl2CppStub);
            Directory.CreateDirectory(dir);
            if (!SecureCache.IsSymlink(dir))
            {
                var tmp = Path.Combine(dir, key + "." + Guid.NewGuid().ToString("N") + ".tmp");
                File.WriteAllBytes(tmp, publicized);
                File.Move(tmp, path, overwrite: true);
            }
            return publicized;
        }
        catch (Exception ex) when (ex is IOException or UnauthorizedAccessException)
        {
            return ReferencePublicizer.Publicize(bytes, skipTypeFullNames, publicKey, isIl2CppStub, originalFieldNames);
        }
    }

    // Full names (AsmResolver '/' nested separator) defined by more than one assembly, mapped to their home
    // assembly: mscorlib first, then other BCL assemblies, then by name. Internal BCL types compiled into
    // several assemblies (System.Number, RSAManaged) are publicized only in their home copy (see
    // ReferencePublicizer's skip set) so consumers referencing both assemblies see no CS0433 ambiguity.
    private static readonly ConditionalWeakTable<MetadataModel, Dictionary<string, string>> DuplicateTypeHomes = new();

    internal static Dictionary<string, string> DuplicateTypeHomesFor(MetadataModel model) =>
        DuplicateTypeHomes.GetValue(model, static m =>
        {
            var byFullName = new Dictionary<string, List<AssemblyModel>>(StringComparer.Ordinal);
            foreach (var asm in m.Assemblies)
            {
                foreach (var type in AllTypes(asm))
                {
                    var key = type.FullName.Replace('+', '/');
                    if (!byFullName.TryGetValue(key, out var list)) byFullName[key] = list = [];
                    if (!list.Contains(asm)) list.Add(asm);
                }
            }
            var result = new Dictionary<string, string>(StringComparer.Ordinal);
            foreach (var (fullName, assemblies) in byFullName)
            {
                if (assemblies.Count < 2) continue;
                result[fullName] = assemblies
                    .OrderBy(a => a.Name.Equals("mscorlib", StringComparison.OrdinalIgnoreCase)
                        || a.Name.Equals("System.Private.CoreLib", StringComparison.OrdinalIgnoreCase) ? 0
                        : BclReferenceProvider.IsBclAssembly(a.Name) ? 1 : 2)
                    .ThenBy(a => a.Name, StringComparer.OrdinalIgnoreCase)
                    .First().Name;
            }
            return result;
        });

    /// <summary>Home assemblies to add for referenced duplicated types whose copy in the referenced scope is not the home.</summary>
    internal static HashSet<string> PreferredDuplicateHomes(MetadataModel model, string rootAssemblyName,
        IEnumerable<(string FullName, string ScopeName)> referenced)
    {
        var homes = DuplicateTypeHomesFor(model);
        var result = new HashSet<string>(StringComparer.OrdinalIgnoreCase);
        foreach (var (fullName, scopeName) in referenced)
        {
            if (!homes.TryGetValue(fullName, out var home)) continue;
            if (home.Equals(rootAssemblyName, StringComparison.OrdinalIgnoreCase)) continue;
            if (home.Equals(scopeName, StringComparison.OrdinalIgnoreCase)) continue;
            result.Add(home);
        }
        return result;
    }

    private static readonly ConcurrentDictionary<string, Dictionary<string, string>> BclDuplicateTypeHomes = new(StringComparer.OrdinalIgnoreCase);

    /// <summary>
    /// Internal BCL types compiled into multiple pristine BCL assemblies (e.g. <c>Interop</c> in
    /// <c>mscorlib</c>, <c>System</c>, <c>System.Core</c>, <c>System.Xml</c>, <c>System.Configuration</c>)
    /// are publicized only in their home assembly (<c>mscorlib</c>/<c>System.Private.CoreLib</c> first,
    /// then alphabetical) so consumers referencing several BCL DLLs do not hit CS0433.
    /// </summary>
    internal static Dictionary<string, string> BclDuplicateTypeHomesFor(BclReferenceProvider bcl)
    {
        var corlib = bcl.IsCoreClr ? bcl.Find("System.Private.CoreLib") : bcl.Find("mscorlib");
        var dir = corlib is not null ? Path.GetDirectoryName(Path.GetFullPath(corlib)) : null;
        if (string.IsNullOrEmpty(dir) || !Directory.Exists(dir)) return [];
        return BclDuplicateTypeHomesForDirectory(dir);
    }

    internal static Dictionary<string, string> BclDuplicateTypeHomesForDirectory(string bclDir) =>
        BclDuplicateTypeHomes.GetOrAdd(Path.GetFullPath(bclDir), static dir =>
        {
            var byFullName = new Dictionary<string, List<string>>(StringComparer.Ordinal);
            foreach (var dllPath in Directory.EnumerateFiles(dir, "*.dll"))
            {
                var asmName = Path.GetFileNameWithoutExtension(dllPath);
                if (!BclReferenceProvider.IsBclAssembly(asmName)) continue;
                try
                {
                    using var stream = File.OpenRead(dllPath);
                    using var pe = new PEReader(stream);
                    if (!pe.HasMetadata) continue;
                    var reader = System.Reflection.Metadata.PEReaderExtensions.GetMetadataReader(pe);
                    foreach (var th in reader.TypeDefinitions)
                    {
                        var td = reader.GetTypeDefinition(th);
                        if ((td.Attributes & TypeAttributes.VisibilityMask) is TypeAttributes.Public or TypeAttributes.NestedPublic)
                            continue;
                        var name = reader.GetString(td.Name);
                        if (name == "<Module>") continue;
                        var fullName = BuildAsmResolverFullName(reader, th, td);
                        if (!byFullName.TryGetValue(fullName, out var list))
                            byFullName[fullName] = list = [];
                        if (!list.Contains(asmName, StringComparer.OrdinalIgnoreCase))
                            list.Add(asmName);
                    }
                }
                catch (Exception ex) when (ex is IOException or BadImageFormatException or InvalidOperationException)
                {
                }
            }
            var result = new Dictionary<string, string>(StringComparer.Ordinal);
            foreach (var (fullName, assemblies) in byFullName)
            {
                if (assemblies.Count < 2) continue;
                result[fullName] = assemblies
                    .OrderBy(a => a.Equals("mscorlib", StringComparison.OrdinalIgnoreCase)
                        || a.Equals("System.Private.CoreLib", StringComparison.OrdinalIgnoreCase) ? 0 : 1)
                    .ThenBy(a => a, StringComparer.OrdinalIgnoreCase)
                    .First();
            }
            return result;
        });

    private static string BuildAsmResolverFullName(System.Reflection.Metadata.MetadataReader reader,
        System.Reflection.Metadata.TypeDefinitionHandle handle, System.Reflection.Metadata.TypeDefinition td)
    {
        var name = reader.GetString(td.Name);
        var declaring = td.GetDeclaringType();
        if (!declaring.IsNil)
        {
            var dt = reader.GetTypeDefinition(declaring);
            return BuildAsmResolverFullName(reader, declaring, dt) + "/" + name;
        }
        var ns = reader.GetString(td.Namespace);
        return ns.Length == 0 ? name : ns + "." + name;
    }

    /// <summary>
    /// Original metadata field names per type (AsmResolver '/' nested separator, field order preserved)
    /// for one assembly, so a fallback BCL reference copy can restore names another editor version
    /// renamed. Only types with fields are included.
    /// </summary>
    internal static Dictionary<string, IReadOnlyList<string>> OriginalFieldNamesFor(MetadataModel model, string assemblyName)
    {
        var result = new Dictionary<string, IReadOnlyList<string>>(StringComparer.Ordinal);
        foreach (var asm in model.Assemblies)
        {
            if (!asm.Name.Equals(assemblyName, StringComparison.OrdinalIgnoreCase)) continue;
            foreach (var type in AllTypes(asm))
                if (type.Fields.Count > 0)
                    result[type.FullName.Replace('+', '/')] = [.. type.Fields.Select(f => f.Name)];
        }
        return result;
    }

    internal static HashSet<string> SkipPublicizingFor(MetadataModel model, string assemblyName, BclReferenceProvider? bcl = null)
    {
        var homes = DuplicateTypeHomesFor(model);
        var skip = new HashSet<string>(StringComparer.Ordinal);
        foreach (var (fullName, home) in homes)
            if (!home.Equals(assemblyName, StringComparison.OrdinalIgnoreCase)) skip.Add(fullName);
        if (bcl is not null && BclReferenceProvider.IsBclAssembly(assemblyName))
        {
            foreach (var (fullName, home) in BclDuplicateTypeHomesFor(bcl))
                if (!home.Equals(assemblyName, StringComparison.OrdinalIgnoreCase)) skip.Add(fullName);
        }
        return skip;
    }

    private static IEnumerable<TypeModel> AllTypes(AssemblyModel asm)
    {
        foreach (var type in asm.Namespaces.SelectMany(n => n.Types))
        {
            yield return type;
            foreach (var nested in NestedTypes(type)) yield return nested;
        }
    }

    private static IEnumerable<TypeModel> NestedTypes(TypeModel type)
    {
        foreach (var nested in type.NestedTypes)
        {
            yield return nested;
            foreach (var deeper in NestedTypes(nested)) yield return deeper;
        }
    }

    private static void WriteAtomic(string target, string referencesDir, byte[] content)
    {
        // Warm re-export into the same directory: identical reference bytes
        // are already in place, so skip the rewrite entirely.
        try
        {
            if (File.Exists(target) && new FileInfo(target).Length == content.Length
                && File.ReadAllBytes(target).AsSpan().SequenceEqual(content))
                return;
        }
        catch (IOException) { /* fall through to the atomic write */ }
        Directory.CreateDirectory(referencesDir);
        var tmp = Path.Combine(referencesDir, $"{Path.GetFileName(target)}.{Guid.NewGuid():N}.tmp");
        try
        {
            File.WriteAllBytes(tmp, content);
            File.Move(tmp, target, overwrite: true);
        }
        catch (IOException) when (File.Exists(target))
        {
            // Another worker already materialized this reference concurrently.
        }
        finally
        {
            try { if (File.Exists(tmp)) File.Delete(tmp); } catch { /* best-effort temp cleanup */ }
        }
    }
}
