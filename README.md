# Il2CppStudio

**Il2CppStudio** is a fast, 100% MIT-licensed, pure-C# decompiler and binary analysis suite built specifically for **Unity IL2CPP** games.

When a Unity game is built with the IL2CPP backend, its C# scripts are compiled into native machine code (`GameAssembly.dll`, `libil2cpp.so`, `.wasm`, or console binaries) and the original managed DLLs are stripped away—meaning standard .NET decompilers like ILSpy or dnSpy can no longer read the game logic. **Il2CppStudio reverses that pipeline in one tool:** drop in a game folder or console archive, and it unpacks the binary, parses `global-metadata.dat`, lifts native instructions back into CIL, and decompiles them straight into readable, compilable C#.

Designed to replace juggling 4,000 different unpackers, dumpers, and Python scripts, Il2CppStudio is vibe-coded (and I admit it!), so it won't output textbook-perfect C# on every single edge case yet—but it already compiles massive commercial `Assembly-CSharp` projects with zero errors at high speed. If you run into bugs or broken output, please open an issue so I can fix them.

> [!TIP]
> **Looking to build IL2CPP mods?** Check out my companion tool, **[EasyModMaker](https://github.com/ningengit/EasyModMaker)**, to go from decompiled C# in Il2CppStudio straight to working Unity IL2CPP mods.

---

## What Is It For?

- **Game Modding & Compatibility Research:** Inspect classes, field offsets, method RVAs, string literals, lazy cross-references (**Find Usages** / `xrefs`), and reconstructed C# logic—or export IDA Pro (`ida_il2cpp.py`) & Ghidra (`ghidra_il2cpp.py`) annotation scripts—to build hooks, patches, and mods.
- **Recovering Lost Source Code:** Reconstruct C# projects from your own compiled Unity IL2CPP builds when original source files are lost.
- **Debugging, Porting & Preservation:** Analyze how Unity builds behave across PC, mobile, WebGL, and console targets without switching tools per platform.
- **AI-Assisted Reverse Engineering:** Run Il2CppStudio headlessly via CLI or its built-in **MCP server** so AI coding agents can search types, inspect metadata, and decompile or disassemble methods directly.

---

## Quick Start

- **Desktop & Android GUI:** Launch Il2CppStudio, then drag and drop a game folder or archive (`.apk`, `.xapk`, `.ipa`, `.nsp`, `.pkg`, WebGL, etc.) onto the window—or use **File → Load File** (selecting a standalone binary or `global-metadata.dat` will automatically prompt for its companion file if it isn't auto-detected; on Android, use **File → Open Installed App…**).
- **Headless CLI:**
  ```bash
  # Export decompiled C# from a game folder or archive
  il2cppstudio load "path/to/game" --export "path/to/output"
  il2cppstudio load "path/to/game.nsp" --keyset "path/to/prod.keys" --export "path/to/output"
  il2cppstudio load "path/to/game.pkg" --passcode "00000000000000000000000000000000"
  ```
- **MCP Server (AI Agents):**
  ```bash
  il2cppstudio --mcp
  ```

---

## Why Il2CppStudio?

- **100% Pure C# Core (Zero Native Dependencies):** All 6 lifters (`x86`, `x64`, `ARMv7/Thumb-2`, `ARM64`, `Wasm32`, and `asm.js`), archive extractors, and the mobile syntax highlighter are written in pure managed C#. No `capstone.dll`, no `libonigwrap.so`, and no platform-specific native headaches—compile once, run anywhere.
- **All-in-One Archive & Console Loading:** No need for separate tools like `nstool`, `pkgextract`, `WDU`, or `Il2CppDumper`. Open Windows/Linux folders, `.apk`, `.xapk`, `.ipa`, PS4 `.pkg`/`.prx`, Nintendo Switch `.nsp`/`main`, or WebGL (`.wasm` / `asm.js`) builds directly.
- **On-Device Android Decompilation:** On Android, **File → Open Installed App…** scans installed Unity IL2CPP games and loads `global-metadata.dat` and `libil2cpp.so` straight from Split APKs (App Bundles) and `NativeLibraryDir`—no root and no external APK extractor required.
- **Bring Your Own Keys (Nintendo Switch):** Il2CppStudio **never** bundles copyrighted console keys or bypasses DRM. Loading a Switch `.nsp` requires your own `prod.keys` file (dumped from your own console) via the GUI prompt or the CLI `--keyset` flag.
- **Runs Natively Everywhere:** Built on .NET 11 and Avalonia UI, running natively on **Windows (`x64`/`arm64`)**, **Linux (`x64`/`arm64`)**, **macOS (`x64`/`arm64`)**, and **Android (`arm64-v8a`, Android 7.0 / API 24+)**.

---

## Supported Targets & Current Status

| Target / Area | Status | Details |
| :--- | :--- | :--- |
| **Windows (`x64` / `x86` / `arm64`) & Linux (`x64`)** | Supported | Fast metadata loading, native-to-C# lifting (including Win32 `x86` cdecl/x87/SSE and Windows ARM64 PE), and 0-error `Assembly-CSharp` compilation across Unity 5.3–7000.0. |
| **Android & Chrome OS (`.apk` / `.xapk` / Split APKs / Installed Apps)** | Supported | Zero-copy archive streaming, Split-APK bundle support, Unity 7000 `lib/<abi>/libil2cpp-global-metadata.dat.so` discovery, on-device installed-app picker, pure-C# ARMv7/Thumb-2, ARM64, x86 & x64 lifting on all 7 host platforms, and 0-error `Assembly-CSharp` compilation. |
| **WebGL (`.wasm` & Legacy `asm.js`)** | Supported | Modern `.wasm` + `unitywebdata` (`.br`, `.gz`, `.unityweb`, uncompressed) **and** legacy Unity 5.3–5.5 `asm.js` (`*.jsgz`, `*.js.memgz`, `*.datagz`, plus Unity 5.5 Brotli `*.asm.jsbr`, `*.membr`, `*.databr`) with full type recovery and `AsmJsLifter` method-body decompilation. |
| **PlayStation 4 (`.pkg` & `.prx`)** | Supported | Native C# `.pkg`/PFS extraction, FSELF-to-ELF64 unpacking (`Il2CppUserAssemblies.prx`), Orbis relocations, SysV AMD64 lifting, and 0-error `Assembly-CSharp` compilation. |
| **Nintendo Switch (`main` NSO & `.nsp`)** | Supported | Commercial Switch `Assembly-CSharp` builds (67,000+ methods) compile with **0 errors**, with direct `.nsp` loading via user-supplied `prod.keys` (`title.keys` + embedded `.tik` fallback). |
| **iOS (`.ipa`) & macOS (`.app` / Mach-O)** | Experimental | Mach-O64 (`arm64`/`x86_64`, Universal/Fat, chained fixups) and zero-copy `.ipa` loading work on decrypted test samples (FairPlay-encrypted App Store IPAs cannot be decrypted off-device); needs more testing against custom-compiled Apple builds before full release. |
| **Metadata Versions** | v16 – v112 | Full support from **Unity 5.3 (`v16`)** through **Unity 6000.3 (`v39`)**, **Unity 6000.6 (`v108`)**, **Unity 6000.7 (`v112`)**, and **Unity 7000.0 (`v112`)** (including `Il2CppSectionMetadata`, compact `v112` `methodSigs`/token reconstruction, and metadata-embedded generic/RGCTX tables). |
| **Performance & UI** | Active / Polishing | Zero-copy memory-mapped archive slicing for `Stored` `.apk`/`.xapk`/`.ipa`/`.data` entries (with `*-resources.dat` parity). Cold `--export-all --substitute-bcl` runs finish in ~38s (~10.5s warm via Brotli `.dcache`). Includes GUI drag-and-drop, two-step companion-file prompts (`GameAssembly` ↔ `global-metadata.dat`), debounced/virtualized search, and a pure-C# VS Code Dark+ syntax highlighter for Android & IL views. |

---

## What's New in v2.5.0

- **Metadata `v112` & Unity 6000.7 / 7000.0 Support:** Added full `v112` 45-section header parsing, compact `methodSigs` & per-image ECMA-335 token reconstruction, Unity 7000 Android APK `lib/<abi>/libil2cpp-global-metadata.dat.so` extraction, and Unity 7000+ `Il2CppClass.vtable` (`0x138`) layout handling.
- **Unity 5.3 (`v16`) & Legacy WebGL Parity:** Added synthetic ECMA-335 token generation, `v16` RGCTX/32-bit `< v21` offsets, full ARMv7/Thumb-2 & ELF32 x86 PLT/EH/helper lifting, Unity 5.5 Brotli WebGL (`.databr`/`.asm.jsbr`/`.membr`), and legacy Mono BCL directory resolution (`Mono\lib\mono\unity`, `2.0`).
- **WebAssembly (`Wasm32`) Modern Unity 6000.5–7000.0 Support (Pass 3):** Extended `WasmDisassembler` (`WasmMnemonic : ushort`), `WasmBinaryImage` (`DataCount`/`Tag` sections), and `WasmLifter` with sign-extension ops (`0xC0`–`0xC4`), reference types (`0xD0`–`0xD6`), legacy Wasm exception handling (`try`/`catch`/`catch_all`/`delegate`/`throw`/`rethrow`), bit/float ops (`rotl`/`rotr`/`clz`/`ctz`/`popcnt`/`copysign`), `0xFC` saturating truncations & bulk-memory (`memory.copy`/`memory.fill`), and `0xFD` `v128` SIMD lifting—cutting Unity `6000.5`–`7000.0` WebGL `Assembly-CSharp` lift failures from `90–98` down to `12–14`.
- **Win32 (`x86`) Lifter & FairPlay Mach-O Guard (Pass 2):** Added clean-room x86 runtime helper classification (`_ftol2`, `_aullshr`/`_allshr`/`_allshl`, `CastClass`, `CompareExchange`, `_chkstk`/`__alloca_probe`) and SIMD/bit-op lifting (`andps`, `shufps`, `psrldq`, `unpckhpd`, `shrd`/`shld`, `btr`/`bts`, `adc`), plus a FairPlay-encrypted Mach-O (`cryptid != 0`) `IS2001` range guard with clean metadata-only fallback.
- **Lifter & C# Decompilation Upgrades (PR #2, #3, #4, #6, #7):** Added Win64 interface-slot tail-call proving, `Interlocked.CompareExchange<T>` atomic helper recovery, closed `Nullable<T>` / `KeyValuePair<K, V>` / anonymous-type field layouts, P/Invoke `[DllImport]` recovery, spilled-argument preservation across joins, resolved-member rewrite protection, all-zero reinterpretation folding (`null`/`default(T)`) with named local/binary `Asm` addresses, Win64 single-field pointer-sized struct reference carrier recovery, getter-sugar write-position blocking, publicized reference-assembly pre-warming, `ExportService` thread-pool deadlock fix, and `InlinedCallReconstructor` match budgets.
- **GUI & Dependency Maintenance:** Updated to **Avalonia `12.2.1`**, refreshed Load File dialogs/filters across all supported targets, and added two-step companion-file pickers when opening standalone binaries or `global-metadata.dat` files.

## Scope, Limitations & Responsible Use

### Scope & Limitations
Reconstructed C# output is **not the original source code**. IL2CPP compilation and native optimization discard or transform local variable names, comments, formatting, file layout, and some high-level C# constructs. Because of this:

- Decompiled C# can differ in structure from the original code, and complex methods or edge cases may still require manual inspection.
- Clean compilation proves syntactic and type validity, not byte-for-byte equivalence or identical runtime behavior in every edge case.
- Platform and format coverage varies by target (see **Supported Targets & Current Status** above); experimental targets may not work on every build. Reproducible bug reports from builds you are authorized to share are always welcome.

### Responsible Use
Il2CppStudio is a general-purpose Unity IL2CPP analysis and C# reconstruction tool intended for legitimate workflows such as recovering your own lost source code, modding and compatibility research, debugging, software preservation, porting, and education.

Using Il2CppStudio does not grant ownership of analyzed software or permission to redistribute, commercially exploit, or reproduce someone else's intellectual property. You are solely responsible for complying with applicable laws, licenses, copyrights, and terms of use—do not use this tool for unauthorized redistribution, plagiarism, impersonation, or infringement.

---

## MCP Server (AI / Agent Integration)

`Il2CppStudio.Cli` includes a built-in stdio MCP server (JSON-RPC 2.0 over `stdin`/`stdout`, with diagnostics strictly on `stderr`) that keeps a loaded workspace session in memory across tool calls:

```bash
il2cppstudio --mcp
# or
il2cppstudio mcp
```

In the desktop GUI, click **Copy MCP Config** in the status bar (or **Tools → Copy MCP Config**) to copy a ready-to-paste `mcpServers` snippet with the resolved `il2cppstudio` binary path for **Antigravity** (`~/.gemini/config/mcp_config.json`), **Claude Desktop** (`claude_desktop_config.json`), **Claude Code** (`.mcp.json`), or **Cursor**:

```json
{
  "mcpServers": {
    "il2cppstudio": {
      "command": "il2cppstudio",
      "args": ["mcp"]
    }
  }
}
```

Use the full path to `il2cppstudio.exe` (Windows) or `il2cppstudio` (Linux/macOS) if it is not on your `PATH`.

**Exposed tools (14):** `load_workspace`, `list_assemblies`, `search_types`, `search_methods`, `search_strings`, `inspect_type`, `decompile_type`, `decompile_method`, `disassemble_method`, `export_assembly`, `find_callers`, `find_field_refs`, `find_string_refs`, and `export_scripts`.

---

## Building from Source

### Prerequisites
- **Runtime:** `.NET 11 SDK` (`net11.0`, C# 15).
- **Android Builds (Optional):** `.NET Android` workload (`dotnet workload install android`), Android SDK, and JDK 21+ (auto-detected from `ANDROID_HOME` / Android Studio).
- **IDE / Editor:** Visual Studio 2026, VS Code, Antigravity IDE, or JetBrains Rider.
- **Local Reference Assemblies (Optional):** Il2CppStudio can automatically use local Unity Hub editor installations (`C:\Program Files\Unity\Hub\Editor`) to resolve matching BCL reference assemblies (`--substitute-bcl`, including legacy Mono `2.0`/`unity` and `MonoBleedingEdge`).

### Build & Run
```bash
git clone https://github.com/ningengit/il2cppStudio.git
cd il2cppStudio
dotnet build -c Release
```

Run the desktop GUI directly:
```bash
dotnet run --project src/Il2CppStudio.Gui -c Release
```

Build self-contained release packages for all 7 targets (`win-x64`, `win-arm64`, `linux-x64`, `linux-arm64`, `osx-x64`, `osx-arm64`, and `android-arm64`) into `dist/` on Windows `cmd` (pass `--aot` to also emit Native AOT `win-x64` CLI in `dist/win-x64-aot`):
```cmd
release.cmd
release.cmd --aot
```

Publish the **Native AOT** CLI / `--mcp` binary (zero .NET runtime dependency, near-instant cold startup; requires matching native C++/linker toolchain on the host OS, e.g. `win-x64`, `linux-x64`, or `osx-arm64`):
```bash
dotnet publish src/Il2CppStudio.Cli/Il2CppStudio.Cli.csproj -c Release -r win-x64 -p:PublishAot=true -o dist/win-x64-aot
```

Or publish an individual desktop target manually:
```bash
dotnet publish src/Il2CppStudio.Gui/Il2CppStudio.Gui.csproj -c Release -r win-x64 --self-contained -o dist/win-x64
dotnet publish src/Il2CppStudio.Gui/Il2CppStudio.Gui.csproj -c Release -r win-arm64 --self-contained -o dist/win-arm64
dotnet publish src/Il2CppStudio.Gui/Il2CppStudio.Gui.csproj -c Release -r linux-x64 --self-contained -o dist/linux-x64
dotnet publish src/Il2CppStudio.Gui/Il2CppStudio.Gui.csproj -c Release -r linux-arm64 --self-contained -o dist/linux-arm64
dotnet publish src/Il2CppStudio.Gui/Il2CppStudio.Gui.csproj -c Release -r osx-arm64 --self-contained -o dist/osx-arm64
dotnet publish src/Il2CppStudio.Gui/Il2CppStudio.Gui.csproj -c Release -r osx-x64 --self-contained -o dist/osx-x64
```

---

## Testing & Validation

Il2CppStudio includes an automated suite of **350+ tests** covering unit and cross-platform integration scenarios (`tests/Il2CppStudio.Tests`) guarding against regressions across Windows (`x64`/`x86`/`arm64`), Linux, Android & Chrome OS (`arm64-v8a`/`armeabi-v7a`/`x86`/`x64`/Split APKs), WebGL (`.wasm`/`asm.js`, Brotli/Gzip/uncompressed), PS4, Switch, iOS/Mach-O, and **Unity `5.3` through `7000.0`** (`v16`–`v112`).

```bash
dotnet test -c Release
```

Or via PowerShell:
```powershell
.\test.ps1
```

---

## Companion Tools & Reference Material

### Companion Tools
- **[EasyModMaker](https://github.com/ningengit/EasyModMaker)** — A companion modding tool for Unity IL2CPP games. Use Il2CppStudio to inspect types, fields, and decompiled C# code, then use EasyModMaker to build and apply IL2CPP mods without the usual boilerplate.

### Open-Source Libraries & Structural References
Everything in Il2CppStudio is **100% MIT-licensed** (zero GPL/AGPL dependencies). The following permissive open-source projects are consumed via NuGet or were studied as structural references:

- **ICSharpCode.Decompiler (ILSpy)** — Powers the C# AST reconstruction and custom decompilation transform pipeline.
- **AsmResolver** — PE/metadata token resolution and stub assembly generation.
- **Iced** — High-performance x86/x64 disassembly and instruction decoding engine.
- **AsmArm64** — Pure-C# ARM64 disassembly engine (consumed via NuGet).
- **WasmDisassembler (Cpp2IL)** — Pure-C# WebAssembly disassembler and structural reference for Mach-O chained fixups, IR design, calling-convention profiles, and IL2CPP metadata inspection.
- **Il2CppDumper** — Foundational structural reference for binary formats (ELF, PE, Mach-O, NSO, WebAssembly), metadata pointers, and version-specific struct layouts across metadata `v16–v31+`.
- **orbis (`orbis-pkg` / `orbis-pfs`) & ps4-pkg-extractor** — MIT/Apache-2.0 and Unlicense references for native C# PlayStation 4 `.pkg` and PFS extraction.
- **PS5-SELF-TO-ELF** — MIT reference for stripping PlayStation FSELF wrappers back into standard ELF64 binaries.
- **nstool & Ghidra-Switch-Loader** — MIT/ISC references for Nintendo Switch `.nsp`/NCA/NSO container parsing.
- **uwdtool, WDU & Web Global Metadata Parser** — Reference logic for unpacking Unity WebGL `unitywebdata` containers and `global-metadata.dat`.
- **Avalonia UI (`Avalonia` / `Avalonia.Android`)** — Cross-platform XAML-based .NET UI framework powering the desktop and Android interfaces.

---

## License

This project is open-source under the **MIT License**.
