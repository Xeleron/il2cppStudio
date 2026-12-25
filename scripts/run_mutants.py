#!/usr/bin/env python3
"""Hand-mutant catalogue runner.

Each catalogue entry is an exact-string replacement that must occur exactly
once in its target file (checked by --check and by the test suite, so the
catalogue cannot silently rot). A mutant run applies the replacement,
builds Core, swaps the built Core assembly into a copy of the test bin,
runs the in-process test suite, and restores the file. Kill = at least one
test failure. Grouped screening (--group) applies several mutants at once;
a surviving group proves every member survives, a killed group needs
attribution by re-running members.

Usage:
  run_mutants.py --check
  run_mutants.py --only CM1,CN1
  run_mutants.py --group CM1,CN1,BN1
  run_mutants.py --all

Environment: DOTNET overrides the dotnet executable. The test project must
already be built (tests/Il2CppStudio.Tests/bin/Debug/net11.0).
"""
import argparse
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CATALOGUE = ROOT / "tests" / "mutants" / "mutant-catalogue.json"
DOTNET = os.environ.get("DOTNET", "dotnet")


def load():
    data = json.loads(CATALOGUE.read_text())
    return data["mutants"]


def check(mutants):
    bad = []
    for m in mutants:
        path = ROOT / m["file"]
        count = path.read_text().count(m["find"]) if path.exists() else -1
        if count != 1:
            bad.append((m["id"], m["file"], count))
    return bad


def run_group(mutants):
    """Apply mutants, build Core, run suite against swapped assembly. Returns (killed, detail)."""
    # Restoration is via git checkout, so refuse to touch files with local edits.
    dirty = subprocess.run(
        ["git", "status", "--porcelain", "--"] + [m["file"] for m in mutants],
        cwd=ROOT, capture_output=True, text=True).stdout.strip()
    if dirty:
        return None, f"target files have local edits, refusing: {dirty}"
    originals = {}
    try:
        for m in mutants:
            path = ROOT / m["file"]
            text = originals.setdefault(path, path.read_text())
            if text.count(m["find"]) != 1:
                return None, f"{m['id']}: anchor not unique"
            originals[path] = text.replace(m["find"], m["replace"], 1)
        for path, text in originals.items():
            path.write_text(text)
        build = subprocess.run(
            [DOTNET, "build", str(ROOT / "src/Il2CppStudio.Core/Il2CppStudio.Core.csproj"),
             "--nologo", "-v", "q", "-clp:ErrorsOnly"],
            capture_output=True, text=True, timeout=900)
        if build.returncode != 0:
            return None, "build failed: " + (build.stdout + build.stderr)[-1000:]
        test_bin = ROOT / "tests/Il2CppStudio.Tests/bin/Debug/net11.0"
        if not (test_bin / "Il2CppStudio.Tests.dll").exists():
            return None, "test project not built; build it first"
        with tempfile.TemporaryDirectory(prefix="mutant-bin-") as tmp:
            work = Path(tmp)
            for item in test_bin.iterdir():
                if item.is_file():
                    shutil.copy(item, work / item.name)
            core_bin = ROOT / "src/Il2CppStudio.Core/bin/Debug/net11.0"
            for name in ("Il2CppStudio.Core.dll", "Il2CppStudio.Core.pdb"):
                if (core_bin / name).exists():
                    shutil.copy(core_bin / name, work / name)
            run = subprocess.run(
                [DOTNET, str(work / "Il2CppStudio.Tests.dll"), "-noColor", "-stopOnFail"],
                capture_output=True, text=True, timeout=1800)
            killed = run.returncode != 0
            tail = (run.stdout + run.stderr).strip().splitlines()[-5:]
            return killed, "; ".join(tail)
    finally:
        # Restore pristine sources from git, never from a possibly-mutated copy.
        for path in originals:
            subprocess.run(["git", "checkout", "--", str(path.relative_to(ROOT))],
                           cwd=ROOT, capture_output=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify anchors only")
    parser.add_argument("--only", help="comma-separated mutant ids, run individually")
    parser.add_argument("--group", help="comma-separated mutant ids, run as one group")
    parser.add_argument("--all", action="store_true", help="run every mutant individually")
    args = parser.parse_args()

    mutants = load()
    by_id = {m["id"]: m for m in mutants}
    bad = check(mutants)
    if bad:
        for mid, file, count in bad:
            print(f"STALE {mid}: anchor occurs {count} times in {file}")
        return 1
    print(f"catalogue ok: {len(mutants)} mutants, every anchor unique")
    if args.check:
        return 0

    groups = []
    if args.only:
        groups = [[by_id[i]] for i in args.only.split(",")]
    elif args.group:
        groups = [[by_id[i] for i in args.group.split(",")]]
    elif args.all:
        groups = [[m] for m in mutants]
    else:
        parser.print_help()
        return 2

    survivors = []
    for group in groups:
        label = "+".join(m["id"] for m in group)
        killed, detail = run_group(group)
        status = "ERROR" if killed is None else "killed" if killed else "SURVIVED"
        print(f"{label}: {status} ({detail})")
        if killed is False:
            survivors.append(label)
    if survivors:
        print("survivors:", ", ".join(survivors))
    return 0


if __name__ == "__main__":
    sys.exit(main())
