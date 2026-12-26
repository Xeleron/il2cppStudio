#!/usr/bin/env python3
"""Check Core line/branch coverage against the ratchet floor.

Parses a Cobertura report produced by dotnet-coverage wrapping the
in-process test runner, dedupes (file, line) across classes (nested,
partial and generic instantiations repeat lines), keeps only src/
files outside obj/ and generated sources, and prints per-assembly
and per-subsystem coverage. Exits non-zero when Core line or branch
coverage falls below scripts/coverage-floor.json.

The floor is set from a measured run (measured minus 0.5 points) and
ratchets only upward: raise it in the same commit that re-measures
higher coverage, never lower it to make a run pass. Coverage here is
clean-clone coverage; fixture-gated tests skip, so always quote the
skip count alongside any coverage number (pass --test-results).
"""
import argparse
import json
import re
import sys
import xml.etree.ElementTree as ET
from collections import defaultdict
from pathlib import Path


def rel_src_path(filename):
    path = (filename or "").replace("\\", "/")
    if "/src/" in path:
        rel = path.split("/src/", 1)[1]
    elif path.startswith("src/"):
        rel = path[len("src/"):]
    else:
        return None
    if "/obj/" in rel or rel.startswith("obj/") or rel.endswith(".g.cs"):
        return None
    return rel


def subsystem(rel):
    parts = rel.split("/")
    proj = parts[0]
    if proj != "Il2CppStudio.Core":
        return proj
    area = parts[1] if len(parts) > 1 else "(root)"
    if area == "Lifting" and len(parts) > 3:
        return "Lifting/" + parts[2]
    if area == "Decompilation" and len(parts) > 3:
        return "Decompilation/" + parts[2]
    return area


PROJECT_DIRS = {
    "Il2CppStudio.Core", "Il2CppStudio.Cli", "Il2CppStudio.Ui",
    "Il2CppStudio.Gui", "Il2CppStudio.Android", "vendor",
}
# Cobertura filenames are absolute locally but project-relative in CI
# (for example "src/Accuracy/File.cs" inside the Core package), so
# the package name supplies the project segment when it is missing.
PACKAGE_PREFIX = {
    "Il2CppStudio.Core": "Il2CppStudio.Core/",
    "il2cppstudio": "Il2CppStudio.Cli/",
    "WasmDisassembler": "vendor/WasmDisassembler/",
}


def parse(xml_path):
    # file -> {line: [hits, branch_covered, branch_total]}
    files = defaultdict(dict)
    cur_pkg = None
    for event, elem in ET.iterparse(xml_path, events=("start", "end")):
        if event == "start":
            if elem.tag == "package":
                cur_pkg = elem.get("name")
            continue
        if elem.tag != "class":
            continue
        rel = rel_src_path(elem.get("filename"))
        if rel is not None and rel.split("/")[0] not in PROJECT_DIRS:
            prefix = PACKAGE_PREFIX.get(cur_pkg)
            rel = prefix + rel if prefix else None
        lines_el = elem.find("lines")
        if rel is not None and lines_el is not None:
            d = files[rel]
            for ln in lines_el.findall("line"):
                n = int(ln.get("number"))
                hits = int(ln.get("hits"))
                bc = bt = 0
                cc = ln.get("condition-coverage")
                if cc:
                    m = re.search(r"\((\d+)/(\d+)\)", cc)
                    if m:
                        bc, bt = int(m.group(1)), int(m.group(2))
                if n in d:
                    d[n][0] = max(d[n][0], hits)
                    d[n][1] = max(d[n][1], bc)
                    d[n][2] = max(d[n][2], bt)
                else:
                    d[n] = [hits, bc, bt]
        elem.clear()
    return files


def agg(items):
    lc = lt = bc = bt = 0
    for d in items:
        for hits, b_c, b_t in d.values():
            lt += 1
            lc += hits > 0
            bc += b_c
            bt += b_t
    return lc, lt, bc, bt


def pct(cov, total):
    return 100.0 * cov / total if total else 0.0


def fmt(lc, lt, bc, bt):
    return (f"line {pct(lc, lt):5.2f}% ({lc}/{lt})  "
            f"branch {pct(bc, bt):5.2f}% ({bc}/{bt})")


def skip_count(test_results):
    root = ET.parse(test_results).getroot()
    total = skipped = failed = 0
    for assembly in root.iter("assembly"):
        total += int(assembly.get("total", 0))
        skipped += int(assembly.get("skipped", 0))
        failed += int(assembly.get("failed", 0))
    return total, skipped, failed


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("cobertura", help="Cobertura XML from dotnet-coverage")
    ap.add_argument("--floor", default=str(Path(__file__).with_name("coverage-floor.json")))
    ap.add_argument("--test-results", help="xUnit XML from the same run, to quote skips")
    args = ap.parse_args()

    files = parse(args.cobertura)
    if not files:
        print("No src/ files found in coverage report; refusing to pass.", file=sys.stderr)
        return 1

    by_assembly = defaultdict(list)
    by_subsystem = defaultdict(list)
    zero_files = 0
    for rel, d in files.items():
        by_assembly[rel.split("/")[0]].append(d)
        by_subsystem[subsystem(rel)].append(d)
        if d and all(hits == 0 for hits, _bc, _bt in d.values()):
            zero_files += 1

    print("Per assembly:")
    for name in sorted(by_assembly):
        items = by_assembly[name]
        print(f"  {name:<28} {len(items):4d} files  {fmt(*agg(items))}")
    print(f"  {'TOTAL (src)':<28} {len(files):4d} files  {fmt(*agg(files.values()))}")
    print(f"  files at 0% line coverage: {zero_files}")

    print("Per subsystem:")
    for name in sorted(by_subsystem):
        items = by_subsystem[name]
        print(f"  {name:<28} {len(items):4d} files  {fmt(*agg(items))}")

    if args.test_results:
        total, skipped, failed = skip_count(args.test_results)
        print(f"Tests: {total} total, {failed} failed, {skipped} skipped "
              f"(coverage is clean-clone coverage; quote skips with it)")

    core = agg(by_assembly.get("Il2CppStudio.Core", []))
    if core[1] == 0:
        print("No Core coverage found; refusing to pass.", file=sys.stderr)
        return 1
    line_pct, branch_pct = pct(core[0], core[1]), pct(core[2], core[3])

    with open(args.floor) as f:
        floor = json.load(f)["core"]
    print(f"Core: line {line_pct:.2f}% (floor {floor['line']:.2f}%), "
          f"branch {branch_pct:.2f}% (floor {floor['branch']:.2f}%)")
    ok = True
    if line_pct < floor["line"]:
        print(f"FAIL: Core line coverage {line_pct:.2f}% below floor {floor['line']:.2f}% "
              f"(delta {line_pct - floor['line']:+.2f}pt)", file=sys.stderr)
        ok = False
    if branch_pct < floor["branch"]:
        print(f"FAIL: Core branch coverage {branch_pct:.2f}% below floor {floor['branch']:.2f}% "
              f"(delta {branch_pct - floor['branch']:+.2f}pt)", file=sys.stderr)
        ok = False
    if ok:
        print("Coverage floor: PASS")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
