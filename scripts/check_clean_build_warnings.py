#!/usr/bin/env python3
"""Build every desktop CI target from scratch and reject compiler/analyzer warnings."""

from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import dataclass
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
WARNING_RE = re.compile(r": warning ([A-Za-z]+\d+):")
PROJECT_SUFFIX_RE = re.compile(r" \[([^]\r\n]+\.csproj)\]$", re.IGNORECASE)


@dataclass(frozen=True)
class Target:
    name: str
    project: str
    graph: tuple[str, ...]


TARGETS = (
    Target(
        "CLI",
        "src/Il2CppStudio.Cli/Il2CppStudio.Cli.csproj",
        (
            "src/Il2CppStudio.Core/Il2CppStudio.Core.csproj",
            "src/Il2CppStudio.Cli/Il2CppStudio.Cli.csproj",
        ),
    ),
    Target(
        "GUI",
        "src/Il2CppStudio.Gui/Il2CppStudio.Gui.csproj",
        (
            "src/Il2CppStudio.Core/Il2CppStudio.Core.csproj",
            "src/Il2CppStudio.Ui/Il2CppStudio.Ui.csproj",
            "src/Il2CppStudio.Gui/Il2CppStudio.Gui.csproj",
        ),
    ),
    Target(
        "Tests",
        "tests/Il2CppStudio.Tests/Il2CppStudio.Tests.csproj",
        (
            "src/Il2CppStudio.Core/Il2CppStudio.Core.csproj",
            "src/Il2CppStudio.Cli/Il2CppStudio.Cli.csproj",
            "src/Il2CppStudio.Ui/Il2CppStudio.Ui.csproj",
            "tests/Il2CppStudio.Tests/Il2CppStudio.Tests.csproj",
        ),
    ),
)


def warning_counts(output: str) -> tuple[Counter[str], list[str]]:
    """Return unique warning locations by project, excluding summary repeats."""
    attributed: set[tuple[str, str]] = set()
    summaries: set[str] = set()
    for line in output.splitlines():
        if not WARNING_RE.search(line):
            continue
        suffix = PROJECT_SUFFIX_RE.search(line)
        if suffix is None:
            summaries.add(line)
            continue
        identity = line[: suffix.start()]
        project = suffix.group(1).replace("\\", "/")
        attributed.add((identity, project))

    attributed_identities = {identity for identity, _ in attributed}
    records = sorted(attributed)
    records.extend(
        (identity, "<unattributed>")
        for identity in sorted(summaries - attributed_identities)
    )
    return Counter(project for _, project in records), [identity for identity, _ in records]


def display_project(project: str) -> str:
    if project == "<unattributed>":
        return project
    native = project.replace("/", os.sep)
    if os.path.isabs(native):
        try:
            native = os.path.relpath(native, ROOT)
        except ValueError:
            pass
    return native.replace(os.sep, "/")


def build(target: Target, extra_args: list[str]) -> tuple[int, Counter[str], list[str]]:
    command = [
        "dotnet",
        "build",
        target.project,
        "-c",
        "Release",
        "-p:PublishAot=false",
        "-p:UseSharedCompilation=false",
        "--disable-build-servers",
        "--no-restore",
        "--no-incremental",
        *extra_args,
    ]
    print(f"\n===== {target.name}: dotnet restore {target.project} --force =====", flush=True)
    restored = subprocess.run(
        ["dotnet", "restore", target.project, "--force", *extra_args],
        cwd=ROOT,
        check=False,
    )
    if restored.returncode != 0:
        return restored.returncode, Counter(), []
    print(f"===== {target.name}: {' '.join(command)} =====", flush=True)
    result = subprocess.run(
        command,
        cwd=ROOT,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )
    print(result.stdout, end="", flush=True)
    counts, warnings = warning_counts(result.stdout)
    return result.returncode, counts, warnings


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--msbuild-arg",
        action="append",
        default=[],
        help="additional argument passed to each restore and build (repeatable)",
    )
    args = parser.parse_args()
    extra_args = list(args.msbuild_arg)
    if sys.platform == "darwin":
        extra_args.append("-m:1")

    failed = False
    warned = False
    for target in TARGETS:
        exit_code, raw_counts, warnings = build(target, extra_args)
        if exit_code != 0:
            print(f"{target.name} build failed with exit code {exit_code}.", file=sys.stderr)
            failed = True
            continue

        counts = Counter(
            {display_project(project): count for project, count in raw_counts.items()}
        )
        total = sum(counts.values())
        print(f"{target.name} unique warning locations: {total} (ceiling 0)")
        owners = list(target.graph)
        owners.extend(sorted(set(counts) - set(owners)))
        for project in owners:
            print(f"  {project}: {counts[project]}")
        if total:
            warned = True
            print(f"{target.name} warning details:")
            for warning in warnings:
                print(f"  {warning}")

    if failed:
        return 1
    if warned:
        print("Clean-build warning gate failed: expected zero warnings.", file=sys.stderr)
        return 1
    print("Clean-build warning gate passed: all scoped project graphs have zero warnings.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
