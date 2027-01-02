import importlib.util
import sys
import unittest
from collections import Counter
from pathlib import Path

SPEC = importlib.util.spec_from_file_location(
    "check_clean_build_warnings",
    Path(__file__).with_name("check_clean_build_warnings.py"),
)
assert SPEC is not None and SPEC.loader is not None
MODULE = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = MODULE
SPEC.loader.exec_module(MODULE)


class WarningCountsTests(unittest.TestCase):
    def test_counts_normal_and_msbuild_summary_once_per_project(self) -> None:
        project = "/repo/src/Feature/Feature.csproj"
        first = f"Feature.cs(4,13): warning CS0219: assigned but unused [{project}]"
        native = "/tmp/package/build.targets(8,5): warning NETSDK1234: native diagnostic"
        msbuild = f"MSBuild : warning MSB9000: MSBuild summary repeats [{project}]"
        output = (
            f"{first}\n{first}\n{native} [{project}]\n{msbuild}\n{msbuild}\n"
            "Build succeeded.\n    3 Warning(s)\n    0 Error(s)\n"
        )

        counts, warnings = MODULE.warning_counts(output)

        self.assertEqual(counts, Counter({project: 3}))
        self.assertEqual(warnings, [native.rsplit(" [", 1)[0], first.rsplit(" [", 1)[0], msbuild.rsplit(" [", 1)[0]])

    def test_same_source_location_is_counted_for_each_project(self) -> None:
        line = "Shared.cs(2,9): warning CS0168: unused"
        output = f"{line} [/repo/A.csproj]\n{line} [/repo/B.csproj]\n"

        counts, warnings = MODULE.warning_counts(output)

        self.assertEqual(counts, Counter({"/repo/A.csproj": 1, "/repo/B.csproj": 1}))
        self.assertEqual(warnings, [line, line])

    def test_unattributed_warning_is_still_fatal_input(self) -> None:
        counts, warnings = MODULE.warning_counts(
            "Program.cs(1,1): warning IL2026: trimming requires annotation\n"
        )

        self.assertEqual(counts, Counter({"<unattributed>": 1}))
        self.assertEqual(len(warnings), 1)

    def test_non_gate_diagnostics_are_ignored(self) -> None:
        counts, warnings = MODULE.warning_counts(
            "warning NU1900: package audit\n"
            "Program.cs(1,1): error CS1002: ; expected [Program.csproj]\n"
            "  0 Warning(s)\n"
        )

        self.assertEqual(counts, Counter())
        self.assertEqual(warnings, [])


if __name__ == "__main__":
    unittest.main()
