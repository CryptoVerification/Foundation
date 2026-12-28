"""Positive and deliberately failing fixtures, never added to the library."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from audit_axioms import (ROOT, analyse, analyse_modules, check_file, check_probe,
                          cross_duplicates, module_probe, read_manifest)
from check_public_imports import (EXAMPLES, LIBRARY, check, local_graph, mathlib_roots,
                                  read_imports, sources, test_targets as lake_test_targets)
from verify import (LAKE_BUILD, check_version, fetch_mathlib_cache, readme_examples,
                    verification_summary, verification_table)


def info(text):
    return json.dumps({"severity": "information", "data": text})


class ExperimentTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with patch.object(sys, "path", [str(ROOT / "docs/experiments"), *sys.path]):
            import lean_support
        cls.support = lean_support

    def test_names_and_warnings(self):
        support = self.support
        report = {"errors": [], "axioms": {"Example.a": [], "Example.b": ["propext"]}}
        with (patch.object(support.subprocess, "run") as run,
              patch.object(support, "check_file", return_value=report) as check):
            run.return_value.returncode = 0
            actual = support._check_declarations("Foundation.Logic", ["b", "a"], "Example.")
            self.assertEqual(actual, {"a": [], "b": ["propext"]})
            self.assertEqual(check.call_args.args[1], ["Example.b", "Example.a"])
            self.assertEqual(run.call_args.args[0], ["lake", "--wfail", "build", "Foundation.Logic"])
            report["errors"].append("Lean warning")
            with self.assertRaisesRegex(RuntimeError, "Lean warning"):
                support._check_declarations("Foundation.Logic", ["a"], "Example.")

    def test_changed_source(self):
        support = self.support
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source = root / "Proof.lean"
            source.write_text("module")
            with (patch.object(support, "ROOT", root),
                  patch.object(support, "_inputs", return_value=[source]),
                  patch.object(support, "_check_declarations") as check,
                  patch.object(support, "_prerequisite", return_value={"Proof.lean": "wrong"})):
                with self.assertRaisesRegex(RuntimeError, "Prerequisite source changed"):
                    support.verify("script.py", "Foundation", ["x"], prerequisites=["old.py"])
                check.assert_not_called()
                check.side_effect = lambda *_: source.write_text("module\nimport Init")
                with self.assertRaisesRegex(RuntimeError, "Source changed during verification"):
                    support.verify("script.py", "Foundation", ["x"])


class AuditTests(unittest.TestCase):
    def test_brouwer_sources(self):
        checker = ROOT / "docs/experiments/classical-bit-encryption-lean-brouwer.py"
        subprocess.run([sys.executable, checker, "--check-sources"], cwd=ROOT, check=True)

    def lean(self, source):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "Probe.lean"
            path.write_text("module\n\npublic section\n" + source + "\n#print axioms probe\n",
                            encoding="utf-8")
            return check_file(path, ["probe"], Path(d), in_lake=False)

    def test_comment_and_no_axioms(self):
        report = self.lean("-- sorry is not part of this term\ntheorem probe : True := True.intro")
        self.assertFalse(report["errors"], report)
        self.assertEqual(report["axioms"], {"probe": []})

    def test_unfinished(self):
        report = self.lean("theorem probe : True := by sorry")
        self.assertIn("sorryAx", report["axioms"]["probe"])
        self.assertTrue(report["errors"])

    def test_unknown(self):
        report = self.lean("theorem other : True := True.intro")
        self.assertNotEqual(report["exit_code"], 0)
        self.assertIn("output missing probe", report["errors"])

    def test_unapproved(self):
        report = self.lean("axiom foreignClaim : False\ntheorem probe : False := foreignClaim")
        self.assertEqual(report["exit_code"], 0)
        self.assertIn("foreignClaim", report["axioms"]["probe"])
        self.assertTrue(report["errors"])

    def test_errors_even_with_matching_count(self):
        ok = info("'a' does not depend on any axioms")
        self.assertTrue(analyse(["a"], ok, 1)["errors"])
        report = analyse(["b"], ok, 0)
        self.assertIn("output unexpected a", report["errors"])
        self.assertIn("output missing b", report["errors"])
        report = analyse(["a", "a"], ok + "\n" + ok, 0)
        self.assertEqual(len(report["errors"]), 2)
        for malformed in ("", "{}", "non-json", info("ok"),
                          info("'a' depends on axioms: [propext"),
                          info("'a' depends on axioms: [propext, ]")):
            self.assertTrue(analyse(["a"], malformed, 0)["errors"])

    def test_multiline(self):
        valid = info("'a' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]")
        self.assertFalse(analyse(["a"], valid, 0)["errors"])
        prime = info("'Namespace.a'' does not depend on any axioms")
        self.assertFalse(analyse(["Namespace.a'"], prime, 0)["errors"])

    def test_lean_identifier_punctuation(self):
        header = "module\n\nimport Foundation.Machine.Subroutine\n"
        for name in ("Machine.Program.followedBy_getElem?_halt", "read!", "x'", "φ₁"):
            self.assertFalse(check_probe(header + f"#print axioms {name}\n", [name]))
            result = analyse([name], info(f"'{name}' does not depend on any axioms"), 0)
            self.assertFalse(result["errors"], result)
            self.assertEqual(result["axioms"], {name: []})
        for name in ("?hole", "a..b", "A.!", "x #eval true"):
            self.assertTrue(check_probe(header + f"#print axioms {name}\n", [name]))

    def test_direct_queries_only(self):
        header = "module\n\nimport Foundation.A\n-- sorry inside a comment\n"
        query = "#print axioms probe\n"
        self.assertFalse(check_probe(header + query, ["probe"]))
        self.assertTrue(check_probe(header.removeprefix("module\n") + query, ["probe"]))
        for extra in ("module", "import all Foundation", "theorem probe : True := True.intro",
                      "axiom probe : False",
                      '#eval IO.println "fake"', "#print axioms other", "#print axioms probe"):
            self.assertTrue(check_probe(header + extra + "\n" + query, ["probe"]))
        self.assertTrue(check_probe(header, ["probe"]))
        self.assertTrue(check_probe(query, ["probe"]))

    def test_owners(self):
        self.assertEqual(cross_duplicates({"a": ["X"], "b": ["Y"]}, "manifest"), [])
        self.assertEqual(cross_duplicates({"a": ["X"], "b": ["X"]}, "output"),
                         ["output duplicate X in a, b"])

    def test_pinned_version(self):
        for tool, fmt in (("lean", "Lean (version {}, arch, commit abc, Release)"),
                          ("lake", "Lake version 5.0.0-src (Lean version {})")):
            check_version(tool, fmt.format("4.33.0"), "4.33.0")
            for other in ("4.33.0-rc1", "4.33.0.1", "4.33.1"):
                with self.assertRaises(ValueError):
                    check_version(tool, fmt.format(other), "4.33.0")

    def test_first_install(self):
        banner = "Lean (version 4.33.0, x86_64-unknown-linux-gnu, commit abc, Release)\n"
        installer = "info: downloading Lean\ninfo: installing /home/runner/.elan/toolchains/lean\n"
        check_version("lean", installer + banner, "4.33.0")
        for invalid in (installer, installer + banner.replace("4.33.0", "4.33.0-rc1"),
                        banner + banner, banner.replace("4.33.0", "4.33.1") + banner):
            with self.assertRaises(ValueError):
                check_version("lean", invalid, "4.33.0")

    def test_manifest(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "targets"
            for invalid in ("", "[docs/a-axioms.lean]\n", "noHeader",
                            "[../a-axioms.lean]\nb", "[docs/a-axioms.lean]\nb\n[docs/a-axioms.lean]\nc"):
                path.write_text(invalid)
                with self.assertRaises(ValueError):
                    read_manifest(path)

    def test_verification_table(self):
        report = {"commands": [
            {"label": "coverage", "exit_code": 0, "seconds": 0.13},
            {"label": "build", "exit_code": 1, "seconds": 42.5},
            {"label": "interrupted", "exit_code": None},
        ]}
        table = verification_table(report)
        self.assertIn("| coverage | passed | 0.13 |", table)
        self.assertIn("| build | failed | 42.5 |", table)
        self.assertIn("| interrupted | incomplete | — |", table)

    def test_verification_summary(self):
        report = {"commands": [], "scope": "full", "archives": "hit", "project_cache": "partial"}
        self.assertNotIn("Checked axiom dependencies", verification_summary(report))
        report["coverage"] = {"covered": 7, "default_modules": 3, "public_modules": 5,
                              "example_modules": 2}
        report["audit"] = {"declarations": 2400, "unique": 8}
        summary = verification_summary(report)
        self.assertIn("7 local modules", summary)
        self.assertIn("2,400 declarations", summary)
        self.assertIn("8 individually tracked names", summary)

    def test_readme_examples(self):
        code = "module\n\nimport Foundation\n"
        markdown = f"```lean\n{code}```\n```sh\nlake build\n```\n```lean\n{code}```"
        self.assertEqual(readme_examples(markdown), [code, code])
        for empty in ["no examples", "```lean\n\n```"]:
            with self.assertRaisesRegex(ValueError, "nonempty Lean example"):
                readme_examples(empty)

    def test_build_warnings(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            (root / "lean-toolchain").write_bytes((ROOT / "lean-toolchain").read_bytes())
            (root / "lakefile.toml").write_text('name = "probe"\n[[lean_lib]]\nname = "Probe"\n')
            source = root / "Probe.lean"

            def build(*command):
                return subprocess.run([*command, "Probe"], cwd=root, text=True,
                                      stdout=subprocess.PIPE, stderr=subprocess.STDOUT)

            # Informational output from examples is allowed.
            source.write_text("module\n\n#check Nat\n")
            clean = build(*LAKE_BUILD)
            self.assertEqual(clean.returncode, 0, clean.stdout)
            source.write_text("module\n\nexample (unused : Nat) : True := True.intro\n")
            fresh = build(*LAKE_BUILD)
            self.assertIn("warning: Probe.lean", fresh.stdout)
            self.assertNotEqual(fresh.returncode, 0, fresh.stdout)
            # A developer's ordinary build may have cached the warning.
            cached = build("lake", "build")
            self.assertEqual(cached.returncode, 0, cached.stdout)
            replay = build(*LAKE_BUILD)
            self.assertIn("warning: Probe.lean", replay.stdout)
            self.assertNotEqual(replay.returncode, 0, replay.stdout)

    def test_lake_test_driver(self):
        self.assertIn(LIBRARY, lake_test_targets())
        self.assertIn(EXAMPLES, lake_test_targets())
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "lakefile.toml"
            driver = 'testDriver = "Checks"\n[[lean_lib]]\nname = "Checks"\n'
            for bad in ["", driver, driver + 'roots = ["Other"]',
                        driver + 'roots = ["Foundation.A", "Foundation.A"]']:
                with self.subTest(config=bad), self.assertRaises(ValueError):
                    path.write_text(bad)
                    lake_test_targets(path)

    def test_module_header(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            path = root / "Foundation.lean"
            path.write_text("/- /- import X -/ -/\nmodule\n\npublic import Foundation.A\n"
                            "import Foundation.B\nmeta import Foundation.A\n"
                            "public meta import Foundation.C\n")
            imports, exports = read_imports(sources(root))
            self.assertEqual(imports, {"Foundation": ["Foundation.A", "Foundation.B", "Foundation.C"]})
            self.assertEqual(exports, {"Foundation": ["Foundation.A"]})
            path.write_text("module\npublic import Foundation.A\nimport Foundation.A\n")
            with self.assertRaisesRegex(ValueError, "Duplicate imports"):
                read_imports(sources(root))
            path.write_text("-- module\nimport Foundation.A\n")
            with self.assertRaisesRegex(ValueError, "Missing module header"):
                read_imports(sources(root))

    def test_module_paths(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            src = root / "Foundation"
            (src / "A").mkdir(parents=True)
            (src / "A/B.lean").touch()
            self.assertEqual(sources(root)["Foundation.A.B"], src / "A/B.lean")
            # A dotted filename could otherwise mask a nested module in the full audit.
            (src / "A.B.lean").touch()
            with self.assertRaisesRegex(ValueError, "Invalid local module path"):
                sources(root)

    def test_public_coverage(self):
        targets = [LIBRARY, EXAMPLES]
        graph = {"Foundation": ["Foundation.A"], "Foundation.A": ["Foundation.B"],
                 "Foundation.B": [], "Foundation.C": [], LIBRARY: ["Foundation"],
                 EXAMPLES: ["Foundation.Examples.Test"], "Foundation.Examples.Test": ["Foundation.C"]}
        # Even though Test sees C, C must be independently reachable by clients.
        with self.assertRaisesRegex(ValueError, "Foundation.C"):
            check(graph, targets, graph)
        graph[LIBRARY].append("Foundation.C")
        with self.assertRaisesRegex(ValueError, "Foundation.C"):
            check(graph, targets, {**graph, LIBRARY: ["Foundation"]})
        report = check(graph, targets, graph)
        self.assertEqual(report["default_modules"], 3)
        self.assertEqual(report["public_modules"], 5)
        self.assertEqual(report["example_modules"], 2)
        self.assertEqual(report["covered"], 7)
        with self.assertRaisesRegex(ValueError, "Missing build target"):
            check(graph, [LIBRARY], graph)
        with self.assertRaisesRegex(ValueError, "Missing local module"):
            check(graph, [*targets, "Foundation.D"], graph)
        graph[EXAMPLES] = []
        with self.assertRaisesRegex(ValueError, "Foundation.Examples.Test"):
            check(graph, targets, graph)

    def test_subject_coverage(self):
        scheme = "Foundation.Symmetric.Scheme"
        # A direct All import would hide the omission from Symmetric.
        graph = {"Foundation": [], LIBRARY: ["Foundation", "Foundation.Symmetric", scheme],
                 "Foundation.Symmetric": [], scheme: [], EXAMPLES: []}
        with self.assertRaisesRegex(ValueError, "Missing from Foundation.Symmetric"):
            check(graph, [LIBRARY, EXAMPLES], graph)
        graph["Foundation.Symmetric"].append(scheme)
        with self.assertRaisesRegex(ValueError, "Missing from Foundation.Symmetric"):
            check(graph, [LIBRARY, EXAMPLES], {**graph, "Foundation.Symmetric": []})
        check(graph, [LIBRARY, EXAMPLES], graph)

    def test_mathlib_cache_roots(self):
        imports = {
            "Foundation": ["Foundation.A", "Mathlib.B", "Init", "MathlibOther"],
            "Foundation.A": ["Mathlib.B", "Mathlib.A"],
            "Foundation.Unused": ["Mathlib"],
            LIBRARY: ["Foundation", "Foundation.Extra"],
            EXAMPLES: ["Foundation.Examples.Trace", "Mathlib.D"],
            "Foundation.Extra": ["Mathlib.E", "Foundation.A"],
            "Foundation.Examples.Trace": ["Mathlib.C"],
        }
        graph = local_graph(imports)
        self.assertEqual(graph["Foundation"], ["Foundation.A"])
        roots = mathlib_roots(imports, graph, ["Foundation", "Foundation.Examples.Trace"])
        self.assertEqual(roots, ["Mathlib.A", "Mathlib.B", "Mathlib.C"])
        self.assertEqual(mathlib_roots(imports, graph, ["Foundation.Unused"]), ["Mathlib"])

        full = mathlib_roots(imports, graph, [LIBRARY, EXAMPLES])
        self.assertEqual(full, [*roots, "Mathlib.D", "Mathlib.E"])
        calls = []
        fetch_mathlib_cache(lambda *cmd: calls.append(cmd), full)
        self.assertEqual(calls[-1][-len(full) - 1:], ("get", *full))
        fetch_mathlib_cache(lambda *args: self.fail("unrestricted cache download"), [])

    def test_import_boundaries(self):
        for source, dependency, reason in [
            ("Foundation.Bits", "Foundation.Probability.Bits", "outside Foundation.Bits"),
            ("Foundation.Logic.A", "Foundation.Probability.B", "outside Foundation.Logic"),
            ("Foundation.Probability.A", "Foundation.Crypto.B", "outside Foundation.Probability"),
            ("Foundation.Crypto.Proof", "Foundation.Crypto.Model", "syntax imports semantics"),
            ("Foundation.Crypto.Backend", "Foundation.Hash.B", "outside Foundation.Crypto"),
            ("Foundation.Crypto.Diagram", "Foundation.Crypto.Bounds", "syntax imports semantics"),
            ("Foundation.Crypto.Core.A", "Foundation.Crypto.Proof", "outside Foundation.Crypto.Core"),
            ("Foundation.Crypto.Semantics.A", "Foundation.Crypto.Model", "outside Foundation.Crypto.Semantics"),
            ("Foundation.Crypto.Backend", "Foundation.Symmetric", "outside Foundation.Crypto"),
            ("Foundation.Notions.PKE", "Foundation.Symmetric.B", "outside Foundation.Notions"),
            ("Foundation.Crypto.Semantics.A", "Foundation.Machine.B", "outside Foundation.Crypto.Semantics"),
            ("Foundation.Crypto.Semantics.A", "Foundation.Oracle.B", "outside Foundation.Crypto.Semantics"),
            ("Foundation.Machine.A", "Foundation.Oracle.B", "outside Foundation.Machine"),
            ("Foundation.Oracle.A", "Foundation.Symmetric.B", "outside Foundation.Oracle"),
            ("Foundation.Hash.A", "Foundation.Symmetric.B", "outside Foundation.Hash"),
            ("Foundation.A", "Foundation.Hash.B", "Default import"),
            ("Foundation.A", "Foundation.Machine.B", "Default import"),
            ("Foundation.A", "Foundation.Oracle.B", "Default import"),
            ("Foundation.Probability", "Foundation.Probability.Measurable", "Default import"),
            ("Foundation.ExamplesExtra", "Foundation.Examples.Test", "imports examples"),
        ]:
            with self.subTest(edge=(source, dependency)):
                graph = {"Foundation": [], source: [dependency], dependency: [],
                         LIBRARY: ["Foundation"], EXAMPLES: []}
                graph["Foundation" if reason == "Default import" else LIBRARY].append(source)
                with self.assertRaisesRegex(ValueError, reason) as result:
                    check(graph, [LIBRARY, EXAMPLES], graph)
                self.assertIn(f"{source} -> {dependency}", str(result.exception))

    def test_duplicate_import_below_root(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            (root / "Foundation").mkdir()
            (root / "Foundation.lean").write_text("module\n\npublic import Foundation.A\n")
            (root / "Foundation/A.lean").write_text(
                "module\n\nmeta import Lean\npublic meta import Lean\n")
            with self.assertRaisesRegex(ValueError, "Duplicate imports in Foundation.A"):
                read_imports(sources(root))

    def test_module_results(self):
        valid = info("Foundation.A 5 2 1")
        self.assertFalse(analyse_modules(["Foundation.A"], valid, 0)["errors"])
        for data in ("", valid + "\n" + valid, info("Foundation.B 5 2 1"),
                     info("Foundation.A 5 6 1"), info("Foundation.A 5 2")):
            self.assertTrue(analyse_modules(["Foundation.A"], data, 0)["errors"])
        self.assertTrue(analyse_modules(["Foundation.A"], valid, 1)["errors"])

    def test_module_dependencies(self):
        # No #print target is registered for either of these temporary modules.
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            (root / "Foundation").mkdir()
            # Elan in a clean CI runner has no default outside the checkout.
            (root / "lean-toolchain").write_bytes((ROOT / "lean-toolchain").read_bytes())
            env = dict(os.environ, LEAN_PATH=d)
            for name, source in (
                ("Clean", "private theorem clean : True := True.intro"),
                ("Bad", "private axiom forbidden : True\n"
                        "private theorem hidden : True := forbidden\n"
                        "private theorem computed : 1 + 1 = 2 := by native_decide"),
            ):
                module = f"Foundation.{name}"
                path = Path("Foundation") / f"{name}.lean"
                (root / path).write_text("module\n\n" + source + "\n", encoding="utf-8")
                subprocess.run(["lean", "-o", path.with_suffix(".olean"), path],
                               cwd=root, env=env, check=True)
                result = subprocess.run(["lean", "--json", "--stdin"], cwd=root, env=env,
                                        input=module_probe([module]), text=True, capture_output=True)
                report = analyse_modules([module], result.stdout, result.returncode)
                if name == "Clean":
                    self.assertFalse(report["errors"], report)
                    self.assertGreaterEqual(report["declarations"], 1)
                else:
                    self.assertNotEqual(result.returncode, 0)
                    self.assertTrue(any("hidden" in e and "forbidden" in e
                                        for e in report["errors"]), report)
                    self.assertTrue(any("computed" in e and "native_decide" in e
                                        for e in report["errors"]), report)


if __name__ == "__main__":
    unittest.main(verbosity=2)
