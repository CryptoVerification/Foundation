"""Positive and deliberately failing fixtures, never added to the library."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from audit_axioms import (ROOT, analyse, analyse_modules, check_file, check_probe,
                          cross_duplicates, module_probe, read_manifest)
from check_public_imports import check
from verify import check_version


def info(text):
    return json.dumps({"severity": "information", "data": text})


class AuditTests(unittest.TestCase):
    def lean(self, source):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "Probe.lean"
            path.write_text(source + "\n#print axioms probe\n", encoding="utf-8")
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

    def test_direct_queries_only(self):
        header = "import Foundation.A\n-- sorry inside a comment\n"
        query = "#print axioms probe\n"
        self.assertFalse(check_probe(header + query, ["probe"]))
        for extra in ("theorem probe : True := True.intro", "axiom probe : False",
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

    def test_public_coverage(self):
        graph = {"Foundation": ["Foundation.A"], "Foundation.A": ["Foundation.B"],
                 "Foundation.B": [], "Foundation.C": []}
        with self.assertRaisesRegex(ValueError, "Foundation.C"):
            check(graph, [])
        with self.assertRaisesRegex(ValueError, "Missing local module"):
            check(graph, ["Foundation.D"])
        self.assertEqual(check(graph, ["Foundation.C"])["covered"], 3)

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
                (root / path).write_text(source + "\n", encoding="utf-8")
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
