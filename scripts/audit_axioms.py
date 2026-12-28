#!/usr/bin/env python3
"""Check the exact names and transitive axiom sets reported by Lean 4.

The manifest is independent of the checked Lean files. Neither a failed Lean
command nor an incomplete or unrecognised output can certify the targets.
"""
from __future__ import annotations

import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import sys

from check_public_imports import IDENTIFIER, sources

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = frozenset({"propext", "Classical.choice", "Quot.sound"})
MANIFEST = ROOT / "docs/axiom-audit-targets.txt"
NAME = rf"{IDENTIFIER}(?:\.{IDENTIFIER})*"
RECORD = re.compile(
    rf"'(?P<name>{NAME})' (?:does not depend on any axioms|"
    r"depends on axioms:\s*\[(?P<axioms>[^\[\]]+)\])"
)


def compare(expected: list[str], actual: list[str], label: str) -> list[str]:
    issues = []
    for name, count in sorted(Counter(actual).items()):
        if count > 1:
            issues.append(f"{label} duplicate {name} ({count})")
    for name in sorted(set(expected) - set(actual)):
        issues.append(f"{label} missing {name}")
    for name in sorted(set(actual) - set(expected)):
        issues.append(f"{label} unexpected {name}")
    return issues


def cross_duplicates(groups, label):
    """Keep one owner per target, even if suites import the same module."""
    owners = {}
    for path, names in groups.items():
        for name in names:
            owners.setdefault(name, set()).add(path)
    return [f"{label} duplicate {name} in {', '.join(sorted(paths))}"
            for name, paths in sorted(owners.items()) if len(paths) > 1]


def check_probe(source: str, expected: list[str]) -> list[str]:
    """A module header, imports and direct queries of library declarations.

    This deliberately tiny format permits blank lines and whole-line Lean
    comments. In particular the probe cannot introduce a local declaration
    under the name of a missing theorem, or print an invented diagnostic.
    Lean itself still checks the file and reports the transitive dependencies.
    """
    errors = []
    imports, queries = [], []
    header = False
    for number, line in enumerate(source.splitlines(), 1):
        line = line.strip()
        if not line or line.startswith("--"):
            continue
        if not header and line == "module":
            header = True
        elif header and not queries and re.fullmatch(rf"import Foundation(?:\.{NAME})?", line):
            imports.append(line)
        elif imports and (match := re.fullmatch(rf"#print axioms ({NAME})", line)):
            queries.append(match[1])
        else:
            errors.append(f"Unexpected audit command on line {number}: {line!r}")
    if not header:
        errors.append("Missing module header")
    if not imports:
        errors.append("No Foundation imports")
    errors.extend(compare(expected, queries, "probe"))
    return errors


def read_manifest(path: Path) -> dict[str, list[str]]:
    groups: dict[str, list[str]] = {}
    target = None
    for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        if line.startswith("[") and line.endswith("]"):
            target = line[1:-1]
            if not re.fullmatch(r"docs/[A-Za-z0-9_-]+-axioms\.lean", target) or target in groups:
                raise ValueError(f"{path}:{number} invalid or duplicate audit file {target}")
            groups[target] = []
        elif target and re.fullmatch(NAME, line):
            groups[target].append(line)
        else:
            raise ValueError(f"{path}:{number} invalid manifest entry {line!r}")
    if not groups or any(not names for names in groups.values()):
        raise ValueError("Empty audit manifest or group")
    return groups


def diagnostics(stdout: str, status: int, errors: list[str]):
    if status != 0:
        errors.append(f"Lean exited with status {status}")
    for number, line in enumerate(stdout.splitlines(), 1):
        try:
            msg = json.loads(line)
        except json.JSONDecodeError:
            errors.append(f"Invalid JSON on line {number}")
            continue
        if not isinstance(msg, dict) or not isinstance(msg.get("data"), str):
            errors.append(f"Invalid Lean diagnostic on line {number}")
            continue
        if msg.get("severity") != "information":
            errors.append(f"Lean {msg.get('severity')} on line {number}: {msg['data']}")
            continue
        yield number, msg["data"].strip()


def analyse(expected: list[str], stdout: str, status: int) -> dict:
    errors = []
    seen = []
    deps = {}
    for number, text in diagnostics(stdout, status, errors):
        record = RECORD.fullmatch(text)
        if not record:
            errors.append(f"Unrecognised message on line {number}: {text}")
            continue
        name = record["name"]
        seen.append(name)
        axioms = [] if record["axioms"] is None else [
            item.strip() for item in record["axioms"].split(",")
        ]
        deps[name] = axioms
        for axiom in sorted(set(axioms) - ALLOWED):
            errors.append(f"{name} uses unapproved axiom {axiom!r}")
    if not expected:
        errors.append("No expected targets")
    errors.extend(compare(expected, expected, "manifest"))
    errors.extend(compare(expected, seen, "output"))
    return {"exit_code": status, "expected": len(expected), "reported": len(seen),
            "unique": len(deps), "errors": errors, "axioms": deps}


def module_probe(modules: list[str]) -> str:
    """Visit every local declaration, including private lemmas and generated helpers."""
    # Public imports do not load private proofs in transitive dependencies.
    imports = "".join(f"import all {name}\n" for name in modules)
    allowed = ", ".join("`" + name for name in sorted(ALLOWED))
    return "module\n\nimport Lean\n" + imports + "\nopen Lean\n" + """
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [ALLOWED_AXIOMS]
  for mod in env.header.modules, data in env.header.moduleData do
    if (`Foundation).isPrefixOf mod.module then
      let mut theorems : Nat := 0
      let mut free : Nat := 0
      for decl in data.constNames do
        let axioms ← collectAxioms decl
        let bad := axioms.filter fun ax => !allowed.contains ax
        unless bad.isEmpty do
          logError m!"{mod.module}: {decl} uses unapproved axioms {bad}"
        if axioms.isEmpty then free := free + 1
        if let some (.thmInfo _) := env.find? decl then theorems := theorems + 1
      logInfo m!"{mod.module} {data.constNames.size} {theorems} {free}"
""".replace("ALLOWED_AXIOMS", allowed)


def analyse_modules(expected: list[str], stdout: str, status: int) -> dict:
    errors = []
    seen = []
    counts = {}
    for number, text in diagnostics(stdout, status, errors):
        match = re.fullmatch(rf"({NAME}) ([0-9]+) ([0-9]+) ([0-9]+)", text)
        if not match:
            errors.append(f"Unrecognised module result on line {number}: {text}")
            continue
        name = match[1]
        seen.append(name)
        total, theorems, free = map(int, match.groups()[1:])
        if max(theorems, free) > total:
            errors.append(f"Inconsistent declaration counts for {name}")
        counts[name] = {"declarations": total, "theorems": theorems, "axiom_free": free}
    if not expected:
        errors.append("No expected modules")
    errors.extend(compare(expected, seen, "module"))
    return {"exit_code": status, "errors": errors, "counts": counts,
            "declarations": sum(c["declarations"] for c in counts.values())}


def check_file(path: Path, names: list[str], logs: Path, *, in_lake: bool = True,
               parser=analyse) -> dict:
    command = (["lake", "env"] if in_lake else []) + ["lean", "--json", str(path)]
    result = subprocess.run(command, cwd=ROOT, capture_output=True, text=True, encoding="utf-8")
    logs.mkdir(parents=True, exist_ok=True)
    (logs / (path.stem + ".jsonl")).write_text(result.stdout, encoding="utf-8")
    (logs / (path.stem + ".stderr")).write_text(result.stderr, encoding="utf-8")
    report = parser(names, result.stdout, result.returncode)
    report["command"] = command
    if result.stderr.strip():
        report["errors"].append("Unexpected stderr, see " + path.stem + ".stderr")
    return report


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--logs", type=Path, default=ROOT / ".lake/audit")
    args = parser.parse_args()
    args.logs.mkdir(parents=True, exist_ok=True)
    groups = read_manifest(MANIFEST)
    suites = [str(p.relative_to(ROOT)) for p in (ROOT / "docs").glob("*-axioms.lean")]
    errors = compare(list(groups), suites, "audit files")
    errors.extend(cross_duplicates(groups, "manifest"))
    reports = {}
    for file, names in groups.items():
        if file not in suites:
            continue
        invalid = check_probe((ROOT / file).read_text(encoding="utf-8"), names)
        if invalid:
            errors.extend(f"{file} {message}" for message in invalid)
            continue
        report = check_file(ROOT / file, names, args.logs)
        reports[file] = report
        errors.extend(f"{file} {message}" for message in report["errors"])
        print(f"{file}   {report['unique']} unique   {len(names)} expected   "
              f"{len(report['errors'])} errors", flush=True)
    actual = {file: report["axioms"] for file, report in reports.items()}
    errors.extend(cross_duplicates(actual, "output"))
    unique = len({n for names in actual.values() for n in names})
    print(f"{unique} distinct declarations in {len(reports)} audit files", flush=True)
    probe = args.logs / "all-modules.lean"
    expected = list(sources())
    probe.write_text(module_probe(expected), encoding="utf-8")
    modules = check_file(probe, expected, args.logs, parser=analyse_modules)
    errors.extend(modules["errors"])
    print(f"{modules['declarations']} declarations in {len(modules['counts'])} modules "
          f"including the root, {len(modules['errors'])} errors", flush=True)
    output = {"allowed": sorted(ALLOWED), "unique": unique, "errors": errors,
              "files": reports, "modules": modules}
    (args.logs / "audit.json").write_text(json.dumps(output, ensure_ascii=False, indent=2) + "\n",
                                          encoding="utf-8")
    for message in errors:
        print(message, file=sys.stderr)
    return int(bool(errors))


if __name__ == "__main__":
    sys.exit(main())
