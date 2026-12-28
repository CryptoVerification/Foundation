#!/usr/bin/env python3
"""Build the pinned sources, check coverage, and audit the listed declarations."""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

from audit_axioms import MANIFEST, ROOT
from check_public_imports import test_targets

PINS = ("flake.nix", "flake.lock", "lean-toolchain", "lakefile.toml", "lake-manifest.json")
QUICK_TARGETS = ("Foundation.Examples.Start", "Foundation.Examples.Trace")
LAKE_BUILD = ("lake", "--wfail", "build")


def pins():
    return {p: hashlib.sha256((ROOT / p).read_bytes()).hexdigest() for p in PINS}


def targets():
    files = [MANIFEST, ROOT / "README.md", *sorted((ROOT / "docs").glob("*-axioms.lean"))]
    return {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in files}


def readme_examples(markdown):
    """Read each standalone Lean example exactly as a client would copy it."""
    blocks = re.findall(r"^```lean[ \t]*\n(.*?)^```[ \t]*$", markdown, re.MULTILINE | re.DOTALL)
    if not blocks or any(not b.strip() for b in blocks):
        raise ValueError("Expected a nonempty Lean example in README.md")
    return blocks


def verification_table(report):
    """Summarize the steps that actually ran, including a failed last step."""
    rows = ["| Check | Result | Seconds |", "|---|---|---:|"]
    for step in report["commands"]:
        status = {0: "passed", None: "incomplete"}.get(step["exit_code"], "failed")
        rows.append(f'| {step["label"]} | {status} | {step.get("seconds", "—")} |')
    return "\n".join(rows)


def verification_summary(report):
    """Include only completed counts when reporting an interrupted or failed build."""
    lines = [f'### Lean verification ({report["scope"]})',
             f'Lean and mathlib archives — {report["archives"]}  \n'
             f'Foundation build cache — {report["project_cache"]}']
    if coverage := report.get("coverage"):
        lines.append(f'{coverage["covered"]:,} local modules include '
                     f'{coverage["public_modules"]:,} library modules '
                     f'and {coverage["example_modules"]:,} examples. '
                     f'The default import loads {coverage["default_modules"]:,} local modules.')
    if audit := report.get("audit"):
        lines.append(f'Checked axiom dependencies of {audit["declarations"]:,} declarations, '
                     f'including {audit["unique"]:,} individually tracked names.')
    lines.append(verification_table(report))
    return "\n\n".join(lines)


def output(*args):
    return subprocess.check_output(args, text=True, cwd=ROOT).strip()


def package_revisions():
    revisions = {}
    for pkg in json.loads((ROOT / "lake-manifest.json").read_text())["packages"]:
        name = pkg["name"]
        folder = ROOT / ".lake/packages" / name
        head = output("git", "-C", str(folder), "rev-parse", "HEAD")
        if head != pkg["rev"] or output("git", "-C", str(folder), "status", "--porcelain"):
            raise ValueError(f"{name} does not match the clean pinned revision {pkg['rev']}")
        revisions[name] = head
    return revisions


def check_version(tool, version, required):
    # Elan logs the first download and installation before invoking Lean.
    # Require exactly one version banner, including the full release suffix.
    pattern = (r"Lake version \S+ \(Lean version ([^)]+)\)" if tool == "lake"
               else r"Lean \(version ([^,]+), .+\)")
    versions = [match[1] for line in version.splitlines()
                if (match := re.fullmatch(pattern, line.strip()))]
    if versions != [required]:
        raise ValueError(f"Expected Lean {required} in {tool}, got {version.strip()!r}")


def fetch_mathlib_cache(run, roots):
    """Fetch mathlib dependencies reachable from the requested local build."""
    if not roots:
        return  # An unqualified `cache get` downloads all of mathlib.
    if sys.platform == "darwin":
        # The pinned Lean libraries target different macOS versions.
        # Interpret the same cache CLI without linking a native executable.
        run("cache-deps", *LAKE_BUILD, "mathlib/+Cache.Main:deps")
        run("mathlib-cache", "lake", "env", "lean", "-DwarningAsError=true",
            "--run", ".lake/packages/mathlib/Cache/Main.lean", "get", *roots)
    else:
        run("mathlib-cache", "lake", "--wfail", "exe", "cache", "get", *roots)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch-cache", action="store_true",
                        help="Fetch the pinned mathlib binary cache before building.")
    parser.add_argument("--quick", action="store_true",
                        help="Check the import boundaries, getting-started examples and README only.")
    args = parser.parse_args()
    os.chdir(ROOT)
    run_id = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S%fZ")
    scope = "quick" if args.quick else "full"
    logs = ROOT / ".lake" / ("quick" if args.quick else "verification") / run_id
    logs.mkdir(parents=True)
    summary = {"run": run_id, "scope": scope, "result": "incomplete", "commands": [], "pins": pins(),
               "targets": targets(), "project_cache": os.environ.get("FOUNDATION_CACHE", "local"),
               "archives": os.environ.get("LEAN_ARCHIVES", "local")}
    print(f"Writing reports to {logs.relative_to(ROOT)}", flush=True)

    def save():
        report = json.dumps(summary, indent=2) + "\n"
        (logs / "status.json").write_text(report)
        (logs.parent / "status.json").write_text(report)

    def run(label, *args):
        print(f"Running {label}", flush=True)
        started = time.monotonic()
        entry = {"label": label, "command": list(args), "exit_code": None}
        summary["commands"].append(entry)
        save()
        path = logs / (label + ".log")
        reported = 0
        with path.open("w", encoding="utf-8") as log, subprocess.Popen(
            args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            text=True, encoding="utf-8", errors="replace",
        ) as result:
            last = started
            for line in result.stdout:
                log.write(line)
                # Long builds continue with independent modules after a failed one.
                # Surface the first diagnostics while those modules build.
                if line.startswith(("warning: Foundation", "error: Foundation")) and reported < 10:
                    print(line.rstrip()[:500], flush=True)
                    log.flush()
                    reported += 1
                now = time.monotonic()
                if now - last >= 120:
                    print(f"{label} ({now - started:.0f}s) {line.rstrip()[-200:]}", flush=True)
                    log.flush()
                    last = now
        entry.update(exit_code=result.returncode, seconds=round(time.monotonic() - started, 2))
        save()
        print(f'{label} finished in {entry["seconds"]}s', flush=True)
        contents = path.read_text(encoding="utf-8", errors="replace")
        print(contents[-5000:] if result.returncode else contents[-380:], flush=True)
        if result.returncode:
            raise subprocess.CalledProcessError(result.returncode, args)
        if pins() != summary["pins"]:
            raise ValueError(f"Dependency pins changed during {label}")
        if targets() != summary["targets"]:
            raise ValueError(f"Build or audit targets changed during {label}")
        return contents

    save()
    try:
        summary.update(commit=output("git", "rev-parse", "HEAD"),
                       dirty=bool(output("git", "status", "--porcelain")),
                       toolchain=(ROOT / "lean-toolchain").read_text().strip(),
                       threads=os.environ.get("LEAN_NUM_THREADS"))
        shutil.copyfile(MANIFEST, logs / MANIFEST.name)
        shutil.copyfile(ROOT / "lakefile.toml", logs / "lakefile.toml")
        required = summary["toolchain"].split(":v")[-1]
        check_version("lean", run("lean", "lean", "--version"), required)
        check_version("lake", run("lake", "lake", "--version"), required)
        if not args.quick:
            run("negative-tests", sys.executable, "scripts/test_audit.py")
        roots = QUICK_TARGETS if args.quick else test_targets()
        select = ["--mathlib-for", *roots] if args.fetch_cache else []
        coverage = json.loads(run("coverage", sys.executable, "scripts/check_public_imports.py",
                                  *select))
        cache_roots = coverage.pop("mathlib_roots", [])
        summary["coverage"] = coverage
        if args.fetch_cache:
            fetch_mathlib_cache(run, cache_roots)
        check_version("lake-lean", run("lake-lean", "lake", "env", "lean", "--version"), required)
        summary["packages"] = package_revisions()
        if args.quick:
            run("quick", *LAKE_BUILD, *roots)
        else:
            run("build", *LAKE_BUILD)
        for i, source in enumerate(readme_examples((ROOT / "README.md").read_text()), start=1):
            example = logs / f"Readme{i}.lean"
            example.write_text(source, encoding="utf-8")
            run(f"readme-{i}", "lake", "env", "lean", "-DwarningAsError=true", str(example))
        if not args.quick:
            run("test", "lake", "--wfail", "test")
            run("lint", "lake", "--wfail", "lint", *roots)
            run("axioms", sys.executable, "scripts/audit_axioms.py", "--logs", str(logs))
            audit = json.loads((logs / "audit.json").read_text(encoding="utf-8"))
            if len(audit["modules"]["counts"]) != coverage["covered"]:
                raise ValueError("Import coverage and axiom audit disagree on the number of modules")
            summary["audit"] = {"declarations": audit["modules"]["declarations"],
                                "unique": audit["unique"]}
        if package_revisions() != summary["packages"] or output("git", "rev-parse", "HEAD") != summary["commit"]:
            raise ValueError("The checkout changed during verification")
        summary["result"] = "passed"
        print(f"{scope.capitalize()} verification passed. Reports in {logs.relative_to(ROOT)}")
    except (OSError, subprocess.CalledProcessError, ValueError) as error:
        summary.update(result="failed", error=str(error))
        print(error, file=sys.stderr)
        return 1
    finally:
        summary["pins_after"] = pins()
        save()
        if step_summary := os.environ.get("GITHUB_STEP_SUMMARY"):
            with Path(step_summary).open("a", encoding="utf-8") as out:
                print(verification_summary(summary), file=out)
    return 0


if __name__ == "__main__":
    sys.exit(main())
