#!/usr/bin/env python3
"""Check the Foundation entry point and explicitly built additional targets."""
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]


def additional_targets():
    targets = [line.strip() for line in (ROOT / "docs/additional-build-targets.txt").read_text().splitlines()
               if line.strip() and not line.startswith("#")]
    if any(not re.fullmatch(r"Foundation(\.[a-zA-Z_][a-zA-Z_0-9]*)+", t) for t in targets):
        raise ValueError("Invalid additional target")
    if len(set(targets)) != len(targets):
        raise ValueError("Duplicate additional target")
    return targets


def read_graph():
    sources = [ROOT / "Foundation.lean"] + sorted((ROOT / "Foundation").rglob("*.lean"))
    inputs = "".join(f"{p.relative_to(ROOT)}\n" for p in sources)
    proc = subprocess.run(["lean", "--run", "scripts/lean_imports.lean"], input=inputs,
                          text=True, capture_output=True, cwd=ROOT)
    if proc.returncode or proc.stderr:
        raise ValueError(proc.stdout[-1200:] + proc.stderr)
    lines = proc.stdout.splitlines()
    if len(lines) != len(sources):
        raise ValueError("Incomplete module header output")
    graph = {}
    for path, line in zip(sources, lines):
        mod = ".".join(path.relative_to(ROOT).with_suffix("").parts)
        deps = json.loads(line)
        if not isinstance(deps, list) or not all(isinstance(m, str) for m in deps):
            raise ValueError(f"Invalid import data for {mod}")
        graph[mod] = [m for m in deps if m == "Foundation" or m.startswith("Foundation.")]
    return graph


def reachable(graph, roots):
    todo = list(roots)
    seen = set()
    while todo:
        name = todo.pop()
        if name not in graph:
            raise ValueError(f"Missing local module {name}")
        if name in seen:
            continue
        seen.add(name)
        todo.extend(graph[name])
    return seen


def check(graph, targets):
    public = reachable(graph, ["Foundation"])
    extra = reachable(graph, targets) - public
    missing = sorted(graph.keys() - public - extra)
    duplicates = [n for n, k in Counter(graph["Foundation"]).items() if k > 1]
    if duplicates:
        raise ValueError(f"Duplicate public imports: {duplicates}")
    if missing:
        raise ValueError(f"Neither public nor explicitly built: {missing}")
    return {"public_modules": len(public) - 1, "additional_modules": len(extra),
            "additional_targets": targets, "covered": len(graph) - 1}


if __name__ == "__main__":
    try:
        print(json.dumps(check(read_graph(), additional_targets()), indent=2))
    except ValueError as error:
        sys.exit(str(error))
