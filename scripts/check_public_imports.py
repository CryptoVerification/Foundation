#!/usr/bin/env python3
"""Check the public import surface and layer boundaries using Lean's parser."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = "Foundation.All"
EXAMPLES = "Foundation.Examples"

# These modules can compile a proof without any interpretation of security.
SYNTAX = {
    "Foundation.Crypto.Code", "Foundation.Crypto.Language", "Foundation.Crypto.Plan",
    "Foundation.Crypto.PlanCategory", "Foundation.Crypto.Proof", "Foundation.Crypto.Compile",
    "Foundation.Crypto.Normalize", "Foundation.Crypto.Diagram", "Foundation.Crypto.Terminal.Rules",
}


# A module may depend on its own layer and the foundations named below.
# Listing allowed dependencies also rules out a detour through an umbrella import.
BASIC = ("Foundation.Bits", "Foundation.Logic", "Foundation.Probability", "Foundation.ThirdParty")
CORE = (*BASIC, "Foundation.Crypto.Core")
NOTIONS = (*CORE, "Foundation.Notions", "Foundation.Assumptions")
LAYERS = {
    "Foundation.Logic": ("Foundation.Logic",),
    "Foundation.Bits": ("Foundation.Bits",),
    "Foundation.Probability": ("Foundation.Bits", "Foundation.Logic", "Foundation.Probability"),
    "Foundation.ThirdParty": ("Foundation.ThirdParty",),
    "Foundation.Crypto.Core": CORE,
    "Foundation.Notions": NOTIONS,
    "Foundation.Assumptions": NOTIONS,
    "Foundation.Crypto.Semantics": (*NOTIONS, "Foundation.Crypto.Semantics"),
    "Foundation.Crypto": (*NOTIONS, "Foundation.Crypto"),
}

# Each subject must be usable on its own, even when All reaches some of its
# modules indirectly through a different application.
SUBJECTS = {
    "Foundation.Assumptions": ("Foundation.Assumptions",),
    "Foundation.Notions": ("Foundation.Notions",),
    "Foundation.Resources": ("Foundation.Crypto.Semantics.Resource",),
    "Foundation.Backends": ("Foundation.Crypto.Logic.General", "Foundation.Crypto.Meta.General"),
    "Foundation.Polygraph": ("Foundation.Logic.Polygraph",),
    "Foundation.Games": ("Foundation.Crypto.Logic.Polygraph", "Foundation.Crypto.Meta.Polygraph",
                         "Foundation.Crypto.Semantics.Probability"),
    "Foundation.Machine": ("Foundation.Crypto.Semantics.Machine",),
    "Foundation.Oracle": ("Foundation.Crypto.Semantics.Oracle",),
    "Foundation.Symmetric": ("Foundation.Constructions.Symmetric",),
    "Foundation.ElGamal": ("Foundation.Constructions.ElGamal",),
    "Foundation.Hash": ("Foundation.Constructions.Hash",),
}

OPTIONAL = (
    "Foundation.Crypto.Semantics.Machine", "Foundation.Crypto.Semantics.Oracle",
    "Foundation.Constructions", "Foundation.Assumptions", "Foundation.Notions", LIBRARY,
)


def additional_targets():
    targets = [line.strip() for line in (ROOT / "docs/additional-build-targets.txt").read_text().splitlines()
               if line.strip() and not line.startswith("#")]
    if any(not re.fullmatch(r"Foundation(\.[a-zA-Z_][a-zA-Z_0-9]*)+", t) for t in targets):
        raise ValueError("Invalid additional target")
    if len(set(targets)) != len(targets):
        raise ValueError("Duplicate additional target")
    return targets


def read_imports():
    sources = [ROOT / "Foundation.lean"] + sorted((ROOT / "Foundation").rglob("*.lean"))
    inputs = "".join(f"{p.relative_to(ROOT)}\n" for p in sources)
    proc = subprocess.run(["lean", "-DwarningAsError=true", "--run", "scripts/lean_imports.lean"],
                          input=inputs, text=True, capture_output=True, cwd=ROOT)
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
        graph[mod] = deps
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


def within(name, prefix):
    return name == prefix or name.startswith(prefix + ".")


def local_graph(imports):
    return {m: [d for d in deps if within(d, "Foundation")] for m, deps in imports.items()}


def mathlib_roots(imports, graph, targets):
    """The mathlib cache follows external imports, but not intermediate local modules."""
    local = reachable(graph, targets)
    return sorted({dep for m in local for dep in imports[m] if within(dep, "Mathlib")})


def check_layers(graph, default):
    """Report the exact importing file when a dependency crosses a boundary."""
    for module, deps in graph.items():
        repeated = [n for n, count in Counter(deps).items() if count > 1]
        if repeated:
            raise ValueError(f"Duplicate imports in {module}: {repeated}")
        for dep in deps:
            edge = f"{module} -> {dep}"
            if not within(module, EXAMPLES) and within(dep, EXAMPLES):
                raise ValueError(f"Library imports examples: {edge}")
            if module in SYNTAX and dep not in SYNTAX and not within(dep, "Foundation.Logic"):
                raise ValueError(f"Proof syntax imports semantics: {edge}")
            for layer, allowed in LAYERS.items():
                if within(module, layer) and not any(within(dep, p) for p in allowed):
                    raise ValueError(f"Dependency outside {layer} layer: {edge}")
            if module in default and any(within(dep, p) for p in OPTIONAL):
                raise ValueError(f"Default import includes a concrete backend or scheme: {edge}")


def check(graph, targets):
    for root in (LIBRARY, EXAMPLES):
        if root not in targets:
            raise ValueError(f"Missing build target {root}")
    default = reachable(graph, ["Foundation"])
    public = reachable(graph, [LIBRARY])
    examples = reachable(graph, [EXAMPLES])
    reachable(graph, targets)
    check_layers(graph, default)
    if "Foundation" not in public:
        raise ValueError(f"{LIBRARY} must include Foundation")
    # Importing a library module only from a test must not hide an omission.
    missing = sorted(n for n in graph if n not in (examples if within(n, EXAMPLES) else public))
    if missing:
        raise ValueError(f"Missing from {LIBRARY} or {EXAMPLES}: {missing}")
    for root, subjects in SUBJECTS.items():
        group = {m for m in graph if any(within(m, subject) for subject in subjects)}
        if group:
            absent = sorted(group - reachable(graph, [root]))
            if absent:
                raise ValueError(f"Missing from {root}: {absent}")
    return {"default_modules": len(default) - 1, "public_modules": len(public) - 1,
            "example_modules": len(examples - public), "additional_targets": targets,
            "covered": len(graph) - 1}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib-for", nargs="+", metavar="MODULE",
                        help="Also list the mathlib cache roots for these local modules.")
    args = parser.parse_args()
    try:
        imports = read_imports()
        graph = local_graph(imports)
        report = check(graph, additional_targets())
        if args.mathlib_for:
            report["mathlib_roots"] = mathlib_roots(imports, graph, args.mathlib_for)
        print(json.dumps(report, indent=2))
    except ValueError as error:
        sys.exit(str(error))
