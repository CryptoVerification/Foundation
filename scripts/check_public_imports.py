#!/usr/bin/env python3
"""Check the public import surface and layer boundaries using Lean's parser."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import sys
import tomllib

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = "Foundation.All"
EXAMPLES = "Foundation.Examples"
# Lean accepts apostrophes, question marks and exclamation marks after the first letter.
IDENTIFIER = r"[^\W\d][\w'?!]*"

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
SEMANTICS = (*NOTIONS, "Foundation.Crypto.Semantics")
MACHINE = (*SEMANTICS, "Foundation.Machine")
ORACLE = (*MACHINE, "Foundation.Oracle")
# Only the interpretation and application layers may use both execution models.
MODELS = (*NOTIONS, "Foundation.Crypto", "Foundation.Machine", "Foundation.Oracle")
LAYERS = {
    "Foundation.Logic": ("Foundation.Logic",),
    "Foundation.Bits": ("Foundation.Bits",),
    "Foundation.Probability": ("Foundation.Bits", "Foundation.Logic", "Foundation.Probability"),
    "Foundation.ThirdParty": ("Foundation.ThirdParty",),
    "Foundation.Crypto.Core": CORE,
    "Foundation.Notions": NOTIONS,
    "Foundation.Assumptions": NOTIONS,
    "Foundation.Crypto.Semantics": SEMANTICS,
    "Foundation.Machine": MACHINE,
    "Foundation.Oracle": ORACLE,
    "Foundation.Crypto": MODELS,
    "Foundation.CHK": (*SEMANTICS, "Foundation.CHK", "Foundation.Crypto.Bounds",
                       "Foundation.Machine.DeriveEncodable"),
    "Foundation.ElGamal": (*MODELS, "Foundation.ElGamal"),
    "Foundation.FiatShamir": (*SEMANTICS, "Foundation.Crypto.Logic.Polygraph",
                              "Foundation.Oracle.RandomOracle", "Foundation.FiatShamir"),
    "Foundation.QROM": (*BASIC, "Foundation.FiatShamir.Expectation",
                        "Foundation.Crypto.Semantics.Probability.FiniteFunction", "Foundation.QROM"),
    "Foundation.Isogeny": (*SEMANTICS, "Foundation.FiatShamir", "Foundation.QROM",
                           "Foundation.SQIsign.Protocol", "Foundation.SQIsign.Game",
                           "Foundation.SQIsign.Curve", "Foundation.SQIsign.Bounds",
                           "Foundation.SQIsign.Security", "Foundation.SQIsign.QuantumSecurity",
                           "Foundation.Isogeny"),
    "Foundation.SQIsign": (*SEMANTICS, "Foundation.FiatShamir", "Foundation.CHK.PPT.Time",
                           "Foundation.CHK.PPT.Wiring", "Foundation.QROM", "Foundation.SQIsign"),
    "Foundation.Hash": (*MODELS, "Foundation.Hash"),
    "Foundation.Symmetric": (*MODELS, "Foundation.Hash", "Foundation.Symmetric"),
    "Foundation.UC": (*BASIC, "Foundation.Crypto.Semantics.Asymptotic",
                      "Foundation.CHK.PPT.Time", "Foundation.UC"),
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
    "Foundation.Machine": ("Foundation.Machine",),
    "Foundation.Oracle": ("Foundation.Oracle",),
    "Foundation.Symmetric": ("Foundation.Symmetric",),
    "Foundation.Hash.Native": ("Foundation.Hash.Native",),
    "Foundation.Machine.Binary": ("Foundation.Machine.Binary",),
    "Foundation.Machine.Native": ("Foundation.Machine.Native",),
    "Foundation.Oracle.OneUse": ("Foundation.Oracle.OneUse",),
    "Foundation.Symmetric.EncryptThenMAC": ("Foundation.Symmetric.EncryptThenMAC",),
    "Foundation.Symmetric.OneTimePad": ("Foundation.Symmetric.OneTimePad",),
    "Foundation.Symmetric.PRFCounter": ("Foundation.Symmetric.PRFCounter",),
    "Foundation.Symmetric.PRG": ("Foundation.Symmetric.PRG",),
    "Foundation.Symmetric.RandomFunctionMAC": ("Foundation.Symmetric.RandomFunctionMAC",),
    "Foundation.Symmetric.SecretPrefixMAC": ("Foundation.Symmetric.SecretPrefixMAC",),
    "Foundation.CHK": ("Foundation.CHK",),
    "Foundation.CHK.PPT": ("Foundation.CHK.PPT",),
    "Foundation.ElGamal": ("Foundation.ElGamal",),
    "Foundation.FiatShamir": ("Foundation.FiatShamir",),
    "Foundation.QROM": ("Foundation.QROM",),
    "Foundation.SQIsign": ("Foundation.SQIsign",),
    "Foundation.Isogeny": ("Foundation.Isogeny",),
    "Foundation.Hash": ("Foundation.Hash",),
    "Foundation.UC": ("Foundation.UC",),
    "Foundation.UC.PPT": ("Foundation.UC.PPT",),
    "Foundation.UC.Shared": ("Foundation.UC.Shared",),
    "Foundation.UC.Activation": ("Foundation.UC.Activation",),
}

OPTIONAL = (
    "Foundation.Machine", "Foundation.Oracle", "Foundation.ElGamal", "Foundation.Hash",
    "Foundation.Symmetric", "Foundation.CHK", "Foundation.Assumptions", "Foundation.Notions",
    "Foundation.QROM", "Foundation.SQIsign", "Foundation.Isogeny",
    "Foundation.FiatShamir", "Foundation.UC", "Foundation.Probability.Measurable", LIBRARY,
)


def test_targets(path=ROOT / "lakefile.toml"):
    """Keep Lake, the import checks and the full lint run on the same library roots."""
    config = tomllib.loads(path.read_text(encoding="utf-8"))
    driver = config.get("testDriver")
    libs = [lib for lib in config.get("lean_lib", []) if lib.get("name") == driver]
    if not driver or len(libs) != 1:
        raise ValueError("Expected one Lean library as the Lake test driver")
    targets = libs[0].get("roots")
    if not isinstance(targets, list) or not targets or any(
            not isinstance(t, str) or not re.fullmatch(rf"Foundation(\.{IDENTIFIER})+", t)
            for t in targets):
        raise ValueError("Invalid test roots")
    if len(set(targets)) != len(targets):
        raise ValueError("Duplicate test root")
    return targets


def sources(root=ROOT):
    """Map one file to one module name before using the names in Lean audit commands."""
    files = {"Foundation": root / "Foundation.lean"}
    for path in sorted((root / "Foundation").rglob("*.lean")):
        parts = path.relative_to(root).with_suffix("").parts
        if any(not re.fullmatch(IDENTIFIER, part) for part in parts):
            raise ValueError(f"Invalid local module path: {path}")
        files[".".join(parts)] = path
    return files


def read_imports(files):
    inputs = "".join(f"{p}\n" for p in files.values())
    proc = subprocess.run(["lean", "-DwarningAsError=true", "--run", "scripts/lean_imports.lean"],
                          input=inputs, text=True, capture_output=True, cwd=ROOT)
    if proc.returncode or proc.stderr:
        raise ValueError(proc.stdout[-1200:] + proc.stderr)
    lines = proc.stdout.splitlines()
    if len(lines) != len(files):
        raise ValueError("Incomplete module header output")
    graph, exports = {}, {}
    for mod, line in zip(files, lines):
        deps = json.loads(line)
        if not isinstance(deps, list) or not all(
                isinstance(d, list) and len(d) == 2 and isinstance(d[0], str)
                and d[1] in ("public", "private", "meta") for d in deps):
            raise ValueError(f"Invalid import data for {mod}")
        # A program used in a proof and a #guard can need both import and meta import.
        # Both are dependencies, but a meta import alone cannot re-export a program.
        kinds = Counter((name, kind == "meta") for name, kind in deps)
        repeated = [name for (name, _), count in kinds.items() if count > 1]
        if repeated:
            raise ValueError(f"Duplicate imports in {mod}: {repeated}")
        graph[mod] = list(dict.fromkeys(name for name, _ in deps))
        exports[mod] = [name for name, kind in deps if kind == "public"]
    return graph, exports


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
                raise ValueError(f"Default import includes an optional module: {edge}")


def check(graph, targets, exports):
    for root in (LIBRARY, EXAMPLES):
        if root not in targets:
            raise ValueError(f"Missing build target {root}")
    default = reachable(graph, ["Foundation"])
    public = reachable(exports, [LIBRARY])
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
            absent = sorted(group - reachable(exports, [root]))
            if absent:
                raise ValueError(f"Missing from {root}: {absent}")
    # Count the root file just as Lake and the declaration audit do.
    return {"default_modules": len(default), "public_modules": len(public),
            "example_modules": len(examples - public), "test_targets": targets,
            "covered": len(graph)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib-for", nargs="+", metavar="MODULE",
                        help="Also list the mathlib cache roots for these local modules.")
    parser.add_argument("--sources-for", nargs="+", metavar="MODULE",
                        help="Also list local source paths, including non-public dependencies.")
    args = parser.parse_args()
    try:
        files = sources()
        imports, exports = read_imports(files)
        graph = local_graph(imports)
        report = check(graph, test_targets(), local_graph(exports))
        if args.mathlib_for:
            report["mathlib_roots"] = mathlib_roots(imports, graph, args.mathlib_for)
        if args.sources_for:
            report["local_sources"] = sorted(str(files[m].relative_to(ROOT))
                                            for m in reachable(graph, args.sources_for))
        print(json.dumps(report, indent=2))
    except ValueError as error:
        sys.exit(str(error))
