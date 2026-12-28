"""Check the Lean declarations and inputs used in a single experiment."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SCRIPTS = ROOT / "scripts"
RECORDS = ROOT / ".lake" / "experiments"
if str(SCRIPTS) not in sys.path:
    sys.path.insert(0, str(SCRIPTS))

from audit_axioms import check_file, check_probe


def _check_declarations(module, names, prefix):
    declarations = [prefix + name for name in names]
    queries = "".join(f"#print axioms {name}\n" for name in declarations)
    source = f"module\n\nimport {module}\n\n{queries}"
    errors = check_probe(source, declarations)
    if errors:
        raise ValueError("\n".join(errors))
    build = subprocess.run(
        ["lake", "--wfail", "build", module], cwd=ROOT, text=True,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    if build.returncode:
        raise RuntimeError(build.stdout)
    with tempfile.TemporaryDirectory(prefix="foundation-axioms-") as tmp:
        probe = Path(tmp) / "Probe.lean"
        probe.write_text(source, encoding="utf-8")
        report = check_file(probe, declarations, Path(tmp))
    if report["errors"]:
        raise RuntimeError("\n".join(report["errors"]))
    return {name: sorted(report["axioms"][prefix + name]) for name in names}


def _inputs(module, script, extra):
    """Use the library's Lean parser to include the entire local import closure."""
    output = subprocess.check_output(
        [sys.executable, "scripts/check_public_imports.py", "--sources-for", module],
        cwd=ROOT, text=True,
    )
    paths = {ROOT / path for path in json.loads(output)["local_sources"]}
    vendor = ROOT / "Foundation/ThirdParty/Brouwer"
    if any(path.parent == vendor for path in paths):
        paths.update([vendor / "LICENSE", vendor / "ORIGIN.json"])
    paths.update(ROOT / name for name in ("lakefile.toml", "lean-toolchain", "lake-manifest.json"))
    paths.update(SCRIPTS / name for name in (
        "audit_axioms.py", "check_public_imports.py", "lean_imports.lean",
    ))
    paths.update([Path(script).resolve(), Path(__file__).resolve()])
    paths.update(HERE / name for name in extra)
    return paths


def _digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _prerequisite(script):
    """Regenerate a prerequisite in the build directory, preserving the archived report."""
    output = subprocess.check_output([sys.executable, HERE / script], cwd=ROOT)
    record = json.loads(output)
    if record["targeted_lake_build_passed"] is not True or not record["source_sha256"]:
        raise RuntimeError(f"Prerequisite was not verified: {script}")
    RECORDS.mkdir(parents=True, exist_ok=True)
    path = RECORDS / Path(script).with_suffix(".json").name
    with tempfile.NamedTemporaryFile(dir=RECORDS, delete=False) as tmp:
        tmp.write(output)
    Path(tmp.name).replace(path)
    return {**record["source_sha256"], str(path.relative_to(ROOT)): _digest(path)}


def verify(script, module, names, prefix="", *, extra=(), prerequisites=()):
    """Return the axiom dependencies and reproducible, repository-relative source hashes."""
    sources = {}
    for prior in prerequisites:
        for name, digest in _prerequisite(prior).items():
            if name in sources and sources[name] != digest:
                raise RuntimeError(f"Conflicting prerequisite hashes for {name}")
            sources[name] = digest
    for path in sorted(_inputs(module, script, extra)):
        name = str(path.relative_to(ROOT))
        digest = _digest(path)
        if name in sources and sources[name] != digest:
            raise RuntimeError(f"Prerequisite source changed: {name}")
        sources[name] = digest
    axioms = _check_declarations(module, names, prefix)
    for name, expected in sources.items():
        if _digest(ROOT / name) != expected:
            raise RuntimeError(f"Source changed during verification: {name}")
    return axioms, sources
