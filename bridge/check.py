#!/usr/bin/env python3
"""Rebuild the Mathlib bridge against a replay of the original Lean graph.

Use only a cache made by your own run of verify_graph.py. Matching hashes
and record_audit.py check consistency; they do not check proof terms.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parent
LEAN_COMMIT = "6caaee842e9495688c1567e78c0e68dbb96942aa"
MATHLIB_FILES = {
    "lean-toolchain": "55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea",
    "lake-manifest.json": "5c6421b650bc87a2427a892a39e5522dc44543ca4ac1bd6e9f08d536c044a752",
    "Mathlib/InformationTheory/Hamming.lean": "d17f015750c83bc119d3d73b44c2ca46b424e1635a9b572f43e400b70c77cfcf",
    "Mathlib/Algebra/BigOperators/Fin.lean": "2f199c1f08a34c3dfb2a7e247ddbfae56197441e3fac4a8817b1eb141189059c",
    "Mathlib/Data/List/OfFn.lean": "7ed0d919af0879458511e8ca33f62bc73952a7c520371467514dc4669fd68d32",
}
STATEMENT = "LeapsInBounds/Statements/CoveringCode.lean"
STATEMENT_SHA = "3e23bab7fea6687dccfa35b49e62abca0a1a7e9f8342f1266294d5c1ca99cb92"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def verify_file(path, digest):
    require(path.is_file() and not path.is_symlink(), f"Missing or linked: {path}")
    with path.open("rb") as handle:
        require(hashlib.file_digest(handle, "sha256").hexdigest() == digest,
                f"SHA-256 mismatch: {path}")


def audit(cache, receipt):
    subprocess.run([sys.executable, "-I", "-B", REPO / "record_audit.py", receipt],
                   check=True)
    records = json.loads(receipt.read_bytes())["checked"]
    expected = {name + ".olean" for name in records}
    require({p.name for p in cache.iterdir()} == expected, "Unexpected replay objects")
    for name, record in records.items():
        verify_file(cache / (name + ".olean"), record["obj"])
    print(f"Matched {len(records)} replay objects to the audited receipt", flush=True)


def compile_module(lean, env, root, name, out, theorem=None):
    src = root / (name + ".lean")
    dest = out / (name + ".olean")
    dest.parent.mkdir(parents=True, exist_ok=True)
    print(f"Checking {name}", flush=True)
    result = subprocess.run([lean, "--trust=0", "-j", "1", "-DwarningAsError=true",
                             f"--root={root}", "-o", dest, src], cwd=out, env=env,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    if theorem is not None:
        pattern = rf"^'{re.escape(theorem)}' depends on axioms: \[([^\]]*)\]$"
        names = re.findall(pattern, result.stdout, re.MULTILINE)
        require(len(names) == 1 and set(map(str.strip, names[0].split(","))) <= ALLOWED,
                f"Missing or unexpected axiom report for {theorem}")


def check(lean, mathlib, leaps, cache, out):
    # Use only the pinned definition file; no tracked upstream file is edited.
    src = leaps / "formal" / STATEMENT
    verify_file(src, STATEMENT_SHA)
    text = src.read_text(encoding="utf-8")
    for old, new in [("module\n", ""), ("public import ", "import "),
                     ("@[expose] public section\n", "")]:
        require(text.count(old) == 1, f"Unexpected module header in {src}")
        text = text.replace(old, new, 1)
    normalized = out / STATEMENT
    normalized.parent.mkdir(parents=True)
    normalized.write_text(text, encoding="utf-8")

    for name, digest in MATHLIB_FILES.items():
        verify_file(mathlib / name, digest)
    deps = json.loads((mathlib / "lake-manifest.json").read_bytes())["packages"]
    paths = [mathlib] + [mathlib / ".lake/packages" / p["name"] for p in deps]
    directories = [out, cache] + [p / ".lake/build/lib/lean" for p in paths]
    env = os.environ.copy()
    env.pop("LEAN_SRC_PATH", None)
    env.pop("LEAN_SYSROOT", None)
    env["LEAN_PATH"] = os.pathsep.join(map(str, directories))
    require(subprocess.check_output([lean, "--githash"], env=env, text=True).strip()
            == LEAN_COMMIT, "Expected the official Lean 4.19.0 binary")
    compile_module(lean, env, out, STATEMENT[:-5], out)
    compile_module(lean, env, HERE, "TypeMatch", out)
    compile_module(lean, env, HERE, "K3FinsetBridge", out, "K3.FinsetBridge.transfer")
    compile_module(lean, env, HERE, "Lower15Mathlib", out, "K3.lower15_mathlib")
    # Also check the actual theorem, not just a copy of its statement.
    (out / "Apply.lean").write_text(
        "import Lower15Mathlib\nimport TypeMatch\n"
        "theorem checkedLower15 : LeapsInBounds.CoveringCode.LowerBound 3 9 4 15 :=\n"
        "  K3.lower15_mathlib\n#print axioms checkedLower15\n", encoding="utf-8")
    compile_module(lean, env, out, "Apply", out, "checkedLower15")
    print("OK: K3.lower15_mathlib has the required covering-code type.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for key in ["lean", "mathlib", "leaps", "cache", "receipt"]:
        p.add_argument(key, type=lambda value: Path(value).resolve(strict=True))
    a = p.parse_args()
    objects = a.cache / "olean"
    audit(objects, a.receipt)
    with tempfile.TemporaryDirectory(prefix="bridge-", dir=a.cache) as tmp:
        check(a.lean, a.mathlib, a.leaps, objects, Path(tmp))


if __name__ == "__main__":
    main()
