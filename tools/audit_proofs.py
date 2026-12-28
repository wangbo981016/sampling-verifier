"""Check transitive axioms of every theorem in the new end-to-end modules."""
import argparse
import json
import re
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
MODULES = ("EndToEnd", "ErrorBudget", "CertifiedAdaptive", "ScheduleBounds")
FOUNDATION = {"propext", "Classical.choice", "Quot.sound"}


def audit():
    names = []
    for module in MODULES:
        source = (ROOT / (module+".lean")).read_text()
        # New files intentionally contain no admissions or declared axioms,
        # including proofs hidden in a native runtime.
        if re.search(r"\b(sorry|admit|axiom|native_decide)\b", source):
            raise RuntimeError(f"forbidden proof construct in {module}")
        names.extend(f"{module}.{n}" for n in re.findall(r"^theorem (\w+)", source, re.M))
    program = "\n".join([*(f"import {m}" for m in MODULES),
                         *(f"#print axioms {n}" for n in names)])+"\n"
    with tempfile.TemporaryDirectory(prefix="sampling-proof-audit-") as folder:
        file = Path(folder)/"Audit.lean"
        file.write_text(program)
        result = subprocess.run(["lake", "env", "lean", str(file)], cwd=ROOT,
                                text=True, capture_output=True, check=True)
    reported = {}
    for line in result.stdout.splitlines():
        match = re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]", line)
        if match:
            name, axioms = match.groups()
            dependencies = sorted(x.strip() for x in axioms.split(",") if x.strip())
            unexpected = set(dependencies)-FOUNDATION
            if unexpected:
                raise RuntimeError(f"unapproved axioms for {name}: {sorted(unexpected)}")
            reported[name] = dependencies
        else:
            match = re.fullmatch(r"'([^']+)' does not depend on any axioms", line)
            if match:
                reported[match.group(1)] = []
    if set(reported) != set(names):
        raise RuntimeError(f"incomplete audit: {set(names)-set(reported)}\n{result.stdout}")
    return {"allowed_foundation": sorted(FOUNDATION),
            "theorems": dict(sorted(reported.items()))}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args()
    report = audit()
    text = json.dumps(report, indent=2)+"\n"
    path = ROOT/"examples/end_to_end/proof-dependencies.json"
    if args.check:
        if path.read_text() != text:
            raise SystemExit("proof dependency report is stale")
    else:
        path.write_text(text)
    print(f"Audited {len(report['theorems'])} Lean theorems, no extra axioms")


if __name__ == "__main__":
    main()
