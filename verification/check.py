from hashlib import sha256
from pathlib import Path
import json
import re
import sys

root = Path(__file__).resolve().parents[1]
lean = root / "Lean"
targets = {"local_criterion": "Criterion", "factor_sharp": "Sharpness",
           "density_region": "Density", "fractional_nash_williams": "Density",
           "fractional_sts_threshold": "Sharpness",
           "finite_sts_upper": "Sharpness",
           "finite_sts_lower": "Sharpness",
           "finite_sts_six": "Sharpness"}
names = set(targets)
allowed = {"propext", "Classical.choice", "Quot.sound"}


def check_sources():
    for ext, digest in {
        "pdf": "e1ed2b94a7e236e820479aafe423c7dfa30f6243571d7dc410a4d95ca5a1a2f2",
        "tex": "3f6754b7e127fb1c299b51b0ed5f677a928c859fc3797e26bd0897f37e8bf690",
    }.items():
        if sha256((root / f"local-fractional-triangles.{ext}").read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Release {ext} changed")
    config = json.loads((lean / "comparator.json").read_text(encoding="utf-8"))
    if (config["challenge_module"] != "Challenge" or config["solution_module"] != "Solution"
            or config["theorem_names"] != ["LocalTriangles." + n for n in targets]
            or config["definition_names"] != [] or set(config["permitted_axioms"]) != allowed):
        raise SystemExit("Unexpected Comparator targets or axiom policy")
    challenge = (lean / "Challenge.lean").read_text(encoding="utf-8")
    setup = (lean / "Local/Setup.lean").read_text(encoding="utf-8")
    if challenge.split("public theorem", 1)[0].strip() != setup.split("\nend\n", 1)[0].strip():
        raise SystemExit("Challenge and proof definitions differ")
    for theorem, module in targets.items():
        proof = (lean / "Local" / f"{module}.lean").read_text(encoding="utf-8")
        pattern = rf"public theorem {theorem}\b.*?:= by"
        matches = re.findall(pattern, challenge, re.S)
        if len(matches) != 1 or matches != re.findall(pattern, proof, re.S):
            raise SystemExit(f"Statement mismatch for {theorem}")
        if matches[0] + "\n  sorry\n" not in challenge:
            raise SystemExit(f"Missing isolated placeholder for {theorem}")
    for path in lean.rglob("*.lean"):
        if any(part.startswith(".") for part in path.relative_to(lean).parts):
            continue
        text = path.read_text(encoding="utf-8")
        found = re.findall(r"\b(?:axiom|admit|native_decide|sorry|sorryAx)\b", text)
        if found != (["sorry"] * len(targets) if path == lean / "Challenge.lean" else []):
            raise SystemExit(f"Unexpected proof placeholder or axiom in {path}")
        if re.search(r"\bimport\s+Challenge\b", text):
            raise SystemExit(f"Challenge import in {path}")
    print("Paper hashes, statements, definitions and source checks passed")


def check_axioms(path):
    text = path.read_text(encoding="utf-8")
    entries = re.findall(r"'LocalTriangles\.(\w+)'\s+depends on axioms:\s*\[([^\]]*)\]", text)
    if len(entries) != len(names) or {name for name, _ in entries} != names:
        raise SystemExit("Missing or duplicate axiom reports")
    for name, axioms in entries:
        extra = {a.strip() for a in axioms.split(",")} - allowed
        if extra:
            raise SystemExit(f"{name} uses unexpected axioms {extra}")
    print(f"All {len(names)} axiom reports passed")


if __name__ == "__main__":
    if len(sys.argv) == 1:
        check_sources()
    else:
        check_axioms(Path(sys.argv[1]))
