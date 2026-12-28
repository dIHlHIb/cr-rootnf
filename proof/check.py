"""Check the Lean model and the tables and certificates it uses, one file at a time."""
from pathlib import Path
import argparse
import os
import subprocess
import sys
import tempfile

parser = argparse.ArgumentParser()
parser.add_argument("--lean", default="lean")
parser.add_argument("--compare", action="store_true", help="also compare against the C routine")
args = parser.parse_args()
base = Path(__file__).resolve().parent
lean = str(Path(args.lean).resolve()) if os.sep in args.lean else args.lean
modules = "PowerInterval LargeDegree".split() + [
    "Root/" + name for name in
    ("Spec Float Tables Model Cuts Cast Side Decide Exact ExactWord Claim Guard Slow Near Main "
     "Candidates Coverage Reduction Residual Estimates").split()]
for name in ("make_tables.py", "candidates.py"):
    subprocess.run([sys.executable, "-B", base / name, "--check"], check=True)
work = Path(tempfile.mkdtemp(prefix=".lean-", dir=base))
(work / "Root").mkdir()
env = dict(os.environ, LEAN_PATH=str(work), LEAN_NUM_THREADS="1")
try:
    for m in modules:
        print(m, flush=True)
        run = subprocess.run([lean, "-j1", "-o", work / (m + ".olean"), m + ".lean"],
                             env=env, cwd=base, stdout=subprocess.PIPE, text=True)
        print(run.stdout, end="", flush=True)
        run.check_returncode()
        if "sorry" in run.stdout:
            sys.exit("incomplete proof")
        if m in ("Root/Coverage", "Root/Estimates"):
            name = m.split("/")[1].lower()
            expected = (f"'Root.crRootnf_of_{name}' depends on axioms: "
                        "[propext, Classical.choice, Quot.sound]")
            if expected not in run.stdout:
                sys.exit("check the axiom report")
    if args.compare:
        subprocess.run([sys.executable, "-B", "tests/model_check.py", lean, "-j1",
                        "--run", "proof/Compare.lean"], env=env, cwd=base.parent, check=True)
finally:
    for m in modules:
        (work / (m + ".olean")).unlink(missing_ok=True)
    (work / "Root").rmdir()
    work.rmdir()
