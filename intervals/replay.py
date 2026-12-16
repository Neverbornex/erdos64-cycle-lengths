"""Recompile the accompanying source distribution and replay the kernel declarations."""
from pathlib import Path
import hashlib, os, shutil, subprocess, sys, tempfile

ROOT = Path(__file__).resolve().parent
LEAN = sys.argv[1] if len(sys.argv) > 1 else "lean"
MODS = ["HighGirth","FlexibleWindow","Examples","Selector","Simultaneous","Tunable","IntervalLower","FamilyReduction","Controls","NormAudit","ModTwo","WordAudit","Generators","Basic","Frame","Residues","Boxes","Scalars","BoxesBound","OrderBound","Moves","Closure","FrameGraph","Circuits","DirectFamily","Leading","Checks"]
CHECKS = ["Statements","WordCheck","DirectReplay"]
sys.stdout.reconfigure(encoding="utf-8", errors="replace", line_buffering=True)

def run(work, *args):
    print("+ lean", *args)
    env = dict(os.environ, LEAN_PATH=str(work))
    cp = subprocess.run([LEAN, *args], cwd=work, env=env, stdout=subprocess.PIPE,
                        stderr=subprocess.STDOUT)
    out = cp.stdout.decode("utf-8", "replace").replace("\r\n", "\n")
    print(out, end="" if out.endswith("\n") else "\n")
    if cp.returncode != 0 or any(x in out.lower() for x in ("panic", "sorryax", "error:", "warning:")):
        raise SystemExit(f"Lean failed or emitted a forbidden diagnostic, exit {cp.returncode}")
    return out

with tempfile.TemporaryDirectory(prefix="direct-") as tmp:
    work = Path(tmp)
    hashes = {}
    for line in (ROOT/"SHA256SUMS.txt").read_text(encoding="utf-8").splitlines():
        digest, file = line.split("  ",1)
        if Path(file).name != file or hashlib.sha256((ROOT/file).read_bytes()).hexdigest()!=digest:
            raise SystemExit(f"Hash mismatch {file}")
        hashes[file]=digest
    for file in ["lean-toolchain", *[m+".lean" for m in MODS+CHECKS]]:
        if file not in hashes:
            raise SystemExit(f"Untracked source {file}")
        shutil.copyfile(ROOT/file, work/file)
    print(f"Verified {len(hashes)} hashes. Rebuilding from sources in a new directory.")
    if "version 4.19.0," not in run(work,"--version"):
        raise SystemExit("Requires Lean 4.19.0")
    if "6caaee842e9495688c1567e78c0e68dbb96942aa" not in run(work,"--githash"):
        raise SystemExit("Unexpected Lean commit")
    flags = ["-j4", "-DwarningAsError=true"]
    for m in MODS:
        run(work,*flags,"-o",m+".olean",m+".lean")
    for m in CHECKS:
        out = run(work,*flags,m+".lean")
        if m in ("WordCheck","DirectReplay"):
            targets, marker = (71,"PASS WordAudit") if m=="WordCheck" else (203,"PASS Direct")
            names = [line for line in out.splitlines() if line.startswith("Rechecked ")]
            if len(set(names))!=targets or len(names)!=targets or not out.strip().endswith(marker):
                raise SystemExit("Incomplete target checks")
            if {line for line in out.splitlines() if line.startswith("Uses axiom ")} != {
                "Uses axiom propext","Uses axiom Quot.sound","Uses axiom Classical.choice"}:
                raise SystemExit("Unexpected axiom report")
    print("PASS clean extraction and kernel replay")
