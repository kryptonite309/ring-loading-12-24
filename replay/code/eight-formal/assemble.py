"""Reconstruct the large eight-pair Lean source tree from compressed data."""
from hashlib import sha256
from pathlib import Path
import argparse
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
INPUTS = HERE/"inputs.sha256"
FROZEN = HERE.parent/"finite-combined"
LOCK = "50cceaa57f1dd10d015c821faf7ae7c8dfd0a9a7cd0ae2317cdc8a2576e297d3"


def checked(ok, *message):
    if not ok:
        raise ValueError(message)


def dig(p):
    return sha256(p.read_bytes()).hexdigest()


def new_project(dst):
    checked(__debug__ and dig(INPUTS)==LOCK, "input lock and Python checks required")
    checked(not dst.exists(), "use a new destination")
    checked(not dst.is_relative_to(HERE.parent), "place the work directory outside the data tree")
    files = {row[66:]:row[:64] for row in INPUTS.read_text("ascii").splitlines()}
    checked(len(files) == 149, "input count")
    dst.mkdir(parents=True)
    (dst/"audit").mkdir()
    shutil.copyfile(INPUTS, dst/"audit/inputs.sha256")
    for name,h in files.items():
        out = dst/name
        if name.startswith(("C95/Replay8","C95/Cases8","C95/Instantiate8")):
            continue
        if name in ("Verify.lean","C95.lean","build8.py","C95/Finite8.lean"):
            source = HERE/out.name
        elif name == "independent/small/proof8.gz":
            source = HERE.parent/name
        else:
            source = FROZEN/name
        checked(dig(source) == h, name)
        out.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, out)
    (dst/"external").mkdir()
    for f in ("checker.json","replay.py"):
        shutil.copyfile(HERE/"external"/f, dst/"external"/f)
    g = subprocess.run([sys.executable,"-X","utf8","-B","build8.py","8"],cwd=dst,stdout=subprocess.PIPE,check=True)
    (dst/"audit/generate.log").write_bytes(g.stdout)
    checked({p.relative_to(dst).as_posix() for p in dst.rglob("*.lean")} ==
            {k for k in files if k.endswith(".lean")}, "module set")
    for name,h in files.items():
        checked(dig(dst/name) == h, name)
    print("PASS regenerated", len(files), "inputs,", len(list((dst/"C95").glob("Replay8*.lean"))), "proof modules")


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("destination", type=Path)
    args = p.parse_args()
    new_project(args.destination.resolve())
