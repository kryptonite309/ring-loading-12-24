"""Check lower witnesses and force the two solvers to reject a corrupted proof.

Run after the corresponding executables have been compiled. See METHODS.md
for attributions. This is a finite calibration check of signs and endpoints.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path
import argparse
import json
import subprocess

HERE = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Assertions required")


def enumerate_scores(U, V, den):
    n = len(U)
    assert len(V) == n and all(0 <= u <= den-v and v >= 0 for u, v in zip(U, V))
    full, omitted = Counter(), Counter()
    for s in product((-1,1), repeat=n):
        t = [v if a==1 else -u for a, u, v in zip(s,U,V)]
        c = [sum(t[:k])-sum(t[k:]) for k in range(1,n+1)]
        value = max(map(abs,c))
        extended = (*s,-s[0])
        assert value == max(s[j]*c[j] for j in range(n) if s[j]!=extended[j+1])
        full[value] += 1
        omitted[max(map(abs,c[:-1]))] += 1
    assert sum(full.values()) == sum(omitted.values()) == (1<<n)
    return dict(U=U, V=V, denominator=den, words=1<<n, score=min(full),
                minimizers=full[min(full)], without_last=min(omitted),
                minimizers_without_last=omitted[min(omitted)])


def force_failure(folder):
    options = json.loads((folder/"meta.json").read_bytes())["options"]
    x = subprocess.run(["./run", *options, "--damage"], cwd=folder,
                       capture_output=True, text=True, timeout=15)
    assert x.returncode==2 and x.stderr.startswith("STOP objective or constant path")
    fields = dict(pair.split("=",1) for pair in x.stdout.split())
    assert fields["completed"] == fields["leaves"] == "0"
    fields.pop("seconds")
    return dict(options=options, exit_code=x.returncode, failure=x.stderr.strip(), summary=fields)


def run(root):
    # Skutella's eight pairs and Daeubel's two identical blocks of six.
    finite = {}
    for n in range(8,12):
        extra = [0]*(n-8)
        data = enumerate_scores([6,4,4,2,3,7,3,2]+extra, [4,4,6,2,7,1,7,2]+extra, 10)
        assert data["score"]==11 and data["minimizers"]==22*(1<<(n-8))
        assert data["without_last"] == (7 if n==8 else 11)
        finite[str(n)] = data
    data = enumerate_scores([4,5,12,8,2,11]*2, [4,11,2,8,12,5]*2, 16)
    assert data["score"]==18 and data["minimizers"]==32 and data["without_last"]==12
    finite["12"] = data
    # A strict counterexample returned at a deliberately weak trial threshold.
    lines = (HERE/"pilot"/"control.txt").read_text().splitlines()
    assert lines[0].split() == ["candidate","denominator","652800","score","714112"]
    assert lines[9].startswith("STOP candidate witness")
    U,V = zip(*(map(int,line.split()) for line in lines[1:9]))
    trial = enumerate_scores(list(U),list(V),652800)
    assert trial["score"]==714112
    trial["value"] = str(Fraction(trial["score"],trial["denominator"]))
    assert Fraction(109,100) < Fraction(trial["value"]) < Fraction(11,10)
    eleven = root/"n11-full" if (root/"n11-full").is_dir() else root/"n11"
    corrupt = {"search.cpp":force_failure(eleven), "compact.cpp":force_failure(root/"n12")}
    return dict(lower=finite, counterexample_at_109_over_100=trial, damaged_leaf=corrupt)


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--root", type=Path, default=HERE/"evidence")
    p.add_argument("--check", type=Path)
    args=p.parse_args()
    answer=run(args.root)
    if args.check:
        assert answer==json.loads(args.check.read_bytes())
        print("All finite and corruption controls passed.")
    else:
        print(json.dumps(answer,sort_keys=True,indent=2))
