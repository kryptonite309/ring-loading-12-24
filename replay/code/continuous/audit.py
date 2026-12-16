"""Check the finite lower witness and per-shard coverage records.

This checks bookkeeping only for the upper bound. Full replay uses driver.py
in clean directories and checks every pruning identity during the traversal.
"""
from collections import Counter
from hashlib import sha256
from itertools import product
from pathlib import Path
import argparse
import json

HERE = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Assertions required")


def witness(m):
    # Skutella's instance as transcribed in Shoal PR 12, padded at the end.
    pairs = list(zip([6,4,4,2,3,7,3,2], [4,4,6,2,7,1,7,2])) + [(0,0)]*(m-8)
    assert all(min(u,v) >= 0 and u+v <= 10 for u,v in pairs)
    scores = Counter()
    reduced = Counter()
    for signs in product((0,1), repeat=m):
        vals = [v if bit else -u for bit, (u,v) in zip(signs, pairs)]
        cuts = [abs(sum(vals[:k])-sum(vals[k:])) for k in range(1,m+1)]
        scores[max(cuts)] += 1
        reduced[max(cuts[:-1])] += 1
    assert min(scores) == 11 and scores[11] == 22*(1<<(m-8))
    assert min(reduced) == (7 if m==8 else 11)
    return dict(minimum_numerator=min(scores), denominator=10, minimizing_words=scores[11],
                total_words=sum(scores.values()), without_last_numerator=min(reduced))


def raw_check(folder, m):
    def read(name):
        return json.loads((folder/name).read_bytes())

    top, meta, proof = read("top.json"), read("meta.json"), read("proof.json")
    jobs = (folder/"paths.txt").read_bytes()
    assert sha256(jobs).hexdigest() == proof["paths_sha256"]
    assert sha256((folder/"search.cpp").read_bytes()).hexdigest() == proof["source_sha256"] == meta["source_sha256"]
    depth = {8:3, 9:4, 10:4, 11:5}[m]
    assert depth == proof["split_depth"] == meta["depth"]
    paths = jobs.decode("ascii").splitlines()
    assert paths == sorted(set(paths)) and all(len(s)==depth for s in paths)
    expected = {"m":m,"target":"11/10","anchored":0,"full":0,"slack":0,"strategy":1,
                "tie":0,"contraction":int(m>=9)}
    assert top["completed"]==3 and top["depth"]<depth and proof["root"]==top
    assert all(top[a]==proof[a]==v for a,v in expected.items())
    data = [json.loads(x) for x in (folder/"completed.jsonl").read_bytes().splitlines()]
    assert sorted(r["part"] for r in data)==paths and len(data)==proof["shards"]
    for a in data:
        assert all(a[k]==v for k,v in expected.items())
        assert a["completed"]==2 and a["nodes"]==a["find"] and a["nodes"]>0
        assert a["depth"]>=depth and a["leaves"]>=1
    raw = json.dumps({r["part"]:r for r in data},sort_keys=True,separators=(",",":")).encode()
    assert sha256(raw).hexdigest()==proof["shard_sha256"]
    for k in ("nodes","find","leaves","pivots","add"):
        assert proof[k]==top[k]+sum(r[k] for r in data)
    for k in ("rows","depth"):
        assert proof[k]==max([top[k]]+[r[k] for r in data])
    return {k:proof[k] for k in ("nodes","leaves","pivots","add","depth","rows","shards","paths_sha256","shard_sha256")}


def run(base, largest):
    out = dict(lower={str(m):witness(m) for m in range(8,12)})
    folders = {m:base/f"n{m}" for m in range(8,largest+1)}
    if largest>=11 and (base/"n11-full").is_dir():
        folders[11]=base/"n11-full"
    out["upper_records"] = {str(m):raw_check(folders[m],m) for m in folders}
    return out


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--root", type=Path, default=HERE/"evidence")
    p.add_argument("--through", type=int, choices=range(7,12), default=11)
    p.add_argument("--check", type=Path)
    args = p.parse_args()
    answer=run(args.root,args.through)
    if args.check:
        assert answer==json.loads(args.check.read_bytes())
        print("Verified witness and journal coverage. Use a fresh search to verify upper bounds.")
    else:
        print(json.dumps(answer,indent=2,sort_keys=True))
