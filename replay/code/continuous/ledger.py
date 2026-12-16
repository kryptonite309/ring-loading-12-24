"""Audit root and path accounting independently of the searcher's counters.

The calculations validate the structure of the recorded trees. To check the
exclusions themselves, replay the search or use the separate integer checker.
"""
import argparse
import json
from pathlib import Path
from audit import raw_check
from twelve import collect, COLUMNS

HERE=Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Assertions required")


def sanity(m, rec, first_depth, top=False, pending=0):
    n=rec["nodes"]
    k=m if m%2 else m-1
    leaves=rec["leaves"]
    a=rec["add"]
    b=rec["pivots"]
    d=rec["depth"]
    r=rec["rows"]
    # There are two words for each location of a unique turn.
    extra=m+1+(m if m>=9 else 0)+2*m
    root_rows=2*m+1+extra
    assert 0<n and 0<=leaves<=b and first_depth<=d<80
    # Unexpanded positions are terminal vertices of the top tree.
    ell=leaves+pending
    edges=n+ell-1
    assert 1<=ell<=1+(k-1)*n and ell%2==1
    # Each child contributes one threshold and at most k-1 comparisons.
    child_rows=a-(extra if top else 0)
    assert edges <= child_rows <= k*edges
    assert r<=root_rows+k*(d+1)
    if pending==0:
        assert r>=root_rows+d+1
    return edges


def audit(folder,m):
    if m==12:
        total=collect(folder,True)
        def chunks():
            with (folder/"closed.tsv").open() as stream:
                for item in stream:
                    fields=item.split()
                    yield dict(zip(COLUMNS,map(int,fields[1:])))
    else:
        raw_check(folder,m)
        total=json.loads((folder/"proof.json").read_bytes())
        def chunks():
            with (folder/"completed.jsonl").open() as stream:
                for item in stream:
                    yield json.loads(item)
    edges=sanity(m,total,0,top=True)
    shards=total["shards"]
    depth=total["split_depth"]
    top_edges=sanity(m,total["root"],0,top=True,pending=shards)
    prefix_edges=sum(sanity(m,item,depth) for item in chunks())
    assert edges==top_edges+prefix_edges
    closed=total["leaves"]
    return dict(nodes=total["nodes"],closed=closed,edges=edges,shards=shards,
                root_edges=top_edges,subtree_edges=prefix_edges,depth=total["depth"],
                rows=total["rows"],pivots=total["pivots"],
                source_sha256=total["source_sha256"],paths_sha256=total["paths_sha256"],
                shard_sha256=total["shard_sha256"])


def ledger(base,last):
    result={}
    for m in range(8,last+1):
        name="n11-full" if m==11 and (base/"n11-full").is_dir() else f"n{m}"
        result[str(m)]=audit(base/name,m)
    return dict(scope="bookkeeping only",trees=result,
                all_nodes=sum(v["nodes"] for v in result.values()),
                all_closed=sum(v["closed"] for v in result.values()))


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--root",type=Path,default=HERE/"evidence")
    p.add_argument("--through",type=int,choices=(8,9,10,11,12),default=12)
    p.add_argument("--check",type=Path)
    args=p.parse_args()
    data=ledger(args.root,args.through)
    if args.check:
        assert data==json.loads(args.check.read_bytes())
        print("Journal arithmetic verified. Execute the search to verify exclusions.")
    else:
        print(json.dumps(data,sort_keys=True,indent=2))
