"""Full-edge, unpruned replay of the three compact rings.

Read only the two demand arrays per ring until after computing the optima.
All endpoints use zero-based labels and bit 1 means the complement of the
listed clockwise route.  The first m bits always refer to diameters.
"""
from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from collections import Counter
import json


def check(ok,*args):
    if not ok:
        raise ArithmeticError(args)


def trace(n,s,t,w):
    x=[0]*n
    while s!=t:
        x[s]+=w
        s=(s+1)%n
    return tuple(x)


def add(rows):
    return tuple(map(sum,zip(*rows)))


def routes(n,arcs):
    # The given forward interval and the reverse interval partition the ring.
    choices=[(trace(n,i,j,d),trace(n,j,i,d)) for i,j,d in arcs]
    return [add(choice) for choice in product(*choices)]


def evaluate(cross,links):
    m=len(cross)
    n=2*m
    check(all((u+v)%2==0 and min(u,v)>=0 for u,v in cross))
    primary=[(j,j+m,(u+v)//2) for j,(u,v) in enumerate(cross)]
    check(all(0<=s<n and 0<length<m for s,length,w in links))
    secondary=[(s,(s+length)%n,w) for s,length,w in links]
    arcs=primary+secondary
    size=len(arcs)
    check(len({frozenset((s,t)) for s,t,w in arcs})==size)
    check(all(isinstance(w,int) and w>0 for s,t,w in arcs))
    D=max(w for s,t,w in arcs)
    demands=sum(w for s,t,w in arcs)
    lengths=sum(w*min((s-t)%n,(t-s)%n) for s,t,w in arcs)
    base=add([trace(n,i,i+m,u) for i,(u,v) in enumerate(cross)]
            +[trace(n,i+m,i,v) for i,(u,v) in enumerate(cross)])
    fill=add([trace(n,s,t,2*w) for s,t,w in secondary])
    doubled=add([base,fill])
    Lstar=F(lengths,n)
    cuts=[sum(d for s,t,d in arcs if ((s-i)%n<m)!=((t-i)%n<m)) for i in range(m)]
    check(all(v==2*Lstar for v in cuts+list(doubled)),cuts,doubled)
    # Every pair of masks is tested on every physical edge, with no early
    # exit from an assignment and no restriction to locally routed links.
    first=routes(n,primary)
    second=routes(n,secondary)
    hist=Counter()
    best=demands+1
    witnesses=[]
    total=0
    for a,x in enumerate(first):
        for b,y in enumerate(second):
            full=tuple(map(int.__add__,x,y))
            total+=sum(full)
            peak=max(full)
            hist[peak]+=1
            if peak<best:
                witnesses.clear()
                best=peak
            if peak==best:
                witnesses.append((a,b,full))
    check(sum(hist.values())==1<<size)
    check(total==n*demands*(1<<(size-1)))
    check(hist[best]==len(witnesses))
    local=sum(b==0 for a,b,full in witnesses)
    a,b,example=min(witnesses,key=lambda p:(p[1]!=0,p[0],p[1]))
    word=format(a,"0%db"%m)+format(b,"0%db"%len(secondary))
    # Reverse verification by a membership test, without cyclic traversal.
    recon=[sum(w for k,(s,t,w) in enumerate(arcs)
               if ((e-s)%n<(t-s)%n)==(word[k]=="0")) for e in range(n)]
    check(list(example)==recon and max(recon)==best)
    return {"vertices":n,"demands":size,"distinct_pairs":size,
            "sum_demand":demands,"sum_diameters":sum(w for _,_,w in primary),
            "sum_other":sum(w for _,_,w in secondary),"D":D,
            "minimum_weighted_length":lengths,"half_cycle_cuts":cuts,
            "diameter_loads_times_2":base,"other_loads_times_2":fill,
            "fractional_loads_times_2":doubled,"L_star":str(Lstar),
            "L":best,"normalized_gap":str((best-Lstar)/D),
            "all_routings":sum(hist.values()),"all_peaks_sum":sum(x*y for x,y in hist.items()),
            "all_edge_loads_sum":total,"optimal_routings":len(witnesses),
            "optimal_with_all_other_links_local":local,
            "witness_reverse_bits":word,"witness_reverse_indices":[k for k,t in enumerate(word) if t=="1"],
            "witness_loads":example,"witness_load_sum":sum(example),
            "histogram":dict(sorted(hist.items()))}


def main():
    path=Path(__file__).resolve().parent/"rings.json"
    raw=path.read_bytes()
    inputs=json.loads(raw.decode("utf-8-sig"))
    answers={key:evaluate(v["cross"],v["links"]) for key,v in inputs.items()}
    for key,res in answers.items():
        inp=inputs[key]
        check((res["D"],2*F(res["L_star"]),res["L"])==(inp["D"],inp["L2"],inp["peak"]))
    print(json.dumps({"data_sha256":sha256(raw).hexdigest(),
          "bit_one_means":"reverse","rings":answers},indent=2))


if __name__=="__main__":
    main()
