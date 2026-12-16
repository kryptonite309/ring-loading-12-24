"""Short certificate for an integral and fractional peak on a cycle.
Each undirected link shares a single capacity across both directions.
A supplemental demand is recorded as [start, clockwise length, weight].
The entries of cross are twice the clockwise and counterclockwise shares.
Usage: python -B -S rings.py
"""
from fractions import Fraction
from pathlib import Path
import json
def need(c):
    if not c:raise ValueError("invalid cycle certificate")
def test(instance):
    cross=instance['cross'];links=instance['links']
    n=len(cross);N=2*n
    D=instance['D'];bound=instance['peak'];fraction=instance['L2']
    need(all((x+y)%2==0 and x>0 and y>0 for x,y in cross))
    base=[(i,n,(x+y)//2) for i,(x,y) in enumerate(cross)]
    demands=base+links
    need(max(w for s,l,w in demands)==D)
    need(all(0<=s<N and 0<l<=n and w>0 for s,l,w in demands))
    need(len({frozenset([s,(s+l)%N]) for s,l,w in demands})==len(demands))
    def ccw(i,j):return (j-demands[i][0])%N>=demands[i][1]
    # Geodesic average and an equalizing fractional solution.
    density=Fraction(sum(l*w for s,l,w in demands),N)
    need(2*density==fraction)
    twice=cross+[[2*w,0] for s,l,w in links]
    need(all(sum(row[ccw(i,j)] for i,row in enumerate(twice))==fraction for j in range(N)))
    # A mask bit is one for the complementary arc, zero for the displayed arc.
    local=[sum(w for s,l,w in links if (j-s)%N<l) for j in range(N)]
    rows=[]
    for mask in range(1<<n):
        row=[local[j]+sum(w for i,(_,_,w) in enumerate(base) if ccw(i,j)==((mask>>i)&1)) for j in range(N)]
        rows.append(row)
    best=min(max(row) for row in rows)
    need(best==bound)
    # At cap bound-1, retain only short-arc reversals which fit the total
    # capacity of all N edges; that cost is independent of the base mask.
    margin=N*(bound-1)-sum(l*w for s,l,w in demands)
    def changes(i,budget,extra):
        yield i,budget,extra
        for k in range(i,len(links)):
            s,l,w=links[k];cost=(N-2*l)*w
            if cost>budget:continue
            yield from changes(k+1,budget-cost,
                               [a+(-w if (j-s)%N<l else w) for j,a in enumerate(extra)])
    allowed=[{} for _ in range(N)]
    def count(change,cap):
        live=(1<<len(rows))-1
        for j,delta in enumerate(change):
            level=cap-delta
            if level not in allowed[j]:
                out=0
                for i,row in enumerate(rows):
                    if row[j]<=level:out|=1<<i
                allowed[j][level]=out
            live&=allowed[j][level]
            if not live:break
        return live.bit_count()
    checked=0
    for _,remaining,change in changes(0,margin,[0]*N):
        need(remaining>=0 and count(change,bound-1)==0)
        checked+=1
    optimum=0
    for _,_,change in changes(0,margin+N,[0]*N):
        optimum+=count(change,bound)
    need(optimum>0)
    k=next(i for i,x in enumerate(rows) if max(x)==best)
    return dict(n=N,demands=len(demands),D=D,Lstar=str(density),L=bound,
        gap=str((bound-density)/D),cw_zero_mask=''.join(str((k>>i)&1) for i in range(n)),
        loads=rows[k],all_supplements_clockwise_in_witness=True,
        base_masks=len(rows),subset_tests_below_cap=checked,possible_subsets=1<<len(links),
        minimum_length_sum=int(N*density),optimal_routings=optimum)
if __name__=="__main__":
    cases=json.loads(Path(__file__).with_name('rings.json').read_bytes())
    print(json.dumps({k:test(v) for k,v in cases.items()},indent=2))
