"""All optimal real splits at the global seven-position optimum.
Odd coordinates x[i] extend via x[i+7]=-x[i]. Upper bounds on all
14 positions encode both sides of the intervals. All numbers integral.
"""
from itertools import product
from functools import lru_cache
from collections import Counter
from pathlib import Path
import json
d=(8,12,18,14,18,10,18);P=19;n=7
boxes=[
    ((6,2,-2,-2,0,-4,-4),(6,6,-2,0,0,-4,-4)),
    ((6,2,-6,-2,-8,-4,-4),(6,2,-6,0,-8,-4,-4)),
    ((6,6,-2,-12,0,-8,-4),(6,6,-2,-10,0,-8,-4))]
def neg(t):return tuple(-v for v in t)
def need(ok):
    if not ok:raise ValueError('failed split check')
def signed():
    for signs in product((-1,1),repeat=n):
        w=[a*b for a,b in zip(d,signs)]
        y=-sum(w)//2
        vals=[]
        for i,r in enumerate(w):
            vals.append(y)
            y+=r
        # The second half represents negative cut deviations.
        yield tuple(v-P for v in tuple(vals)+neg(vals))
def check():
    rows=list(signed())
    both=[b+neg(a) for a,b in boxes]+[neg(a)+b for a,b in boxes]
    for high in both:
        need(all(-high[i+n]<=high[i] for i in range(n)))
        need(all(high[i+1]+high[i+n]<=d[i]-2 and
                 high[i]+high[(i+1+n)%(2*n)]<=d[i]-2 for i in range(n)))
        need(all(any(a<=b for a,b in zip(high,row)) for row in rows))
    # Shortest arc length for the Lipschitz closure, in the shrunken metric.
    x=[0]
    for v in d+d:x.append(x[-1]+v-2)
    dist=[[min(abs(a-b),x[-1]-abs(a-b)) for a in x[:-1]] for b in x[:-1]]
    log=Counter()
    @lru_cache(None)
    def sweep(U):
        log['visited']+=1
        if any(all(v<=z for v,z in zip(U,b)) for b in both):
            log['covered']+=1;return
        lower=neg(U[n:]+U[:n])
        opt=None;order=0
        for row in rows:
            if any(v<=b for v,b in zip(U,row)):continue
            moves=[(i,b) for i,b in enumerate(row) if lower[i]<=b]
            if not moves:
                log['contradictions']+=1;return
            size=len(moves)
            score=sum(U[i]-b for i,b in moves)
            if opt is None or (size,-score)<(len(opt),-order):
                opt=moves;order=score
        need(opt is not None)
        log['branches']+=1
        for i,b in opt:
            child=tuple(min(a,b+c) for a,c in zip(U,dist[i]))
            need(child!=U)
            if all(child[i]+child[i+n]>=0 for i in range(n)):sweep(child)
            else:log['empty']+=1
    sweep((sum(d)//2-P,)*(2*n))
    return dict(widths=d,level=P,boxes=boxes,counts=dict(log),hits=sweep.cache_info().hits)
if __name__=='__main__':print(json.dumps(check(),indent=2))
