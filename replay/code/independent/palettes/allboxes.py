"""Verify the real equality families at the two possible sharp scores.
Uses the upper-bound propagation algorithm of the finite-length paper.
"""
from itertools import product
from functools import lru_cache
from collections import Counter
from pathlib import Path
import json
FIRST=[[8,12,18,14,18,10,18],19,[[[6,2,-2,-2,0,-4,-4],[6,6,-2,0,0,-4,-4]],[[6,2,-6,-2,-8,-4,-4],[6,2,-6,0,-8,-4,-4]],[[6,6,-2,-12,0,-8,-4],[6,6,-2,-10,0,-8,-4]]]]
SECOND=[
    [[2,20,12,20,8,16,20],21,
     [[[8,8,2,10,6,6,6],[8,8,2,10,6,6,6]],
      [[8,8,18,10,14,14,6],[8,8,18,10,14,14,6]]]],
    [[8,20,12,20,10,14,20],21,
     [[[5,5,1,3,3,-3,-11],[5,5,1,3,3,-1,-11]]]],
    [[8,20,14,20,12,16,20],21,
     [[[8,8,14,10,10,8,0],[8,8,14,10,12,12,0]]]]]
n=7
def neg(t):return tuple(-v for v in t)
def need(ok):
    if not ok:raise ValueError('failed split check')
def signed(d,P):
    for signs in product((-1,1),repeat=n):
        w=[a*b for a,b in zip(d,signs)]
        y=-sum(w)//2
        vals=[]
        for i,r in enumerate(w):
            vals.append(y)
            y+=r
        # The second half represents negative cut deviations.
        yield tuple(v-P for v in tuple(vals)+neg(vals))
def check(d,P,boxes):
    d=tuple(d);boxes=[(tuple(a),tuple(b)) for a,b in boxes]
    rows=list(signed(d,P))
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
def tally(index,d,P,boxes):
    rows=list(signed(d,P))
    # Compare to all raw cuts. Each integer is a point or represents
    # the open unit-radius interval at the chosen parity.
    found=Counter()
    parity=(sum(d)//2-P)%2
    need(all(a%2==parity for row in rows for a in row))
    for k,(a,b) in enumerate(boxes):
        need(all(v%2==parity for v in a+b))
        for t in product(*(range(u,v+1) for u,v in zip(a,b))):
            xx=t+neg(t)
            c=sum(max(v-w for v,w in zip(row,xx))==0 for row in rows)
            if index==0:
                predicted=[15+(t[1] in (2,6))+(t[3]==-2)+2*(t[3]==0),
                           15+(t[3]==-2)+2*(t[3]==0),16+2*(t[3]==-12)+(t[3]==-10)][k]
            elif index==1:predicted=19
            elif index==2:predicted=13+(t[5] in (-3,-1))
            else:predicted=11+(t[4] in (10,12))+(t[5] in (8,12))
            need(c==predicted)
            found[c]+=2
    return dict(sorted(found.items()))
def main():
    return [check(*q)|dict(optimal_counts=tally(i,*q)) for i,q in enumerate([FIRST,*SECOND])]
if __name__=='__main__':print(json.dumps(main(),indent=2))
