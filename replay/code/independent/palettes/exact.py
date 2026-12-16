"""Independent check of width-restricted undirected rings.

For each orientation of the diameters, maintain *total edge slack*
under a prospective integer peak. Extend the short demands in reverse
order. The total slack after routing all remaining demands by shortest
arcs must be nonnegative. No use of the construction method or bit masks.
"""
from pathlib import Path
from itertools import product
from collections import Counter
from fractions import Fraction
import json
from hashlib import sha256

def need(c):
    if not c:raise ValueError('verification failure')

def check(data):
    r=data['cross'];m=len(r);n=m+m
    extra=data['links']
    D=data['D'];goal=data['peak']
    w=[(a+b)//2 for a,b in r]
    need(all(a>0 and b>0 and (a+b)%2==0 for a,b in r))
    sizes=sorted(set(w))
    need(D==max(w) and all(v in sizes and 0<=p<n and 0<l<m for p,l,v in extra))
    need(len({tuple(sorted((p,(p+l)%n))) for p,l,v in extra})==len(extra))
    def edge_set(s,l):return frozenset((s+i)%n for i in range(l))
    normal=[0]*n
    for s,l,z in extra:
        for j in edge_set(s,l):normal[j]+=z
    frac=[2*a for a in normal]
    for s,(a,b) in enumerate(r):
        for i in range(n):frac[(s+i)%n]+=a if i<m else b
    H=m*sum(w)+sum(z*l for p,l,z in extra)
    need(len(set(frac))==1 and frac[0]==data['L2'] and sum(frac)==2*H)
    # Independently generate the load for every antipodal choice.
    paths=list(product((0,1),repeat=m))
    diam=[]
    for path in paths:
        load=[0]*n
        for s,(bit,a) in enumerate(zip(path,w)):
            for j in edge_set(s+bit*m,m):load[j]+=a
        diam.append(load)
    # Pairwise cross-check each diameter profile in the presence of flips.
    items=sorted(extra,key=lambda t:t[2]*(n-2*t[1]),reverse=True)
    def tally(M):
        allowed=n*M-H
        counts=Counter()
        def visit(j,left,L):
            if left<0:return
            if j==len(items):
                counts['patterns']+=1
                room=[M-a for a in L]
                for load in diam:
                    for r,s in zip(room,load):
                        if r<s:break
                    else:counts['accepted']+=1
                return
            s,l,z=items[j]
            same=L.copy()
            alt=L.copy()
            for t in range(n):
                if t<l:same[(s+t)%n]+=z
                else:alt[(s+t)%n]+=z
            visit(j+1,left,same)
            visit(j+1,left-z*(n-2*l),alt)
        visit(0,allowed,[0]*n)
        return {k:counts[k] for k in ['patterns','accepted']}
    below=tally(goal-1);equal=tally(goal)
    need(below['accepted']==0 and equal['accepted']>0)
    return dict(n=n,sizes=sizes,demands=m+len(extra),shortest=H,
            fractional=str(Fraction(H,n)),integral=goal,gap=str((goal-Fraction(H,n))/D),
            below=below,equal=equal)
def main():
    path=Path(__file__).with_name('rings.json')
    data=json.loads(path.read_bytes())
    return dict(rings_sha256=sha256(path.read_bytes()).hexdigest(),
                results={k:check(v) for k,v in data.items()})
if __name__=='__main__':print(json.dumps(main(),indent=2))
