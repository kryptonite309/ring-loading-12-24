"""No solver and no subprocess. A leaf is a positive sum of strict inequalities.
Its coordinates must cancel, and its constant must be nonnegative.
"""
from pathlib import Path
import gzip, hashlib,json
targets={6:(1,1),7:(19,18),8:(11,10)}
HERE=Path(__file__).resolve().parent
def need(b):
    if not b:raise ValueError("invalid proof")
def verify(n,body):
    p,q=targets[n]
    def peaks(mask):
        # Positions i=0,...,n-1. Derive outgoing-incoming changes on the
        # doubled word. Variables are ordered u0,v0,u1,v1,... .
        bit=[(mask>>j)&1 for j in range(n)]
        turns=[]
        for i in range(n):
            after=bit[i+1] if i+1<n else 1-bit[0]
            if after==bit[i]:continue
            r=[0]*(2*n)+[p]
            for j,c in enumerate(bit):
                r[2*j+c]=(1 if c==bit[i] else -1)*(-1 if j<=i else 1)
            turns.append(tuple(r))
        need(len(turns)%2)
        return turns
    def new(terms,c):
        row=[0]*(2*n)+[c]
        for j,a in terms:row[j]+=a
        return tuple(row)
    cuts=[peaks(m) for m in range(2**n)]
    base=[new([],-q),new([(0,-1)],0)]
    base.extend(new([(0,1),(j,-1)],0) for j in range(1,2*n))
    base.extend(new([(2*j,1),(2*j+1,1)],-q) for j in range(n))
    base.append(new([(2*n-2,1),(2*n-1,1),(2,-1),(3,-1)],0))
    base.extend(a[0] for a in cuts if len(a)==1)
    table=[]
    for c in cuts:
        branches=[]
        for a in c:
            comp=[tuple((x-y)//2 for x,y in zip(a,b)) for b in c if a!=b]
            need(len(comp)+1==len(c))
            branches.append([a]+comp)
        table.append(branches)
    it=iter(body)
    def var():
        x=0
        for j in range(0,42,7):
            b=next(it);x|=(b&127)<<j
            if b<128:return x
        raise ValueError("long code")
    nodes=leaves=terms=0
    def visit(depth):
        nonlocal nodes,leaves,terms
        need(depth<81)
        op=next(it)
        if op==ord("B"):
            word=var();need(word<len(table));nodes+=1
            prev=len(base)
            for branch in table[word]:
                base.extend(branch);visit(depth+1)
                del base[prev:]
            return
        need(op==ord("L"))
        length=next(it);need(1<=length<=2*n+1)
        total=[0]*(2*n+1)
        for _ in range(length):
            k=var();w=var()
            need(k<len(base) and 0<w<=2**39)
            row=base[k]
            for j,x in enumerate(row):total[j]+=w*x
        need(not any(total[:-1]) and total[-1]>=0)
        leaves+=1;terms+=length
    try:visit(0)
    except StopIteration as e:raise ValueError("truncated proof") from e
    need(next(it,None) is None)
    return dict(n=n,upper=f'{p}/{q}',nodes=nodes,leaves=leaves,terms=terms,
                raw_sha256=hashlib.sha256(body).hexdigest())
if __name__=="__main__":
    print(json.dumps([verify(n,gzip.decompress((HERE/f'proof{n}.gz').read_bytes())) for n in targets],indent=2))
