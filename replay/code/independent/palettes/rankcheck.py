"""Check the two possible cyclic orders on seven pairs above one.
All arithmetic in this verifier is integral. A proof for C_6 <= 1 is
required as a premise for the adjacent-width rows.
"""
import gzip,hashlib,json
from itertools import permutations,product
from pathlib import Path
HERE=Path(__file__).resolve().parent
survivors={'0243414','0424134'}
def need(b):
    if not b:raise ValueError('invalid width-order proof')
def std(s):
    return min(t[j:]+t[:j] for t in (s,s[::-1]) for j in range(7))
def orders():
    a=sorted({std(''.join(p)) for p in permutations("0123444")})
    need(len(a)==60 and survivors<set(a))
    return a
def verify(order,it,end=False,p=1,q=1,exception=None,closed_rows=None):
    n=7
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
    # A row is strict if and only if its index is not marked weak.
    base=[new([],-q),new([(0,-1)],0),new([(0,1),(1,-1)],0)]
    base.extend(new([(j,-1)],0) for j in range(2,2*n))
    weak=set()
    def width(i,s):
        return [(2*i,s),(2*i+1,s)]
    for i,x in enumerate(order):
        weak.add(len(base));base.append(new(width(i,1),-q))
        if x=='4':
            weak.add(len(base));base.append(new(width(i,-1),q))
    for i in range(n):
        base.append(new(width(i,-1)+width((i+1)%n,-1),q))
    for x,y in zip('012','123'):
        weak.add(len(base))
        base.append(new(width(order.index(x),1)+width(order.index(y),-1),0))
    if exception is not None:
        need(order=='0243414' and (p,q)==(19,18))
        i,sign=exception
        need(0<=i<4 and sign in (-1,1))
        weak.add(2)
        base.append(new(width(order.index(str(i)),sign),-(8+2*i)*sign))
    if closed_rows is not None:
        need(exception is None and order=='0424134' and (p,q)==(21,20))
        weak.add(2)
        for i,sgn,bnd,strict0 in closed_rows:
            need(i in range(4) and sgn in (-1,1))
            if not strict0:weak.add(len(base))
            base.append(new(width(order.index(str(i)),sgn),-bnd*sgn))
    closed=(exception is not None or closed_rows is not None)
    fixed=len(base)
    base.extend(a[0] for a in cuts if len(a)==1)
    table=[]
    for c in cuts:
        branches=[]
        for a in c:
            comp=[tuple((x-y)//2 for x,y in zip(a,b)) for b in c if a!=b]
            need(len(comp)+1==len(c))
            branches.append([a]+comp)
        table.append(branches)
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
        length=next(it);need(1<=length<=2*n+1+int(closed))
        total=[0]*(2*n+1);strict=False
        for _ in range(length):
            k=var();w=var()
            need(k<len(base) and 0<w<=2**39)
            strict|=k not in weak and (not closed or k<fixed)
            row=base[k]
            for j,x in enumerate(row):total[j]+=w*x
        need(not any(total[:-1]) and (total[-1]>0 or (strict and total[-1]==0)))
        leaves+=1;terms+=length
    try:visit(0)
    except StopIteration as e:raise ValueError("truncated proof") from e
    if end:need(next(it,None) is None)
    return dict(nodes=nodes,leaves=leaves,terms=terms)

def tied_cases():
    # If an adjacent rank is tied, try all reassignments at the tie.
    # In the top tie all three maxima and the fourth rank are equivalent.
    counts={}
    for s in sorted(survivors):
        for i in range(4):
            lo,hi=str(i),str(i+1)
            k=s.index(lo);b=[]
            for j in range(len(s)):
                if s[j]!=hi:continue
                word=list(s)
                word[k],word[j]=word[j],word[k]
                b.append(std(''.join(word)))
            need(any(t not in survivors for t in b))
            counts[s+'-'+lo]=[t for t in b if t not in survivors]
    return counts

def check():
    raw=gzip.decompress((HERE/'ranks.gz').read_bytes())
    it=iter(raw)
    results={s:verify(s,it) for s in orders() if s not in survivors}
    need(next(it,None) is None)
    totals={k:sum(r[k] for r in results.values()) for k in ('nodes','leaves','terms')}
    return dict(tested=len(results),**totals,ties=tied_cases(),
                raw_sha256=hashlib.sha256(raw).hexdigest(),cases=results)
if __name__=='__main__':
    print(json.dumps(check(),indent=2))
