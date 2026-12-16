"""Exhaustively compare the C++ proof checker with direct cut coefficients.

The program loads no solver outputs and calls neither an LP nor the emitter.
The probe includes the archived checker translation unit. It calls its original
word, root and action functions for every possible branch at each tested size.
"""
from collections import Counter
from hashlib import sha256
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess

BASE = Path(__file__).resolve().parent


def need(ok, *data):
    if not ok:
        raise ValueError(data)


def instance(n):
    before = BASE/("stream12" if n==12 else "stream")
    source = before/"check.cpp"
    with TemporaryDirectory() as td:
        exe = Path(td)/"probe"
        subprocess.run(["g++","-std=c++20","-O2","-Wall","-Wextra",f"-DCOUNT={n}",
                        "-I",str(before),str(BASE/"probe.cpp"),"-o",str(exe)],check=True)
        raw = subprocess.check_output([str(exe)])
    lines = iter(raw.splitlines())
    def take(*fields):
        got = tuple(map(int,next(lines).split()))
        need(got==fields,n,got,fields)
    p,q,s = (45,40,1) if n==12 else (11,10,0)
    def row(constant=0, pairs=()):
        a = [0]*(2*n+1)
        for j,weight in pairs:
            a[j] += weight
        a[-1] = constant
        return tuple(a)
    def both(j,t):
        return [(j,t),(n+j,t)]
    root = [row(-q),row(s,[(0,-1)])]
    root += [row(0,[(0,1),(j+b*n,-1)]) for j in range(n) for b in (0,1) if j or b]
    root += [row(-q,both(j,1)) for j in range(n)]
    root.append(row(0,both(n-1,1)+both(1,-1)))
    if n>=9:
        root += [row(q+2*s,both(j,-1)+both((j+1)%n,-1)) for j in range(n)]

    def values():
        for digits in product((0,1),repeat=n):
            # Binary order, first position is the least significant bit.
            bits = digits[::-1]
            w = sum(v*(1<<j) for j,v in enumerate(bits))
            continuations = bits[1:]+(1-bits[0],)
            turns = tuple(i for i,(a,b) in enumerate(zip(bits,continuations)) if a!=b)
            # Direct coefficients of sigma_i times (prefix minus suffix).
            peaks = {}
            for i in turns:
                col = [(j+b*n, (1 if j<=i else -1)*(1 if b==bits[i] else -1))
                       for j,b in enumerate(bits)]
                peaks[i] = row(0,col)
            yield w,turns,peaks

    def exceed(f):
        return tuple(-v for v in f[:-1])+(p,)
    root += [exceed(f[k[0]]) for w,k,f in values() if len(k)==1]
    m,words,rc,capacity = tuple(map(int,next(lines).split()))
    need((m,words,rc)==(n,2**n,len(root)),n)
    need(rc+80*n<=capacity,"row capacity",n)
    for r in root:
        take(*r)
    counts = Counter()
    child_rows = 0
    for w,k,f in values():
        need(len(k)%2==1,"turns",w)
        counts[len(k)] += 1
        take(w,len(k),*k)
        for i in k:
            take(*exceed(f[i]))
            child_rows += 1
            for j in k:
                if i==j:
                    continue
                h = [x-y for x,y in zip(f[j],f[i])]
                need(all(t%2==0 for t in h),n,w,i,j)
                take(*(t//2 for t in h))
                child_rows += 1
    need(next(lines,None) is None,"trailing rows")
    need(sum(counts.values())==2**n and counts[1]==2*n,"word count",n)
    return dict(n=n,root_rows=len(root),words=2**n,turn_counts=dict(sorted(counts.items())),
                actions=sum(a*b for a,b in counts.items()),child_rows=child_rows,
                checker_sha256=sha256(source.read_bytes()).hexdigest(),
                output_sha256=sha256(raw).hexdigest())


if __name__=="__main__":
    print(json.dumps([instance(n) for n in range(8,13)],indent=2))
