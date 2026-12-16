"""Integer-only replay of the order classification and its short premises.

Run with Python 3.10+ from any directory. Reads six .gz files and no
solver, proposed rows, generator code, author-provided totals or JSON.
"""
from collections import Counter
from gzip import decompress
from hashlib import sha256
from io import BytesIO
from itertools import permutations, product, accumulate
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1] / "independent"
RADIX = 1 << 56
WEIGHT = 1 << 39
FIRST, SECOND = "0243414", "0424134"


def check(condition, *details):
    if not condition:
        raise ValueError(details)


def canonical(word):
    i = word.index("0")
    walk = word[i:] + word[:i]
    return min(walk, "0"+walk[:0:-1])


def order_list():
    # Place four individually labeled ranks. All unoccupied slots have 4.
    for perm in permutations(range(7), 4):
        seq = ["4"]*7
        for j,pos in enumerate(perm):
            seq[pos] = str(j)
        yield "".join(seq)


def classify():
    orbits = Counter(canonical(s) for s in order_list())
    check(len(orbits)==60 and set(orbits.values())=={14})
    check(FIRST in orbits and SECOND in orbits)
    return sorted(set(orbits)-{FIRST,SECOND})


def ties(rejected):
    # Collapse any nonempty subset of the four consecutive gaps.
    out = {}
    for survivor in [FIRST, SECOND]:
        tests = []
        for mask in range(1,16):
            grp = [0]
            for i in range(4):
                grp.append(grp[-1]+int(not(mask & (1<<i))))
            def merge(seq):
                return [grp[int(letter)] for letter in seq]
            shape = merge(survivor)
            alternatives = {canonical(s) for s in order_list() if merge(s)==shape}
            bad = alternatives.intersection(rejected)
            check(bad,survivor,mask,shape)
            tests.append([mask,len(alternatives),len(bad),min(bad)])
        out[survivor] = tests
    return out


def locus_cases():
    # Order all proper prefixes lexicographically. A rejected point first
    # differs at some position, in one gap of the allowed next values.
    pts=[(2,8,12,16),(8,10,12,14),(8,12,14,16)]
    prefixes=sorted({t[:i] for t in pts for i in range(4)})
    jobs=[]
    for prefix in prefixes:
        k=len(prefix)
        vals=sorted({t[k] for t in pts if t[:k]==prefix})
        for cut in range(len(vals)+1):
            lo=vals[cut-1] if cut else None
            hi=vals[cut] if cut<len(vals) else None
            jobs.append((str((prefix,lo,hi)),(7,21,20,SECOND,(prefix,lo,hi))))
    check(len(jobs)==20)
    return jobs


def positive_rows(n,p,q,order=None,deviation=None):
    # Scalar encoding c + sum_j a_j B**(j+1), with c at the units place.
    # A True flag means >0, a False flag >=0. Every coefficient and
    # constant in each source row is at most 21 in absolute value.
    check(n in (6,7) and 1<=q<=p<=21)
    open_peak = deviation is None
    check((2*n+2)*21*WEIGHT < RADIX//2)
    var=[RADIX**i for i in range(1,2*n+1)]
    widths=[a+b for a,b in zip(var[::2],var[1::2])]
    root=[(q,True),(var[0],True)]
    if order is None:
        root += [(a-var[0],True) for a in var[1:]]
        root += [(q-w,True) for w in widths]
        root.append((widths[1]-widths[-1],True))
    else:
        root.append((var[1]-var[0],open_peak))
        root += [(a,True) for a in var[2:]]
        for letter,w in zip(order,widths):
            root.append((q-w,False))
            if letter=="4":
                root.append((w-q,False))
        root += [(x+y-q,True) for x,y in zip(widths,widths[1:]+widths[:1])]
        small=[widths[order.index(a)] for a in "0123"]
        root += [(y-x,False) for x,y in zip(small,small[1:])]
        if deviation is not None and order==SECOND:
            check((p,q)==(21,20))
            prefix,lo,hi=deviation
            for w,t in zip(small,prefix):
                root += [(w-t,False),(t-w,False)]
            w=small[len(prefix)]
            if lo is not None:
                root.append((w-lo,True))
            if hi is not None:
                root.append((hi-w,True))
        elif deviation is not None:
            j,dirn=deviation
            check(order==FIRST and (p,q)==(19,18) and 0<=j<4 and abs(dirn)==1)
            # In this sign convention dirn=-1 requires a larger width.
            root.append((dirn*([8,10,12,14][j]-small[j]),True))
    # Generate a height sequence directly. Turns of the mirrored copy
    # supply the signed maxima for down-up turns in the first copy.
    fork=[]
    for index in range(1<<n):
        dirs=[1 if index & (1<<i) else -1 for i in range(n)]
        steps=[var[2*j+1] if d==1 else -var[2*j] for j,d in enumerate(dirs)]
        h=-sum(steps)
        peaks=[]
        for z,d,next_d in zip(steps,dirs,dirs[1:]+[-dirs[0]]):
            h+=2*z
            if d!=next_d:
                peaks.append(d*h)
        check(h==sum(steps) and len(peaks)%2 and len(set(peaks))==len(peaks))
        check(all((a-b)%(2*RADIX)==0 for a in peaks for b in peaks))
        if len(peaks)==1:
            root.append((peaks[0]-p,open_peak))
        fork.append(tuple(tuple([(a-p,open_peak)]+[((a-b)//2,open_peak)
                     for b in peaks if b!=a]) for a in peaks))
    return tuple(root),fork


def num(stream):
    # Little-endian groups of seven payload bits with continuation flag.
    val=0
    for shift in range(0,42,7):
        x=stream.read(1)
        check(x,"unexpected end of integer")
        val+=(x[0]&127)<<shift
        if x[0]<128:
            check(not shift or x[0]!=0,"overlong integer")
            return val
    raise ValueError("integer too long")


def replay(stream,n,p,q,order=None,deviation=None):
    root,children=positive_rows(n,p,q,order,deviation)
    pending=[(root,0)]
    node=leaf=term=zero=maxdepth=maxweight=weakonly=maxlen=0
    start=stream.tell()
    while pending:
        rows,depth=pending.pop()
        check(depth<=80)
        maxdepth=max(depth,maxdepth)
        op=stream.read(1)
        if op==b"B":
            key=num(stream)
            check(key<len(children))
            node+=1
            pending.extend((rows+extra,depth+1) for extra in reversed(children[key]))
        else:
            check(op==b"L","bad record",op)
            count=int.from_bytes(stream.read(1),"big")
            check(1<=count<=2*n+1+int(deviation is not None))
            maxlen=max(maxlen,count)
            value=0
            strict=False
            for _ in range(count):
                idx=num(stream)
                factor=num(stream)
                check(idx<len(rows) and 1<=factor<=WEIGHT)
                row,is_open=rows[idx]
                value+=row*factor
                strict|=is_open
                maxweight=max(maxweight,factor)
            # If any nonconstant coordinate survives, this value has
            # magnitude > B/2 because the constant is smaller than B/2
            # and coefficients cannot carry by the bound in positive_rows.
            check(-RADIX//2<value<0 or (value==0 and strict),
                  "noncontradictory leaf",order,stream.tell(),value,strict)
            leaf+=1
            zero+=int(value==0)
            weakonly+=int(not strict)
            term+=count
    return {"bytes":stream.tell()-start,"nodes":node,"leaves":leaf,
            "terms":term,"zero_constant_strict_leaves":zero,
            "weak_only_leaves":weakonly,"max_terms":maxlen,
            "max_depth":maxdepth,"max_coefficient":maxweight}


def bundle(path,tests):
    buf=(ROOT/path).read_bytes()
    raw=decompress(buf)
    it=BytesIO(raw)
    info={tag:replay(it,*args) for tag,args in tests}
    check(it.tell()==len(raw),"trailing data",path)
    tally={k:sum(x[k] for x in info.values())
           for k in ["nodes","leaves","terms","zero_constant_strict_leaves","weak_only_leaves"]}
    return {"path":path,"sha256":sha256(buf).hexdigest(),
            "raw_sha256":sha256(raw).hexdigest(),"count":len(info),
            "totals":tally,"by_case":info}


def signed(pairs,pattern,t):
    sizes=list(map(sum,pairs))
    ranks=sorted(sizes)
    order="".join("4" if w>=ranks[4] else str(ranks.index(w)) for w in sizes)
    check(order==pattern and max(sizes)==t[1])
    histogram=Counter()
    first={}
    for mask in product((0,1),repeat=7):
        z=[b if m else -a for (a,b),m in zip(pairs,mask)]
        arr=list(accumulate(z,initial=0))
        cut=[2*x-arr[-1] for x in arr]
        v=max(map(abs,cut))
        histogram[v]+=1
        first.setdefault(v,["".join(map(str,mask)),cut])
    check(min(histogram)==t[0] and sum(histogram.values())==128)
    return {"split":pairs,"widths":sizes,"target":list(t),
            "witness":first[t[0]],"optima":histogram[t[0]],
            "counts":dict(sorted(histogram.items()))}


def main():
    failed=classify()
    return {
        "six":bundle("small/proof6.gz",[("6",(6,1,1))]),
        "seven":bundle("small/proof7.gz",[("7",(7,19,18))]),
        "rank":bundle("palettes/ranks.gz",[(s,(7,1,1,s)) for s in failed]),
        "second":bundle("palettes/second.gz",[(SECOND,(7,21,20,SECOND))]),
        "unique":bundle("palettes/unique.gz",[(f"{i}/{s:+}",(7,19,18,FIRST,(i,s)))
                           for i,s in product(range(4),[-1,1])]),
        "locus":bundle("palettes/locus.gz",locus_cases()),
        "ties":ties(set(failed)),
        "examples":{
            FIRST:signed([(4,4),(2,10),(4,14),(13,1),(5,13),(7,3),(8,10)],FIRST,(19,18)),
            SECOND:signed([(1,1),(15,5),(2,10),(12,8),(4,4),(4,12),(3,17)],SECOND,(21,20))
        }}


if __name__=="__main__":
    print(json.dumps(main(),indent=2))
