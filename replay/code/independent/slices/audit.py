"""Reference reader for actual root cuts and complete sampled subtrees.

The solver and C++ checker are never called. Each row represents
constant + sum(x[j] for j in plus) - sum(x[j] for j in minus) < 0.
Coordinates alternate down and up in *sequence* order. No variable or
multiplier is ever converted to floating point or a fixed-width integer.
"""
import argparse
from functools import lru_cache
import gzip
from hashlib import sha256
import json
from pathlib import Path
from selection import sample

HERE = Path(__file__).resolve().parent
ABC = "0123456789ab"
DEPTH = {8:3,9:4,10:4,11:5,12:6}
JOBS = {8:192,9:1083,10:2367,11:17570,12:203538}


def require(condition,*context):
    if not condition:
        raise ValueError(context)


def read_json(path):
    return json.loads(path.read_bytes())


def digest(b):
    return sha256(b).hexdigest()


def system(n):
    unit,bound,slack = (40,45,1) if n==12 else (10,11,0)

    @lru_cache(None)
    def heights(w):
        require(0<=w<2**n,"word out of range")
        # A positive step uses the up coordinate. At cut k include exactly
        # indices below k in the left prefix. The next period has opposite signs.
        z = tuple(1 if (w>>i)&1 else -1 for i in range(n))
        signed = []
        for k in range(1,n+1):
            orient = z[k-1]
            if orient == (z[k] if k<n else -z[0]):
                continue
            row = [0]*(2*n)
            for i in range(n):
                row[2*i+int(z[i]>0)] = orient*z[i]*(1 if i<k else -1)
            signed.append(tuple(row))
        require(len(signed)%2==1 and len(signed)<=n,"turns")
        return tuple(signed)

    def form(c,coeff):
        require(set(coeff)<={-1,0,1},"row coefficients")
        return (c,tuple(j for j,x in enumerate(coeff) if x>0),
                  tuple(j for j,x in enumerate(coeff) if x<0))

    @lru_cache(None)
    def add(w,i):
        turns = heights(w)
        require(0<=i<len(turns),"unknown turn")
        peak = turns[i]
        # The chosen value exceeds the bound and every other peak.
        extra = [form(bound,tuple(-a for a in peak))]
        for j,other in enumerate(turns):
            if j!=i:
                delta = [b-a for a,b in zip(peak,other,strict=True)]
                require(all(x%2==0 for x in delta),"comparison")
                extra.append(form(0,[x//2 for x in delta]))
        return tuple(extra)

    def width(i):
        return (2*i,2*i+1)
    base = [(-unit,(),()),(slack,(),(0,))]
    base.extend((0,(0,),(j,)) for j in range(1,2*n))
    base.extend((-unit,width(i),()) for i in range(n))
    base.append((0,width(n-1),width(1)))
    if n>8:
        base.extend((unit+2*slack,(),width(i)+width((i+1)%n)) for i in range(n))
    for w in range(2**n):
        if len(heights(w))==1:
            base.extend(add(w,0))
    return tuple(base),heights,add


def integer(stream):
    # Unsigned base 128, least significant digit first.
    value = 0
    for p in range(6):
        octet = next(stream)
        value += (octet%128)*128**p
        if octet<128:
            require(p==0 or octet>0,"non-minimal encoding")
            return value
    raise ValueError("integer too long")


def refute(n,stream,rows):
    count = next(stream)
    require(1<=count<=2*n+1,"support size")
    a = [0]*(2*n)
    value = 0
    for _ in range(count):
        index = integer(stream)
        weight = integer(stream)
        require(index<len(rows) and 0<weight<=2**39,"reference or multiplier")
        c,positive,negative = rows[index]
        value += c*weight
        for j in positive:
            a[j] += weight
        for j in negative:
            a[j] -= weight
    require(not any(a) and value>=0,"no strict contradiction")
    return count


def walk(n,sys,stream,prefix,words,delegations):
    rows,heights,add = sys
    require(len(prefix)==len(words),"prefix")
    for digit,w in zip(prefix,words,strict=True):
        rows += add(w,ABC.index(digit))
    # All children are scheduled here. There is no leaf or arity count
    # from a trusted external source. Child contexts cannot mutate siblings.
    tasks = [(prefix,words,rows)]
    depth = branches = leaves = terms = frontier = 0
    while tasks:
        path,ancestry,active = tasks.pop()
        depth = max(depth,len(path))
        require(depth<=80 and len(active)<=1200,"shape")
        token = next(stream)
        if token==ord("L"):
            terms += refute(n,stream,active)
            leaves+=1
        elif token==ord("F"):
            require(delegations is not None and len(path)==DEPTH[n] and path not in delegations,
                    "invalid delegation")
            delegations[path] = ancestry
            frontier+=1
        else:
            require(token==ord("B"),"instruction")
            w = integer(stream)
            branches+=1
            for i in reversed(range(len(heights(w)))):
                tasks.append((path+ABC[i],ancestry+(w,),active+add(w,i)))
    return dict(branches=branches,leaves=leaves,terms=terms,frontier=frontier,max_depth=depth)


def parse(n,sys,binary,front,keys=None):
    stream = iter(binary)
    try:
        if keys is None:
            result = walk(n,sys,stream,"",(),front)
        else:
            result = {k:walk(n,sys,stream,k,front[k],None) for k in keys}
    except StopIteration as exc:
        raise ValueError("truncated certificate") from exc
    require(next(stream,None) is None,"trailing data")
    return result

def controls(n,sys):
    faults = {
        "missing root": (b"","truncated"),
        "truncated weight": (b"L\x01\x01\x81","truncated"),
        "foreign tag": (b"X","instruction"),
        "premature split": (b"F","invalid delegation"),
        "word outside cube": (b"B\x80\x20","word out of range"),
        "word overflow": (b"B"+b"\xff"*6,"integer too long"),
        "empty sum": (b"L\0","support size"),
        "noncanonical": (b"L\x01\x80\0\x01","non-minimal"),
        "inactive row": (b"L\x01\xff\x7f\x01","reference"),
        "zero weight": (b"L\x01\x01\0","multiplier"),
        "huge weight": (b"L\x01\0"+b"\x80"*5+b"\x11","multiplier"),
        "variable survives": (b"L\x01\x01\x01","no strict contradiction"),
        "constant below zero": (b"L\x01\0\x01","no strict contradiction")}
    for name,(bad,msg) in faults.items():
        try:
            parse(n,sys,bad,{})
        except ValueError as exc:
            require(msg in str(exc),name,"unexpected rejection",str(exc))
        else:
            raise ValueError((name,"not rejected"))
    return len(faults)


def certificate(path,info):
    with gzip.open(path,"rb") as src:
        data = src.read(info["bytes"]+1)
    require(len(data)==info["bytes"] and digest(data)==info["stream_sha256"],"raw data",path.name)
    return data


def check(n,folder,source,top_only):
    sub = "n11full" if n==11 else f"n{n}"
    logs = (source or HERE.parent/("stream12" if n==12 else "stream"))/sub
    meta = read_json(folder/f"{n}.json")
    old = read_json(logs/"root.json")
    setup = read_json(logs/"setup.json")
    require(digest((logs/"setup.json").read_bytes())==old["setup_sha256"] and
            setup["hashes"]["producer.cpp"]==meta["producer_source_sha256"] and
            setup["depth"]==DEPTH[n] and setup["n"]==n,"setup",n)
    sys = system(n)
    count = controls(n,sys)
    front = {}
    top = certificate(folder/f"{n}-top.gz",meta["parts"]["top"])
    header = parse(n,sys,top,front)
    require(header==old["root"] and header["frontier"]==len(front)==JOBS[n],"root",n)
    actual = "".join(k+" "+" ".join(map(str,v))+"\n" for k,v in front.items()).encode("ascii")
    require(actual==(logs/"manifest.txt").read_bytes() and
            digest(actual)==old["manifest_sha256"]==meta["manifest_sha256"],"frontier",n)
    for blob,msg in ((top+b"F","trailing data"), (top[:-1],"truncated")):
        try:
            parse(n,sys,blob,{})
        except ValueError as exc:
            require(msg in str(exc),msg,"unexpected failure",str(exc))
            count+=1
        else:
            raise ValueError("accepted corrupt tree")
    keys = sample(n,actual.splitlines())
    require(keys==meta["keys"],"sample selection",n)
    out = dict(n=n,top=header,manifest=digest(actual),selected=keys,rejected=count)
    if not top_only:
        data = certificate(folder/f"{n}-pair.gz",meta["parts"]["pair"])
        out["sample"] = parse(n,sys,data,front,keys)
    return out


def match(report,source):
    n = report["n"]
    sub = "n11full" if n==11 else f"n{n}"
    logs = (source or HERE.parent/("stream12" if n==12 else "stream"))/sub
    complete = read_json(logs/"replay.json")
    require(complete["complete"] and complete["verified"]==complete["required"]==JOBS[n]
            and complete["manifest_sha256"]==report["manifest"] and complete["root"]==report["top"],
            "complete replay",n)
    journal = (logs/"verified.jsonl").read_bytes()
    require(digest(journal)==complete["journal_sha256"],"journal",n)
    selected = {}
    for line in journal.splitlines():
        k,row = json.loads(line)
        if k in report["selected"]:
            require(k not in selected,"repeated sample key")
            selected[k] = row
    require(selected==report["sample"],"subtree disagreement",n)


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--input",type=Path,default=HERE)
    ap.add_argument("--live",type=Path,help="Override location of original replay logs")
    ap.add_argument("--top",action="store_true",help="Check all delegations but no subtrees")
    ap.add_argument("--match",action="store_true",help="Also compare against completed logs")
    ap.add_argument("--recorded",type=Path,help="Compare with this saved JSON report")
    args = ap.parse_args()
    require(not(args.top and args.match),"--match requires subtrees")
    answers = []
    for n in range(8,13):
        ans = check(n,args.input,args.live,args.top)
        if args.match:
            match(ans,args.live)
        answers.append(ans)
    if args.recorded:
        reference = read_json(args.recorded)
        if args.top:
            for x in reference:
                x.pop("sample")
        require(answers==reference,"record mismatch")
    print(json.dumps(answers,sort_keys=True,indent=2))
