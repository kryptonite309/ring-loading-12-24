"""Bounded-memory deterministic shards for the conditional length-twelve search."""
from concurrent.futures import ThreadPoolExecutor, as_completed
from contextlib import nullcontext
from hashlib import sha256
from pathlib import Path
from threading import BoundedSemaphore
from time import monotonic
import argparse
import json
import os
import platform
import random
import resource
import subprocess
from driver import report, fingerprint, save, CFLAGS

if not __debug__:
    raise RuntimeError("Use assertions")
HERE = Path(__file__).resolve().parent
OPTS = ["--num","45","--den","40","--slack","1","--contract","--strategy","1"]
ROOT = dict(m=12, target="45/40", contraction=1, slack=1, full=0, anchored=0, tie=0, strategy=1)
COLUMNS = ("nodes", "leaves", "add", "pivots", "depth", "rows")
DEPTH = 6


def tally(top, data):
    result = dict(ROOT, shards=len(data), split_depth=DEPTH, root=top)
    for i, name in enumerate(COLUMNS):
        values = (row[i] for row in data.values())
        result[name] = top[name]+sum(values) if i<4 else max(top[name],max(values,default=0))
    result["find"] = result["nodes"]
    result["shard_sha256"] = sha256(b"".join(
        line(code, data[code]) for code in sorted(data))).hexdigest()
    return result


def line(key, row):
    return (" ".join((key, *map(str,row)))+"\n").encode("ascii")


def load_data(home, jobs):
    data = {}
    log = home/"closed.tsv"
    if log.exists():
        prev = log.read_bytes()
        if prev and not prev.endswith(b"\n"):
            raise ValueError("Partial final record. Preserve the old journal before removing its incomplete tail.")
        for s in prev.splitlines():
            raw=s.decode("ascii").split()
            assert len(raw)==1+len(COLUMNS)
            key=raw[0]
            assert key in jobs and key not in data
            info = tuple(map(int,raw[1:]))
            assert all(v>=0 for v in info) and min(info[0:2])>=1
            assert DEPTH <= info[4] < 80 and info[5] <= 1152
            data[key]=info
    return data


def collect(home, verify):
    p = (home/"paths.txt").read_bytes()
    jobs = p.decode("ascii").splitlines()
    assert jobs and jobs==sorted(set(jobs)) and all(len(k)==DEPTH for k in jobs)
    top = json.loads((home/"top.json").read_bytes())
    assert top["completed"]==3 and top["depth"]<DEPTH
    assert all(top[k]==v for k,v in ROOT.items())
    data = load_data(home, set(jobs))
    assert len(data)==len(jobs)
    result=tally(top,data)
    result.update(paths_sha256=sha256(p).hexdigest(), source_sha256=fingerprint(home/"compact.cpp"))
    if verify:
        assert result==json.loads((home/"proof.json").read_bytes())
    return result


def cert_batch(home, index, codes):
    part = home/f"batch-{index}.txt"
    part.write_bytes("".join(k+"\n" for k in codes).encode("ascii"))
    proc = subprocess.run(["./run",*OPTS,"--batch",part.name],cwd=home,capture_output=True,text=True)
    if proc.returncode:
        (home/f"failure-{index}.txt").write_text(proc.stdout+"\n"+proc.stderr)
        raise RuntimeError((index, proc.returncode, proc.stderr))
    result=[]
    for s in proc.stdout.splitlines():
        d=report(s)
        assert all(d[k]==v for k,v in ROOT.items()) and d["completed"]==2
        result.append((d["part"],tuple(d[k] for k in COLUMNS)))
    assert [c for c,r in result]==codes
    part.unlink()
    return result


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("home",type=Path)
    p.add_argument("--threads",type=int,default=8,choices=range(1,13))
    p.add_argument("--until",type=Path)
    p.add_argument("--reduced",type=int,default=4,choices=range(1,13))
    p.add_argument("--sample",type=int,default=0)
    p.add_argument("--batch",type=int,default=5)
    p.add_argument("--audit",action="store_true")
    args=p.parse_args()
    assert args.batch>=1 and args.sample>=0
    limit=700*(1<<20)
    resource.setrlimit(resource.RLIMIT_AS,(limit,limit))
    home=args.home.resolve()
    if args.audit:
        print(json.dumps(collect(home,True),sort_keys=True,indent=2))
        return
    home.mkdir(parents=True,exist_ok=True)
    source=home/"compact.cpp"
    if not source.exists():
        source.write_bytes((HERE/"compact.cpp").read_bytes())
    width = ["-mprefer-vector-width=512"] if platform.machine().lower() in ("x86_64","amd64","i686") else []
    cmd=["g++",*CFLAGS,*width,"-DCOUNT=12","compact.cpp","-o","run"]
    if not (home/"run").exists():
        subprocess.run(cmd,cwd=home,check=True)
    meta=dict(options=OPTS,command=cmd,depth=DEPTH,
              source_sha256=fingerprint(source),binary_sha256=fingerprint(home/"run"),
              columns=["code",*COLUMNS],
              compiler=subprocess.check_output(["g++","--version"],text=True).splitlines()[0])
    if (home/"meta.json").exists():
        assert meta==json.loads((home/"meta.json").read_bytes())
    else:
        save(home/"meta.json",meta)
    start=monotonic()
    top=report(subprocess.check_output(["./run",*OPTS,"--split",str(DEPTH),"paths.txt"],cwd=home,text=True))
    assert top["completed"]==3 and all(top[k]==v for k,v in ROOT.items())
    save(home/"top.json",top)
    jobs=(home/"paths.txt").read_text().splitlines()
    assert jobs==sorted(set(jobs)) and all(len(p)==DEPTH for p in jobs)
    data=load_data(home,set(jobs))
    random.Random(63491).shuffle(jobs)
    todo=[key for key in jobs if key not in data]
    if args.sample:
        todo=todo[:args.sample]
    print("scheduled",len(todo),"completed",len(data),"all",len(jobs),"threads",args.threads,flush=True)
    reduced=BoundedSemaphore(args.reduced)

    def task(j):
        busy=args.until is not None and not args.until.is_file()
        with (reduced if busy else nullcontext()):
            return cert_batch(home,j,todo[j:j+args.batch])

    initial=len(data)
    nodes=top["nodes"]+sum(row[0] for row in data.values())
    leaves=top["leaves"]+sum(row[1] for row in data.values())
    clock=-1
    pending=iter(range(0,len(todo),args.batch))
    with ThreadPoolExecutor(max_workers=args.threads) as pool, (home/"closed.tsv").open("ab") as log:
        futures=set()

        def fill():
            while len(futures)<2*args.threads:
                j=next(pending,None)
                if j is None:
                    break
                futures.add(pool.submit(task,j))

        fill()
        try:
            while futures:
                future=next(as_completed(futures))
                futures.remove(future)
                for code,row in future.result():
                    assert code not in data
                    log.write(line(code,row))
                    data[code]=row
                    nodes+=row[0]
                    leaves+=row[1]
                log.flush()
                elapsed=monotonic()-start
                if clock<0 or elapsed-clock>=20:
                    os.fsync(log.fileno())
                    print(f"progress {len(data)}/{len(jobs)} nodes {nodes} leaves {leaves} elapsed {elapsed:.2f}s",flush=True)
                    clock=elapsed
                fill()
        except BaseException:
            for future in futures:
                future.cancel()
            raise
    complete=len(data)==len(jobs)
    if complete:
        assert set(data)==set(jobs)
        del data
        save(home/"proof.json",collect(home,False))
    else:
        save(home/"sample.json",tally(top,data))
    print(f"finished={int(complete)} start={initial} nodes={nodes} leaves={leaves} elapsed={monotonic()-start:.3f} maxRSS_kib={resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss}",flush=True)


if __name__=="__main__":
    main()
