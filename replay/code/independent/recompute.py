"""Recompute an entire continuous bound on Linux in a fresh, persistent directory."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
from shutil import copyfile
import subprocess
import sys

HERE = Path(__file__).resolve().parent
C = HERE.parent/"continuous"
DEPTH = {8:3, 9:4, 10:4, 11:5, 12:6}


def need(ok, *message):
    if not ok:
        raise ValueError(message)


def read(p):
    return json.loads(p.read_bytes())


def digest(p):
    return sha256(p.read_bytes()).hexdigest()


def run(script, *args, capture=False):
    cmd = [sys.executable, "-X", "utf8", "-B", str(script), *map(str,args)]
    p = subprocess.run(cmd, check=True, stdout=subprocess.PIPE if capture else None,
                       env={**os.environ, "PYTHONOPTIMIZE":"0", "PYTHONDONTWRITEBYTECODE":"1"})
    if capture:
        return json.loads(p.stdout)


def restore_stream(n, work, source):
    d = HERE/("stream12" if n==12 else "stream")
    d0 = work/"checker-source"
    d0.mkdir(exist_ok=True)
    for key in ("check.cpp","emit.py","replay.py","compare.py"):
        p = d/"early"/key if key=="emit.py" and n<=10 else d/key
        if not (d0/key).exists():
            copyfile(p,d0/key)
        need(digest(p)==digest(d0/key),"checker input",key)
    if (d/("n11full" if n==11 else f"n{n}")/"setup.json").is_file():
        ref = read(d/("n11full" if n==11 else f"n{n}")/"setup.json")
        need(ref["inputs"]=={p.name:digest(p) for p in
                            (source,d0/"emit.py",d0/"check.cpp",d0/"replay.py")},"setup inputs")
    return d0


def compute(n, work, threads, resume, sample):
    need(__debug__ and sys.platform.startswith("linux"), "use Linux and Python assertions")
    need(not work.is_relative_to(HERE.parent.parent), "use a work directory outside the archive")
    need(sample>=0, "sample size")
    home = C/"evidence"/("n11-full" if n==11 else f"n{n}")
    name = "compact.cpp" if n==12 else "search.cpp"
    src = home/name
    need(digest(src)==read(home/"meta.json")["source_sha256"],"original source")
    lock = dict(n=n, source=digest(src), depth=DEPTH[n], runner=digest(Path(__file__)),
                driver=digest(C/"driver.py"), twelve=digest(C/"twelve.py"))
    if not resume:
        work.mkdir(parents=True,exist_ok=False)
        (work/"settings.json").write_text(json.dumps(lock,indent=2)+"\n",encoding="ascii")
    need(read(work/"settings.json")==lock,"changed inputs")
    build = restore_stream(n,work,src)
    a,b = work/"primary",work/"replay"
    a.mkdir(exist_ok=True)
    if not (a/name).exists():
        copyfile(src, a/name)
    need(digest(src)==digest(a/name),"primary source")
    if (a/"run").exists():
        need((a/"meta.json").is_file() and digest(a/"run")==read(a/"meta.json")["binary_sha256"],
             "use a new work directory if the earlier compilation was interrupted")
    args = [C/"twelve.py",a] if n==12 else [C/"driver.py",n,a,"--depth",DEPTH[n]]
    if 9<=n<=11:
        args.append("--contract")
    limited = ["--sample", sample] if sample else []
    run(*args,"--threads",threads,*limited)
    need(read(a/"top.json")==read(home/"top.json") and digest(a/"paths.txt")==digest(home/"paths.txt"),
         "different primary frontier")
    more = ["--resume"] if resume and b.exists() else []
    run(build/"replay.py",n,b,"--workers",threads,"--depth",DEPTH[n],
        "--source",src,"--batch",12 if n==12 else 32,*more,*limited)
    need((a/"paths.txt").read_text().splitlines()==
         [s.split()[0] for s in (b/"manifest.txt").read_text().splitlines()],"different replay frontier")
    if sample:
        print("SAMPLE ONLY. Run again with --resume and omit --sample for a complete comparison.")
        return
    actual = run(build/"compare.py",a,b,capture=True)
    stream = HERE/("stream12" if n==12 else "stream")
    ref = read(stream/f"n{n}-comparison.json")
    # A different order of committed batches changes the digest of the replay journal.
    keys = ("n","source","branches","leaves","terms","verified","manifest_sha256",
            "tree_agrees_on_every_prefix","max_depth")
    need(all(actual[k]==ref[k] for k in keys), "recorded counts differ",actual,ref)
    need(read(home/"proof.json")==read(a/"proof.json"), "per-shard primary digest or totals differ")
    original = stream/("n11full" if n==11 else f"n{n}")
    def standard(p):
        tab = {}
        with p.open("rt",encoding="ascii") as f:
            for row in f:
                k,rec = json.loads(row)
                need(k not in tab,"duplicate",k)
                tab[k] = rec
        return tab
    need(standard(original/"verified.jsonl")==standard(b/"verified.jsonl"),"replay differs by shard")
    (work/"comparison.json").write_text(json.dumps(actual,indent=2)+"\n",encoding="ascii")
    print("PASS",json.dumps(actual,sort_keys=True))


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("m", type=int, choices=DEPTH)
    p.add_argument("work",type=Path)
    p.add_argument("--threads",type=int,choices=range(1,9),default=2)
    p.add_argument("--resume",action="store_true")
    p.add_argument("--sample",type=int,default=0)
    a = p.parse_args()
    compute(a.m,a.work.resolve(),a.threads,a.resume,a.sample)
