"""Regenerate every stored top certificate and the selected whole subtrees.
Run under Linux or WSL in a new output directory. See the separate reader.
"""
import argparse
import gzip
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path
import subprocess as sp
from selection import sample

HERE = Path(__file__).resolve().parent
I = HERE.parent
E = I.parent/"continuous/evidence"


def digest(b):
    return sha256(b).hexdigest()


def need(p,*why):
    if not p:
        raise ValueError(why)


def build(n,out,live):
    folder = I/("stream12" if n==12 else "stream")
    name = "n11full" if n==11 else f"n{n}"
    home = (live or folder)/name
    src = E/("n11-full" if n==11 else name)/("compact.cpp" if n==12 else "search.cpp")
    emit = folder/("early/emit.py" if n<11 else "emit.py")
    cfg = json.loads((home/"setup.json").read_bytes())
    for path in [src,emit]:
        need(cfg["inputs"][path.name]==digest(path.read_bytes()),"wrong source",n,path.name)
    spec = spec_from_file_location("producer_recipe",emit)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    work = out/f"build{n}"
    work.mkdir()
    source = module.instrument(src).encode()
    need(digest(source)==cfg["hashes"]["producer.cpp"],"wrong producer",n)
    (work/"producer.cpp").write_bytes(source)
    # Use the same search flags as this data set. A different architecture,
    # compiler or tie-breaking rule can generate another valid proof.
    flags = ["-std=c++20","-O3","-march=native","-Wall","-Wextra","-ffp-contract=off"]
    if n==12:
        flags.append("-mprefer-vector-width=512")
    flags.append(f"-DCOUNT={n}")
    need(cfg["cflags"]==flags,"unexpected flags",cfg["cflags"])
    sp.run(["g++",*flags,"producer.cpp","-o","produce"],cwd=work,check=True)
    cmd = ["./produce"]
    if n==12:
        cmd.extend(["--num","45","--den","40","--slack","1"])
    cmd.extend(["--strategy","1","--tie","0"])
    if n>8:
        cmd.append("--contract")
    root = json.loads((home/"root.json").read_bytes())
    raw = (home/"manifest.txt").read_bytes()
    need(digest(raw)==root["manifest_sha256"],"manifest",n)
    lines = raw.splitlines()
    keys = sample(n,lines)
    print(n,keys,flush=True)
    (work/"keys.txt").write_bytes("".join(k+"\n" for k in keys).encode("ascii"))
    parts = {}
    for title,args in [("top",["--split",str(cfg["depth"]),"jobs.txt"]),
                       ("pair",["--batch","keys.txt"])]:
        target = out/f"{n}-{title}.gz"
        h = sha256()
        total = 0
        with sp.Popen(cmd+args,cwd=work,stdout=sp.PIPE) as p, target.open("xb") as f:
            with gzip.GzipFile(filename="",fileobj=f,mode="wb",compresslevel=6,mtime=0) as z:
                for data in iter(lambda:p.stdout.read(1<<20),b""):
                    h.update(data)
                    z.write(data)
                    total+=len(data)
            need(p.wait()==0 and total>0,"producer failed",n,title)
        parts[title] = dict(bytes=total,stream_sha256=h.hexdigest())
        if title=="top":
            need((work/"jobs.txt").read_bytes().splitlines()==[t.split()[0] for t in lines],"job order",n)
    return dict(producer_source_sha256=digest(source),manifest_sha256=digest(raw),keys=keys,parts=parts)


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("output",type=Path)
    ap.add_argument("--live",type=Path,help="Override location of original replay logs")
    args = ap.parse_args()
    args.output.mkdir(parents=True,exist_ok=False)
    for n in range(8,13):
        record = build(n,args.output,args.live)
        (args.output/f"{n}.json").write_text(json.dumps(record,indent=2)+"\n",encoding="ascii")
        print(n,[v["bytes"] for v in record["parts"].values()],flush=True)
