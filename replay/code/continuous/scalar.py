"""Reconstruct the length-twelve split and twenty complete paths without SIMD.

Run after these paths are complete. Options --sanitize adds GCC undefined-
behavior instrumentation. This is a portability test of a subset only.
"""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import json
import resource
import subprocess
from driver import report
from twelve import ROOT, OPTS, COLUMNS, DEPTH

HERE = Path(__file__).resolve().parent
PICKS = """313656 973025 996075 807003 a15827 838203 206931 930244 538424 424234
           705658 a78414 a11225 893340 198874 267327 373174 074102 925106 aa4525""".split()
if not __debug__:
    raise RuntimeError("Assertions required")


def run(home, sanitize):
    flags = ["-std=c++20", "-O3", "-ffp-contract=off", "-fno-tree-vectorize",
             "-U__AVX512VNNI__", "-DCOUNT=12", "-Wall", "-Wextra"]
    if sanitize:
        flags += ["-fsanitize=undefined", "-fno-sanitize-recover=all"]
    source = HERE/"compact.cpp"
    assert source.read_bytes()==(home/"compact.cpp").read_bytes()
    sample={}
    for record in (home/"closed.tsv").read_bytes().split(b"\n")[:-1]:
        key,*row=record.decode().split()
        if key in PICKS:
            assert key not in sample
            sample[key]=tuple(map(int,row))
    assert len(sample)==len(PICKS)==len(set(PICKS))
    with TemporaryDirectory(dir=HERE/"pilot") as temp:
        out=Path(temp)
        subprocess.run(["g++",*flags,str(source),"-o","scalar"],cwd=out,check=True)
        root=report(subprocess.check_output(["./scalar",*OPTS,"--split",str(DEPTH),"paths.txt"],
                                            cwd=out,text=True))
        assert root==json.loads((home/"top.json").read_bytes())
        frontier=(out/"paths.txt").read_bytes()
        assert frontier==(home/"paths.txt").read_bytes()
        (out/"parts.txt").write_text("".join(code+"\n" for code in PICKS))
        runs=subprocess.check_output(["./scalar",*OPTS,"--batch","parts.txt"],cwd=out,text=True)
        got=[report(s) for s in runs.splitlines()]
        assert [x["part"] for x in got]==PICKS
        for code, row in zip(PICKS,got):
            assert all(row[key]==val for key,val in ROOT.items())
            assert row["completed"]==2 and tuple(row[k] for k in COLUMNS)==sample[code]
    return dict(compiler=subprocess.check_output(["g++","--version"],text=True).splitlines()[0],
                flags=flags,source_sha256=sha256(source.read_bytes()).hexdigest(),
                paths_sha256=sha256(frontier).hexdigest(), root=root, codes=PICKS,
                sample_nodes=sum(r[0] for r in sample.values()),
                sample_leaves=sum(r[1] for r in sample.values()),
                sample_pivots=sum(r[3] for r in sample.values()))


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--home",type=Path,default=HERE/"evidence"/"n12")
    parser.add_argument("--sanitize",action="store_true")
    args=parser.parse_args()
    limit=900*(1<<20)
    resource.setrlimit(resource.RLIMIT_AS,(limit,limit))
    print(json.dumps(run(args.home,args.sanitize),indent=2,sort_keys=True))
