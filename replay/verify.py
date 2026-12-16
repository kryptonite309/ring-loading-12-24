"""Portable checks for one extracted manuscript. Standard library only."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
from shutil import copytree
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
CODE = HERE / "code"


def need(ok, *msg):
    if not ok:
        raise ValueError(msg)


def hashfile(p):
    with p.open("rb") as f:
        h = sha256()
        for buf in iter(lambda: f.read(1 << 20), b""):
            h.update(buf)
        return h.hexdigest()


def integrity():
    table = {}
    for line in (HERE / "MANIFEST.sha256").read_text("ascii").splitlines():
        key = line[66:]
        p = HERE / key
        need(key not in table and p.resolve().is_relative_to(HERE) and p.is_file() and
             not p.is_symlink() and line[64:66] == "  ", key)
        table[key] = line[:64]
        need(hashfile(p) == line[:64], "Content changed", key)
    files = {p.relative_to(HERE).as_posix() for p in HERE.rglob("*") if p.is_file()}
    need(files == set(table) | {"MANIFEST.sha256"}, "Check an unmodified extraction",
         sorted(files ^ (set(table) | {"MANIFEST.sha256"}))[:8])
    print("PASS", len(table), "files, sha256", hashfile(HERE/"MANIFEST.sha256"), flush=True)


def run(cwd, program, *args, equal=None, output=None):
    if program.endswith(".py"):
        cmd = [sys.executable, "-X", "utf8", "-B", program, *map(str, args)]
    else:
        cmd = [program, *map(str, args)]
    start = time.monotonic()
    proc = subprocess.run(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                          env={**os.environ, "PYTHONUTF8": "1", "PYTHONDONTWRITEBYTECODE": "1",
                               "PYTHONOPTIMIZE": "0"})
    need(proc.returncode == 0, program, proc.returncode, proc.stderr[-1000:], proc.stdout[-500:])
    b = proc.stdout.replace(b"\r\n", b"\n")
    if equal:
        ref = (cwd / equal).read_bytes().replace(b"\r\n", b"\n")
        if equal.endswith(".json"):
            need(json.loads(b) == json.loads(ref), program, equal)
        else:
            need(b == ref, program, equal, b[-100:])
    if output:
        (cwd / output).write_bytes(b)
    print("PASS", cwd.name, Path(program).name, *args, "%.2fs" % (time.monotonic()-start),
          "stdout-sha256", sha256(b).hexdigest(), flush=True)
    return b


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("mode", nargs="?", default="files", choices=MODES)
    a = cli.parse_args()
    need(__debug__, "Do not use python -O")
    integrity()
    if a.mode != "files":
        with tempfile.TemporaryDirectory(prefix="research-") as td:
            work = Path(td) / "code"
            copytree(CODE, work)
            checks(work, a.mode)
        integrity()
    print("PASS", a.mode)


def formal_records(d, expected, number):
    import re
    rows = (d/"audit/inputs.sha256").read_text("utf-8").splitlines()
    need(len(rows) == len(set(line[66:] for line in rows)) == number, "input manifest")
    for line in rows:
        need(hashfile(d/line[66:]) == line[:64], line[66:])
    x = d/"external"
    r = json.loads((x/"receipt.json").read_bytes())
    c = json.loads((x/"checker.json").read_bytes())
    need(r["manifest"] == hashfile(d/"audit/inputs.sha256"), "manifest binding")
    for k, name in [("statements_sha256","statements.txt"), ("replay_sha256","replay.py"),
                    ("checker_config_sha256","checker.json")]:
        need(r[k] == hashfile(x/name), k)
    need(r["roots"] == c["pp_declars"] == expected, "roots")
    names = re.findall(r"^theorem ([^\s:]+)", (x/"statements.txt").read_text("utf-8"), re.M)
    need(sorted(names) == sorted(expected), "printed names")
    need(c["unpermitted_axiom_hard_error"] is True and
         c["permitted_axioms"] == r["permitted_axioms"] == ["propext", "Classical.choice", "Quot.sound"],
         "axiom policy")
    need(r["kernel_replay"] and "replaying Verify with --fresh" in (x/"kernel.log").read_text("utf-8"), "kernel")
    need((x/"nanoda.log").read_text("utf-8").strip() ==
         f'Checked {r["declarations"]} declarations with no errors', "Nanoda")
    for tag in ("forbidden","incorrect"):
        neg = r["negative_controls"][tag]
        need(neg["status"] != 0 and neg["diagnostic"] in (x/(tag+".log")).read_text("utf-8"), tag)
    print("PASS", number, "inputs and recorded checks for",len(names),"roots", flush=True)


MODES = ("files", "examples", "proofs", "records", "formal", "generate", "controls", "scalar", "slices")
ROOTS = [
    "C95.Ring.sequence_six_iff",
    "C95.Ring.sequence_seven_iff",
    "C95.Ring.peak_boundary",
    "C95.Ring.edge_boundary",
    "C95.Ring.peak_four_to_thirteen",
    "C95.Ring.peak_fourteen_to_fifteen",
    "C95.Ring.PeakBoundAt.sixteen",
    "C95.Ring.PeakBoundAt.twentyFour",
    "C95.Ring.Lower.Graph14.optimal_count",
    "C95.Ring.Lower.Graph16.optimal_count",
    "C95.Ring.Lower.Graph24.optimal_count",
    "C95.Ring.Lower.realization24"
]
ROOTS8 = [
    "C95.Ring.sequence_eight_iff",
    "C95.Ring.edge_sixteen_to_seventeen",
    "C95.Ring.peak_sixteen_to_seventeen",
    "C95.Ring.prefix_eight"
]
STRICT = [
    "C95.Cert.Strict.open_witness",
    "C95.Cert.Strict.contraction",
    "C95.Cert.Strict.strict_witness",
    "C95.Cert.Strict.dual_sound",
    "C95.Cert.Strict.cover_sound",
    "C95.Cert.Strict.from_plain",
    "C95.Cert.Strict.from_short",
    "C95.Cert.Strict.through_eleven",
    "C95.Cert.Strict.through_twelve",
    "C95.Cert.Strict.obstruction",
    "C95.Cert.Strict.first_plateau",
    "C95.Cert.Strict.second_plateau"
]
LAST = 12


def read(p):
    return json.loads(p.read_bytes())


def examples(w):
    d = w/"independent"
    g = d/"graphs"
    p = d/"palettes"
    run(w/"continuous","miniature.py")
    run(w/"hard","blocks.py")
    run(g,"rings.py",equal="summary.json")
    run(g,"full.py",equal="full.json")
    (p/"rings.py").write_bytes((g/"rings.py").read_bytes())
    run(p,"rings.py",equal="alternate.json")
    run(p,"exact.py",equal="exact.json")


def proofs(w):
    d = w/"independent"
    p = d/"palettes"
    run(d/"small","smallcheck.py",equal="summary.json")
    for src,ref in [("rankcheck","ranks"),("unique","unique"),("locus","locus"),
                    ("second","second"),("boxcover","boxes"),("allboxes","allboxes")]:
        run(p,src+".py",equal=ref+".json")
    for name in ("rank_replay","rank_negative","box_replay"):
        run(w/"prior",name+".py",equal=name+".json")


def trees(w):
    d = w/"independent"
    c = w/"continuous"
    for n in range(8,13):
        a = c/"evidence"/("n11-full" if n==11 else f"n{n}")
        s = d/("stream12" if n==12 else "stream")
        b = s/("n11full" if n==11 else f"n{n}")
        yield n,a,s,b


def slices(w,top=False):
    s = w/"independent/slices"
    flags = ["--top"] if top else ["--match"]
    data = json.loads(run(s,"audit.py",*flags,"--recorded","results.json"))
    need([d["top"]["frontier"] for d in data]==[192,1083,2367,17570,203538] and
         sum(d["rejected"] for d in data)==75,"reference coverage")
    if not top:
        need(all(len(d["sample"])==2 for d in data),"incomplete sample")


def records(w):
    if LAST==12:
        slices(w,top=True)
        shape = json.loads(run(w/"independent","tree_shape.py",equal="tree_shape.json"))
        need(shape["status"]=="PASS" and shape["checked_jobs"]==224750 and
             shape["rejected"]==50,"structural tests")
    import importlib.util
    c = w/"continuous"
    run(c,"audit.py","--through",11,"--check","evidence/through11.json")
    if sys.platform.startswith("linux"):
        for last in sorted({11,LAST}):
            run(c,"ledger.py","--through",last,"--check",f"evidence/ledger{last}.json")
        if LAST==12:
            run(c,"twelve.py","evidence/n12","--audit",equal="evidence/n12/proof.json")
    for n,a,s,b in trees(w):
        if n>LAST:
            continue
        src = a/("compact.cpp" if n==12 else "search.cpp")
        gen = (s/"early" if n<=10 else s)/"emit.py"
        setup = read(b/"setup.json")
        mod = importlib.util.spec_from_file_location("untrusted_emitter", gen)
        obj = importlib.util.module_from_spec(mod)
        mod.loader.exec_module(obj)
        inputs = {p.name:hashfile(p) for p in [src,gen,s/"check.cpp",s/"replay.py"]}
        need(inputs==setup["inputs"] and hashfile(src)==read(a/"meta.json")["source_sha256"],
             "input sources",n)
        need(sha256(obj.instrument(src).encode()).hexdigest()==setup["hashes"]["producer.cpp"] and
             inputs["check.cpp"]==setup["hashes"]["checker.cpp"],"compiled source hashes",n)
        need(setup["n"]==n and setup["requires_lower_length"]==(n>8) and
             setup["depth"]==read(a/"meta.json")["depth"]==[3,4,4,5,6][n-8] and
             setup["ratio"]==("9/8" if n==12 else "11/10"),"options",n)
        out = json.loads(run(s,"compare.py",a,b,equal=f"n{n}-comparison.json"))
        need(out["verified"]==[192,1083,2367,17570,203538][n-8],"job count",n)
        rep = read(b/"replay.json")
        need(rep["n"]==n and rep["verified"]==rep["root"]["frontier"] and
             out["max_depth"]==read(a/"proof.json")["depth"]+1,"depth",n)
        bound = {k:rep[k] for k in ("root","manifest_sha256","setup_sha256")}
        need(read(b/"root.json")==bound,"split record",n)
        print("PASS",n,out["verified"],"shards",out["leaves"],"terminal nodes",flush=True)
    formal_records(w/"finite-combined",ROOTS,52)
    a,b = w/"finite-combined",w/"strict-formal"
    formal_records(b,STRICT,29)
    base = [k[66:] for k in (a/"audit/inputs.sha256").read_text("ascii").splitlines()]
    for line in (b/"audit/inputs.sha256").read_text("ascii").splitlines():
        k = line[66:]
        if k not in base or k in ("Verify.lean","C95.lean"):
            continue
        tail = (b/"Rotate.txt").read_bytes() if k=="C95/FiniteNormalize.lean" else b""
        need((a/k).read_bytes()+tail==(b/k).read_bytes(),"shared input",k)
    for k in ("small/proof6.gz","small/proof7.gz","graphs/rings.json","graphs/summary.json"):
        need(hashfile(a/"independent"/k)==hashfile(w/"independent"/k),"shared data",k)
    if (HERE/"paper").is_dir():
        run(w/"independent","table_audit.py","--paper",HERE/"paper",equal="table_audit.json")
    print("Recorded work only. Regenerate the larger proofs with independent/recompute.py.",flush=True)


def formal(w):
    from shutil import copyfile
    out = w.parent/"assembled"
    x = w/"eight-formal"
    run(x,"assemble.py",out)
    for name in ("receipt.json","statements.txt","kernel.log","nanoda.log","forbidden.log","incorrect.log"):
        copyfile(x/"external"/name,out/"external"/name)
    formal_records(out,ROOTS8,149)


def generate(w):
    import gzip
    d = w/"independent"
    p = d/"palettes"
    s = d/"small"
    inputs = [s/f"proof{i}.gz" for i in (6,7,8)] + [p/(n+".gz") for n in ("unique","ranks","locus","second")]
    for f in inputs:
        f.rename(f.with_suffix(".ref"))
    run(s,"make.py")
    run(p,"rankmake.py")
    for k in ("unique","locus","second"):
        run(p,k+".py","--make",equal=k+".json")
    for f in inputs:
        need(gzip.decompress(f.read_bytes())==gzip.decompress(f.with_suffix(".ref").read_bytes()),
             "different regenerated proof",f.name)
    print("PASS regenerated all seven proof streams",flush=True)


def controls(w):
    c = w/"continuous"
    d = w/"independent"
    outputs = []
    for n,a,s,b in trees(w):
        src = a/("compact.cpp" if n==12 else "search.cpp")
        dest = w.parent/f"trial{n}"
        run(s,"replay.py",n,dest,"--source",src,"--workers",1,"--depth",[3,4,4,5,6][n-8],
            "--sample",1,"--batch",1)
        if n<=LAST:
            need(hashfile(dest/"manifest.txt")==hashfile(b/"manifest.txt"),"frontier",n)
            trial = json.loads((dest/"verified.jsonl").read_text())
            need(trial in (json.loads(t) for t in (b/"verified.jsonl").read_text().splitlines()),
                 "trial shard",n)
        outputs.append(dest)
        if n>=11:
            cmd = read(a/"meta.json")["command"]
            need(cmd[0]=="g++" and cmd[-3:]==[src.name,"-o","run"],"compiler",n)
            run(a,*cmd)
    run(d,"mutate.py",*outputs,equal="mutate.json")
    data = json.loads(run(d,"row_audit.py",equal="row_audit.json"))
    need([sum(t[k] for t in data) for k in ("root_rows","words","actions","child_rows")]==
         [302,7936,44288,271616],"direct cut reconstruction")
    run(c,"controls.py","--check","evidence/controls.json")
    run(c,"miniature.py","--capture",equal="evidence/miniature.json")


def scalar(w):
    c = w/"continuous"
    for name,opt in [("scalar",[]),("ubsan",["--sanitize"])]:
        got = json.loads(run(c,"scalar.py",*opt))
        ref = read(c/"evidence"/(name+".json"))
        got.pop("compiler")
        ref.pop("compiler")
        need(got==ref,name)


def checks(w,mode):
    if mode in ("generate","controls","scalar"):
        need(sys.platform.startswith("linux"), "use Linux for native reruns")
    {"examples":examples, "proofs":proofs, "records":records, "formal":formal,
     "generate":generate, "controls":controls, "scalar":scalar, "slices":slices}[mode](w)


if __name__=="__main__":
    main()
