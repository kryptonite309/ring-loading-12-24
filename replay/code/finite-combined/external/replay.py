"""Check the frozen Lean sources, export selected roots and give them to Nanoda.

Run in a fresh project with the locked dependencies available. The destination
must not exist. Neither the large export nor the damaged export is distributed.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
from shutil import which
from subprocess import run, PIPE, STDOUT

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
MANIFEST = ROOT / "audit/inputs.sha256"
LOCK = "b3075f16243e0ccd2c51f3d8506301f0e3d4ac659b9907ced6618d5750ed55c4"
NAMES = [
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
ENTRY = "C95"
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]


def need(ok, message):
    if not ok:
        raise RuntimeError(str(message))


def digest(p):
    h = sha256()
    with p.open("rb") as f:
        for b in iter(lambda: f.read(1024 * 1024), b""):
            h.update(b)
    return h.hexdigest()


def check_inputs():
    need(digest(MANIFEST) == LOCK, "Manifest changed")
    lines = MANIFEST.read_text(encoding="utf-8").splitlines()
    files = {line[66:]: line[:64] for line in lines}
    need(len(files) == len(lines), "Duplicate input")
    for k, v in files.items():
        need(digest(ROOT / k) == v, k)
    sources = {p.relative_to(ROOT).as_posix() for p in (ROOT/"C95").rglob("*.lean")}
    need(sources == {k for k in files if k.startswith("C95/") and k.endswith(".lean")}, "Module inventory")
    config = json.loads((HERE/"checker.json").read_text(encoding="utf-8"))
    need(config == dict(export_file_path="proof.ndjson", use_stdin=False,
                        permitted_axioms=AXIOMS, unpermitted_axiom_hard_error=True,
                        nat_extension=True, string_extension=True, pp_declars=NAMES,
                        pp_output_path="statements.txt", pp_to_stdout=False,
                        print_success_message=True), "Checker configuration")
    return config


def logged(w, name, cmd, cwd=ROOT):
    a = run(cmd, cwd=cwd, stdout=PIPE, stderr=STDOUT)
    (w / name).write_bytes(a.stdout)
    need(a.returncode == 0, (cmd, a.returncode, a.stdout[-800:]))
    return a.stdout.decode("utf-8")


def damage(p, q):
    # Change just the final theorem's proof reference to its own type.
    # Keep the JSON well formed and preserve all prior declaration records.
    with p.open("rb") as src, q.open("xb") as dst:
        src.seek(-8192, 2)
        last = src.read().splitlines()[-1]
        tail = len(last) + 1
        size = src.tell() - tail
        src.seek(size)
        need(src.read() == last + b"\n", "Unexpected line ending")
        src.seek(0)
        while size:
            b = src.read(min(1024 * 1024, size))
            need(b, "Unexpected EOF")
            dst.write(b)
            size -= len(b)
        row = json.loads(last)
        t = row["thm"]
        need(t["value"] != t["type"], "Unchanged proof")
        before = t["value"]
        t["value"] = t["type"]
        dst.write(json.dumps(row, separators=(",", ":")).encode() + b"\n")
    return {"last_theorem_id": t["name"], "before": before, "after": t["type"]}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("destination", type=Path)
    ap.add_argument("--kernel", action="store_true", help="Also replay Verify in a fresh Lean environment")
    a = ap.parse_args()
    config = check_inputs()
    out = a.destination.resolve()
    out.mkdir(parents=True, exist_ok=False)
    tools = {name: digest(Path(which(name))) for name in ["leanexport", "nanoda_bin", "leanchecker"]}
    version = logged(out, "nanoda-version.log", ["nanoda_bin", "-h"]).splitlines()[0]
    need(version.endswith(" 0.4.17"), version)
    lean = logged(out, "lean-version.log", ["lake", "env", "lean", "--version"]).strip()
    need("4.36.0" in lean, lean)
    logged(out, "build.log", ["lake", "build"])
    ver = logged(out, "verify.log", ["lake", "env", "lean", "-o", ".lake/build/lib/lean/Verify.olean", "Verify.lean"])
    need("sorry" not in ver and "warning:" not in ver, ver[:600])
    if a.kernel:
        s = logged(out, "kernel.log", ["lake", "env", "leanchecker", "--fresh", "-v", "Verify"])
        need("replaying Verify with --fresh" in s, "No kernel replay")
    proof = out/"proof.ndjson"
    with proof.open("xb") as f:
        run(["lake", "env", "leanexport", ENTRY, "--", *NAMES], cwd=ROOT, stdout=f, check=True)
    with proof.open("rb") as f:
        meta = json.loads(next(f))["meta"]
        lines = 1 + sum(1 for _ in f)
    need(meta["format"]["version"] == "3.1.0" and meta["lean"]["version"] == "4.36.0", meta)
    dest = out / "statements.txt"
    dest.touch()
    ok = logged(out, "nanoda.log", ["nanoda_bin", str(HERE/"checker.json")], out)
    m = re.fullmatch(r"Checked ([0-9]+) declarations with no errors", ok.strip())
    need(m, ok[:400])
    rendered = dest.read_text(encoding="utf-8")
    need(sorted(re.findall(r"^theorem ([^\s:]+)", rendered, flags=re.M)) == sorted(NAMES), "Missing statement")
    bad = damage(proof, out/"incorrect.ndjson")
    # A nonzero exit by itself is not counted as a successful control.
    for key, pattern in (("forbidden", 'unpermitted axiom "propext"'),
                         ("incorrect", "assertion failed: self.def_eq(u, v)")):
        c = dict(config, pp_output_path=key+".txt")
        (out/c["pp_output_path"]).touch()
        if key == "forbidden":
            c["permitted_axioms"] = AXIOMS[1:]
        else:
            c["export_file_path"] = "incorrect.ndjson"
        (out/(key+".json")).write_text(json.dumps(c), encoding="utf-8")
        test = run(["nanoda_bin", key+".json"], cwd=out, stderr=STDOUT, stdout=PIPE)
        (out/(key+".log")).write_bytes(test.stdout)
        need(test.returncode != 0 and pattern in test.stdout.decode("utf-8"), (key, test.returncode, test.stdout[:300]))
        bad[key] = dict(status=test.returncode, diagnostic=pattern)
    check_inputs()
    result = dict(manifest=LOCK, lean=lean, checker=version, tool_sha256=tools,
                  kernel_replay=a.kernel, entry=ENTRY, roots=NAMES, permitted_axioms=AXIOMS,
                  export_meta=meta, lines=lines, bytes=proof.stat().st_size, export_sha256=digest(proof),
                  declarations=int(m[1]), statements_sha256=digest(dest), negative_controls=bad,
                  checker_config_sha256=digest(HERE/"checker.json"), replay_sha256=digest(Path(__file__)))
    (out/"receipt.json").write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8")
    print("PASS", ENTRY, result["declarations"], result["export_sha256"], "kernel", a.kernel,
          "both controls rejected")


if __name__ == "__main__":
    main()
