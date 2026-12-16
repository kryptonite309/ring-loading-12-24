"""Rebuild every module and audit the exported statements. Python 3.10+."""
from pathlib import Path
from hashlib import sha256
import json
import os
import re
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent
AUDIT = ROOT / "audit"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
UPSTREAM = "0ee76f216c53c4cd90d702aaa38754e9ef5e5b3756680202655d0440e6299c92"
THREADS = int(os.environ.get("COMBINED_THREADS", "2"))
if not 1 <= THREADS <= 2:
    raise ValueError("COMBINED_THREADS must be 1 or 2")


def digest(p):
    return sha256(p.read_bytes()).hexdigest()


def checked_inputs():
    files = [ROOT / p for p in ("C95.lean", "Verify.lean", "lean-toolchain",
              "lakefile.toml", "lake-manifest.json", "verify.py")]
    files.extend((ROOT / "C95").glob("*.lean"))
    for folder in ("sources", "independent"):
        files.extend(p for p in (ROOT / folder).rglob("*") if p.is_file())
    actual = {p.relative_to(ROOT).as_posix(): digest(p) for p in sorted(files)}
    saved = {line[66:]: line[:64] for line in
             (AUDIT / "inputs.sha256").read_text().splitlines()}
    if actual != saved:
        raise ValueError("Input check failed for " + str([x for x in actual.keys() | saved.keys()
                                                         if actual.get(x) != saved.get(x)]))
    if actual["sources/SHA256SUMS"] != UPSTREAM:
        raise ValueError("Finite certificate manifest changed")
    for line in (ROOT / "sources/SHA256SUMS").read_text().splitlines():
        key = line[66:]
        if key == "rebuild.sh":
            key = "rebuild.sh.txt"
        if actual[key if key.startswith("C95/") else "sources/" + key] != line[:64]:
            raise ValueError("Finite input changed: " + key)
    return actual


def run(cmd, root, env):
    p = subprocess.run(cmd, cwd=root, env=env, text=True, encoding="utf8", capture_output=True)
    if p.returncode or p.stderr or "warning:" in p.stdout or "error:" in p.stdout:
        raise RuntimeError(str(cmd) + "\n" + p.stdout[:4000] + "\n" + p.stderr[:1000])
    return p.stdout


def regenerate(work, env):
    src = work / "sources"
    dest = src / "C95"
    dest.mkdir()
    for n in (6, 7):
        run([sys.executable, "-I", "-B", "build.py", str(n)], src, env)
    run([sys.executable, "-I", "-B", "generate.py", "--emit"], src, env)
    got = sorted(file.name for file in dest.glob("*.lean"))
    needed = sorted(f.name for f in (work / "C95").glob("*.lean") if
                    re.fullmatch(r"(?:Cases[67]|Instantiate[67]|Replay[67](?:Part\d+)?|"
                                 r"(?:Graph|Count)(?:14|16|24))\.lean", f.name))
    if not got or got != needed:
        raise ValueError("Generated module set differs")
    for name in got:
        if digest(dest / name) != digest(work / "C95" / name):
            raise ValueError("Regeneration mismatch: " + name)
    return got


def ordered_modules(work):
    order = []
    active = set()

    def visit(mod):
        if mod in order:
            return
        if mod in active:
            raise ValueError("Cyclic dependency: " + mod)
        active.add(mod)
        src = (work / (mod.replace(".", "/") + ".lean")).read_text(encoding="utf8")
        if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b", src):
            raise ValueError("Unexpected declaration or tactic: " + mod)
        for dep in re.findall(r"^(?:public )?import ([.\w]+)", src, re.M):
            if dep.startswith("C95."):
                visit(dep)
            elif not dep.startswith("Mathlib."):
                raise ValueError("Unexpected import " + dep)
        active.remove(mod)
        order.append(mod)

    visit("C95")
    if len(order) != 1 + len(list((work / "C95").glob("*.lean"))):
        raise ValueError("Unreachable module")
    return order


def inspect(work, env):
    tests = (work / "Verify.lean").read_text(encoding="utf8")
    names = re.findall(r"^#print axioms ([.\w]+)$", tests, re.M)
    if len(set(names)) != 86 or len(names) != 86:
        raise ValueError("Unexpected audit target list")
    raw = run(["lean", "-j", str(THREADS), "Verify.lean"], work, env)
    used = {}
    for name in names:
        result = re.search("'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", raw)
        if result:
            deps = sorted(x.strip() for x in result.group(1).split(",") if x.strip())
        elif f"'{name}' does not depend on any axioms" in raw:
            deps = []
        else:
            raise RuntimeError("Missing result for " + name)
        if not set(deps) <= ALLOWED:
            raise RuntimeError((name, deps))
        used[name] = deps
    return used


def main():
    before = checked_inputs()
    start = time.monotonic()
    if "LEAN_PATH" not in os.environ:
        raise RuntimeError("Run with lake env python3 -B verify.py or the project Lean launcher")
    env = dict(os.environ, LEAN_NUM_THREADS=str(THREADS), PYTHONOPTIMIZE="")
    external = []
    for token in env["LEAN_PATH"].split(os.pathsep):
        if token:
            path = Path(token).resolve()
            if not ((path / "C95").exists() or (path / "C95.olean").exists() or
                    path == (ROOT / ".lake/build/lib/lean").resolve()):
                external.append(str(path))
    with tempfile.TemporaryDirectory(prefix=".fresh-", dir=ROOT) as temp:
        work = Path(temp)
        env["LEAN_PATH"] = os.pathsep.join([str(work)] + external)
        env["LEAN_SRC_PATH"] = str(work)
        for key, val in before.items():
            file = work / key
            file.parent.mkdir(exist_ok=True, parents=True)
            file.write_bytes((ROOT / key).read_bytes())
            if digest(file) != val:
                raise RuntimeError("Source changed during staging: " + key)
        version = run(["lean", "--version"], work, env).strip()
        if "version 4.36.0," not in version:
            raise RuntimeError(version)
        generated = regenerate(work, env)
        order = ordered_modules(work)
        seconds = {}
        for mod in order:
            base = mod.replace(".", "/")
            t = time.monotonic()
            run(["lean", "-j", str(THREADS), "-o", base + ".olean", base + ".lean"], work, env)
            seconds[mod] = round(time.monotonic() - t, 2)
            print(f"checked {mod}", file=sys.stderr, flush=True)
        axioms = inspect(work, env)
    if before != checked_inputs():
        raise RuntimeError("Inputs changed during verification")
    result = {"lean": version, "threads": THREADS, "seconds": round(time.monotonic()-start, 2),
              "input_count": len(before), "input_manifest": digest(AUDIT / "inputs.sha256"),
              "regenerated": generated, "modules": len(order), "module_seconds": seconds,
              "theorem_count": len(axioms), "axioms": axioms}
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
