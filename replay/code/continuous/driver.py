"""Compile and run deterministic prefix shards on Linux. No third-party Python modules."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from contextlib import nullcontext
from hashlib import sha256
import json
import os
from pathlib import Path
import random
import resource
import subprocess
from threading import BoundedSemaphore
import time

HERE = Path(__file__).resolve().parent
CFLAGS = ["-std=c++20", "-O3", "-march=native", "-ffp-contract=off", "-Wall", "-Wextra"]
LIMIT = 900 * (1 << 20)
if not __debug__:
    raise RuntimeError("Run normally, without -O")


def fingerprint(path):
    return sha256(path.read_bytes()).hexdigest()


def save(path, value):
    temp = path.with_suffix(".tmp")
    temp.write_text(json.dumps(value, indent=2, sort_keys=True)+"\n", encoding="utf-8")
    temp.replace(path)


def report(line):
    record = dict(item.split("=", 1) for item in line.strip().split())
    record.pop("seconds")
    for key in set(record) - {"part", "target"}:
        record[key] = int(record[key])
    assert record['find'] == record['nodes'] and record['nodes'] > 0
    return record


def combine(top, done):
    fields = ["nodes", "find", "leaves", "add", "pivots"]
    config = set(top) - set(fields) - {"depth", "rows", "completed"}
    for code, record in done.items():
        assert all(record[k] == top[k] for k in config)
        assert record["completed"] == 2 and record["part"] == code
    stats = {k:top[k] for k in config}
    stats.update({k:top[k]+sum(v[k] for v in done.values()) for k in fields})
    for k in ("depth", "rows"):
        stats[k] = max(top[k], max((v[k] for v in done.values()), default=0))
    stats.update(shards=len(done), shard_sha256=sha256(json.dumps(
        done, sort_keys=True, separators=(",", ":")).encode()).hexdigest())
    return stats


def main():
    p = argparse.ArgumentParser()
    p.add_argument("m", type=int, choices=range(3, 13))
    p.add_argument("folder", type=Path)
    p.add_argument("--threads", type=int, default=4, choices=range(1, 9))
    p.add_argument("--reduced", type=int, choices=range(1, 9), default=4)
    p.add_argument("--until", type=Path)
    p.add_argument("--depth", type=int, default=4)
    p.add_argument("--num", type=int, default=11)
    p.add_argument("--den", type=int, default=10)
    p.add_argument("--slack", type=int, default=0)
    p.add_argument("--contract", action="store_true")
    p.add_argument("--strategy", type=int, default=1)
    p.add_argument("--tie", type=int, default=0)
    p.add_argument("--batch-size", type=int, default=8)
    p.add_argument("--sample", type=int, default=0)
    args = p.parse_args()
    assert args.batch_size > 0 and args.depth >= 1 and 0 <= args.sample
    assert 0 <= args.slack < args.den and (args.slack == 0 or args.contract)
    resource.setrlimit(resource.RLIMIT_AS, (LIMIT, LIMIT))
    home = args.folder.resolve()
    home.mkdir(parents=True, exist_ok=True)
    src, exe = home/"search.cpp", home/"run"
    if not src.exists():
        src.write_bytes((HERE/"search.cpp").read_bytes())
    command = ["g++"]+CFLAGS+[f"-DCOUNT={args.m}", "search.cpp", "-o", "run"]
    if not exe.exists():
        subprocess.run(command, cwd=home, check=True)
    opts = ["--num", str(args.num), "--den", str(args.den), "--slack", str(args.slack),
            "--tie", str(args.tie), "--strategy", str(args.strategy)]
    if args.contract:
        opts.append("--contract")
    cmd = ["./run"]+opts
    meta = dict(source_sha256=fingerprint(src), binary_sha256=fingerprint(exe),
                compiler=subprocess.check_output(["g++","--version"],text=True).splitlines()[0],
                command=command, options=opts, depth=args.depth)
    if (home/"meta.json").exists():
        assert meta == json.loads((home/"meta.json").read_bytes()), "Changed input or executable"
    else:
        save(home/"meta.json", meta)
    start = time.monotonic()
    top = report(subprocess.check_output(cmd+["--split",str(args.depth),"paths.txt"],cwd=home,text=True))
    assert top["completed"] == 3
    jobs = (home/"paths.txt").read_text().split()
    assert jobs and len(jobs) == len(set(jobs))
    assert all(len(p) == args.depth for p in jobs)
    save(home/"top.json", top)
    random.Random(63491).shuffle(jobs)
    done = {}
    journal = home/"completed.jsonl"
    if journal.exists():
        for entry in journal.read_text().splitlines():
            if entry:
                r = json.loads(entry)
                assert r["part"] not in done
                done[r["part"]] = r
        assert set(done) <= set(jobs)
        combine(top, done)
    todo = [job for job in jobs if job not in done]
    if args.sample:
        todo = todo[:args.sample]
    print("scheduled", len(todo), "complete", len(done), "all", len(jobs), "threads", args.threads, flush=True)
    size = args.batch_size
    reduced = BoundedSemaphore(args.reduced)

    def batch(batch_index):
        picks = todo[batch_index:batch_index+size]
        batch_path = home/f"list-{batch_index}.txt"
        batch_path.write_text("".join(k+"\n" for k in picks))
        busy = args.until is not None and not args.until.is_file()
        with (reduced if busy else nullcontext()):
            proc = subprocess.run(cmd+["--batch", batch_path.name],cwd=home,capture_output=True,text=True)
        if proc.returncode:
            (home/f"failure-{batch_index}.txt").write_text(proc.stdout+"\n"+proc.stderr)
            raise RuntimeError((batch_index, proc.returncode, proc.stderr))
        rows = [report(q) for q in proc.stdout.splitlines()]
        assert [r["part"] for r in rows] == picks
        combine(top, {r["part"]:r for r in rows})
        batch_path.unlink()
        return rows

    started = len(done)
    with ThreadPoolExecutor(max_workers=args.threads) as pool, journal.open("a") as f:
        futures = [pool.submit(batch, j) for j in range(0, len(todo), size)]
        last = -1
        try:
            for entry in as_completed(futures):
                for r in entry.result():
                    assert r["part"] not in done
                    done[r["part"]] = r
                    f.write(json.dumps(r, sort_keys=True, separators=(",",":"))+"\n")
                f.flush()
                elapsed = time.monotonic()-start
                if elapsed >= last+15 or last < 0:
                    os.fsync(f.fileno())
                    total = combine(top, done)
                    print(f"progress {len(done)}/{len(jobs)} nodes {total['nodes']} leaves {total['leaves']} elapsed {elapsed:.2f}s",flush=True)
                    last = elapsed
        except BaseException:
            for future in futures:
                future.cancel()
            raise
    total = combine(top, done)
    total.update(source_sha256=meta["source_sha256"], root=top, split_depth=args.depth,
                 paths_sha256=fingerprint(home/"paths.txt"))
    final = len(done) == len(jobs)
    if final:
        assert set(done) == set(jobs)
    save(home/("proof.json" if final else "sample.json"), total)
    elapsed = time.monotonic()-start
    print(f"finished={int(final)} new={len(done)-started} all={len(jobs)} nodes={total['nodes']} leaves={total['leaves']} seconds={elapsed:.3f} maxRSS_kib={resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss}",flush=True)


if __name__ == "__main__":
    main()
