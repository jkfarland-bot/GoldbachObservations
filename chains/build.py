#!/usr/bin/env python3
"""Kernel-check the certificate chains in chains/ (v22 run, Lean bench seats LB-11 to LB-16).

The chains are about 430 generated modules. Several need 5-7 GB each, so `lake build` (which compiles
in parallel without a memory limit) can exhaust a 16 GB machine. This script compiles each module with
`lean` directly, in dependency order, at most JOBS at a time (default 1: some modules need 7 GB, and two together exhausted a 16 GB CI runner), and writes .olean files to chains/.olean.
A module whose source and imports are unchanged since its last successful compile is skipped
(stamp files in chains/.olean), so a cached rerun is fast.

Usage (from the repository root):  lake env python3 chains/build.py [JOBS [MODULE ...]]
(with MODULEs, only they and the chain modules they import are compiled)
Then:                              lake env lean -R chains chains/Audit.lean   (with LEAN_PATH as below)
"""
import hashlib, os, re, subprocess, sys, time

ROOT = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(ROOT, ".olean")
JOBS = int(sys.argv[1]) if len(sys.argv) > 1 else 1
TARGETS = sys.argv[2:]
TOPS = ("LB11S43", "LB11SKD", "LB12S43", "LB12SKD", "LB13S43", "LB14S53")


def mods():
    res = {}
    for top in TOPS:
        for dp, _, fs in os.walk(os.path.join(ROOT, top)):
            for f in fs:
                if f.endswith(".lean"):
                    rel = os.path.relpath(os.path.join(dp, f), ROOT)[:-5]
                    res[rel.replace(os.sep, ".")] = os.path.join(dp, f)
    return res


M = mods()
deps = {}
for m, p in M.items():
    deps[m] = [d for d in re.findall(r"^import\s+(\S+)", open(p).read(), re.M) if d in M]

if TARGETS:
    keep = set()
    todo_t = list(TARGETS)
    while todo_t:
        m = todo_t.pop()
        if m in keep: continue
        keep.add(m); todo_t += deps[m]
    M = {m: M[m] for m in keep}

stamp = {}


def key(m):
    if m not in stamp:
        h = hashlib.sha256(open(M[m], "rb").read())
        for d in sorted(deps[m]):
            h.update(key(d).encode())
        stamp[m] = h.hexdigest()
    return stamp[m]


def olean(m):
    return os.path.join(OUT, *m.split(".")) + ".olean"


def stampfile(m):
    return olean(m) + ".stamp"


def up_to_date(m):
    s = stampfile(m)
    return os.path.exists(olean(m)) and os.path.exists(s) and open(s).read() == key(m)


env = dict(os.environ)
env["LEAN_PATH"] = OUT + os.pathsep + env.get("LEAN_PATH", "")
os.makedirs(OUT, exist_ok=True)

done = {m for m in M if up_to_date(m)}
todo = [m for m in M if m not in done]
print(f"{len(M)} modules, {len(done)} up to date, {len(todo)} to compile, {JOBS} at a time", flush=True)
running = {}
failed = []
t0 = time.time()
while todo or running:
    for m, (proc, st) in list(running.items()):
        if proc.poll() is not None:
            del running[m]
            out = open(olean(m) + ".log", errors="replace").read()
            bad = proc.returncode != 0 or "declaration uses 'sorry'" in out or "error:" in out
            print(f"{'FAIL' if bad else 'ok  '} {m} {time.time() - st:.0f}s", flush=True)
            if bad:
                print(out[-4000:], flush=True)
                failed.append(m)
            else:
                open(stampfile(m), "w").write(key(m))
                done.add(m)
    if failed:
        break
    ready = [m for m in todo if all(d in done for d in deps[m])]
    while ready and len(running) < JOBS:
        m = ready.pop(0)
        todo.remove(m)
        os.makedirs(os.path.dirname(olean(m)), exist_ok=True)
        cmd = ["lean", "-R", ROOT, "-o", olean(m), M[m]]
        log = open(olean(m) + ".log", "w")
        running[m] = (subprocess.Popen(cmd, env=env, stdout=log, stderr=subprocess.STDOUT), time.time())
    if not ready and not running and todo:
        print("dependency cycle or missing module:", todo[:5]); failed.append("graph"); break
    time.sleep(1)

for proc, _ in running.values():
    proc.kill()
print(f"total {time.time() - t0:.0f}s, failed: {failed}", flush=True)
sys.exit(1 if failed else 0)
