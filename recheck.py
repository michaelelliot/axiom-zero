"""Cleanly elaborate each source independently after 'lake build Torus'.
Run with 'lake env python3 recheck.py'. Python 3.9 or later, standard library.
"""
from pathlib import Path
import concurrent.futures, os, re, subprocess, sys, tempfile, graphlib

root = Path(__file__).resolve().parent
os.chdir(root)
files = list(sorted(Path("Torus").rglob("*.lean"))) + [Path("Torus.lean")]
index = {str(f.with_suffix("")).replace("/", "."): f for f in files}
deps = {m: re.findall(r"^import (Torus(?:\.[^\s]+)*)$", f.read_text(), re.M)
        for m, f in index.items()}
jobs = int(os.getenv("RECHECK_JOBS", "3"))
print("Rebuilding", len(files) - 1, "modules and the aggregate from source.", flush=True)
subprocess.run(["lean", "--version"], check=True)
with tempfile.TemporaryDirectory(dir=root) as d:
    env = dict(os.environ)
    # Only Mathlib and the pinned external proof libraries may supply cached imports.
    paths = [p for p in env["LEAN_PATH"].split(os.pathsep) if p and
             Path(p).resolve() not in (root, root/".lake/build/lib/lean")]
    env["LEAN_PATH"] = os.pathsep.join([d] + paths)
    def compile_module(m):
        out = Path(d) / index[m].with_suffix(".olean")
        out.parent.mkdir(parents=True, exist_ok=True)
        cmd = ["lean", "-j2", "-o", str(out), str(index[m])]
        subprocess.run(cmd, check=True, env=env)
        print("OK", m, flush=True)
    order = graphlib.TopologicalSorter(deps)
    order.prepare()
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as executor:
        while order.is_active():
            ready = order.get_ready()
            list(executor.map(compile_module, ready))
            order.done(*ready)
    print("Checking theorem dependencies...", flush=True)
    subprocess.run(["lean", "-j2", "Audit.lean"], check=True, env=env)
