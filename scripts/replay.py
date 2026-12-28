"""Run from the built repository with lake env python3 scripts/replay.py."""
from pathlib import Path
import os, subprocess, resource, concurrent.futures
paths = [p for p in Path(".").glob("*.lean") if p.name != "lakefile.lean"]
paths.extend(Path("K5").rglob("*.lean"))
modules = sorted(".".join(p.with_suffix("").parts) for p in paths)
if len(modules) != 143 or len(set(modules)) != 143:
    raise SystemExit("Expected 143 project modules")
resource.setrlimit(resource.RLIMIT_CORE, (0,0))
soft,hard=resource.getrlimit(resource.RLIMIT_STACK)
if soft != resource.RLIM_INFINITY and soft < 64*1024**2:
    resource.setrlimit(resource.RLIMIT_STACK, (64*1024**2,hard))
def replay(m):
    flags = ["--fresh"] if m == "K5" else []
    cmd = ["leanchecker", "-v", *flags, m]
    proc = subprocess.run(cmd,
        env={**os.environ,"LEAN_NUM_THREADS":"1"}, capture_output=True, text=True)
    exp = "replaying " + m + (" with --fresh" if flags else "")
    marker = next((s for s in proc.stdout.splitlines() if s == exp), None)
    ok = proc.returncode == 0 and marker is not None
    status = "PASS" if ok else "FAIL"
    print(f"{m} {proc.returncode} {status} | {' '.join(cmd)} | {marker}", flush=True)
    if not ok:
        print((proc.stderr + proc.stdout)[-1800:],flush=True)
    return ok
order=["K5.RequestTree", "K5"]+[m for m in modules if m not in ("K5.RequestTree","K5")]
with concurrent.futures.ThreadPoolExecutor(max_workers=5) as executor:
    checks=list(executor.map(replay, order))
if not all(checks):
    raise SystemExit("Kernel replay failed")
print("PASS", len(checks), "modules")
