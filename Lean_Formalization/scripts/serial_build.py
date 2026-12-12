"""Run Lake in topological order, with at most one new project module per target."""
from pathlib import Path
import os
import re
import subprocess
import sys
import time
from baseline import digest

ROOT = Path(__file__).resolve().parents[1]
RECEIPTS = ROOT / "logs" / "clean-targets.sha256"

def module_object(name):
    return Path(".lake/build/lib/lean").joinpath(*name.split(".")).with_suffix(".olean")

def checked_prefix(order, receipts):
    rows = receipts.read_text(encoding="utf-8").splitlines()
    if len(rows) > len(order):
        raise RuntimeError("too many clean target records")
    for name, row in zip(order, rows):
        obj = module_object(name)
        if row != f"{digest(ROOT / obj)}  {obj.as_posix()}":
            raise RuntimeError(f"clean target digest or order mismatch at {name}")
    # A crash can leave an object for the job in progress. Lake must visit
    # that target again. Nothing beyond it could have been built serially.
    for name in order[len(rows) + 1:]:
        if (ROOT / module_object(name)).exists():
            raise RuntimeError(f"unexpected object beyond the clean prefix: {name}")
    return len(rows)

def build_order(root):
    files = {".".join(p.relative_to(root).with_suffix("").parts): p
             for p in [root / "HiddenDegree.lean", *sorted((root / "HiddenDegree").rglob("*.lean"))]}
    order, visiting, seen = [], set(), set()
    def visit(name):
        if name in seen:
            return
        if name in visiting:
            raise RuntimeError(f"cyclic dependency at {name}")
        visiting.add(name)
        for line in files[name].read_text(encoding="utf-8").splitlines():
            if re.match(r"^\s*(?:public\s+)?import\s+HiddenDegree\b", line):
                dep = re.fullmatch(r"\s*(?:public\s+)?import\s+(HiddenDegree(?:\.\w+)+)\s*(?:--.*)?", line)
                if dep is None or dep[1] not in files:
                    raise RuntimeError(f"inspect import in {name}: {line}")
                visit(dep[1])
        visiting.remove(name)
        seen.add(name)
        order.append(name)
    visit("HiddenDegree")
    if seen != set(files):
        raise RuntimeError(f"unreachable from the umbrella: {sorted(set(files)-seen)}")
    return order

def run(*args):
    print("$", subprocess.list2cmdline(args), flush=True)
    start = time.monotonic()
    result = subprocess.run(args, cwd=ROOT)
    print(f"target exit {result.returncode}, elapsed {time.monotonic()-start:.1f}s", flush=True)
    if result.returncode != 0:
        raise SystemExit(result.returncode)

def main():
    os.environ["LEAN_NUM_THREADS"] = "1"
    print("LEAN_NUM_THREADS=1", flush=True)
    if sys.argv[1:] not in (["--cleaned"], ["--resume-clean"], ["--extension"], ["--resume"]):
        raise SystemExit("Use scripts/verify.py to check the initial state first.")
    clean = sys.argv[1] in ("--cleaned", "--resume-clean")
    reused = set() if clean else set(os.environ.get("HIDDEN_DEGREE_REUSED", "").splitlines())
    order = build_order(ROOT)
    prefix = 0
    if sys.argv[1] == "--resume-clean":
        prefix = checked_prefix(order, RECEIPTS)
        print(f"Authenticated {prefix} completed targets from this clean run.", flush=True)
    for name in order[prefix:]:
        obj = ROOT / module_object(name)
        if name != "HiddenDegree" and obj.relative_to(ROOT).as_posix() in reused and obj.exists():
            # The parent verifies the hashes of all reused modules before and after this run.
            continue
        if obj.exists() and clean and not (sys.argv[1] == "--resume-clean" and name == order[prefix]):
            raise RuntimeError(f"module built before its turn: {name}")
        run("lake", "--log-level=error", "build", "+" + name + ":leanArts")
        if not obj.exists():
            raise RuntimeError(f"missing module after Lake success: {name}")
        if clean:
            with RECEIPTS.open("a", encoding="utf-8") as stream:
                stream.write(f"{digest(obj)}  {obj.relative_to(ROOT).as_posix()}\n")
    # Fail before another build if any default target still requires work.
    run("lake", "--no-build", "--log-level=error", "build")
    run("lake", "build")

if __name__ == "__main__":
    main()
