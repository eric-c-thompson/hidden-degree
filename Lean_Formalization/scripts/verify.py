"""Rebuild the project and fail closed on missing modules or unexpected axioms."""
import argparse
from baseline import digest as hashfile
import csv
from datetime import datetime, timezone
import os
from pathlib import Path
import re
import subprocess
import sys
import time
from make_axiom_list import audit_source, theorem_inventory
from serial_build import build_order, module_object, RECEIPTS

ROOT = Path(__file__).resolve().parents[1]
LOG = ROOT / "logs"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(name, *args, append=False):
    start = time.monotonic()
    log = LOG / (name + ".txt")
    with log.open("ab" if append else "wb") as stream:
        if append:
            stream.write(b"\nResuming interrupted clean build\n")
        stream.write((datetime.now(timezone.utc).isoformat() + "\n").encode())
        stream.write(("$ " + subprocess.list2cmdline(args) + "\n").encode("utf-8"))
        stream.flush()
        proc = subprocess.run(args, cwd=ROOT, stdout=stream, stderr=subprocess.STDOUT)
        stream.write(f"\nexit code {proc.returncode}\nelapsed {time.monotonic()-start:.1f}s\n".encode())
    output = log.read_text(encoding="utf-8", errors="replace")
    print(f"{name}: exit {proc.returncode}", flush=True)
    if proc.returncode:
        print(output[-4000:])
        raise SystemExit(proc.returncode)
    return output


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--audit-only", action="store_true",
                     help="reuse a recorded clean build after checking every input and local compiled module")
    cli.add_argument("--extend-from", type=Path, help="reuse byte-identical source and compiled modules from an audited ZIP")
    cli.add_argument("--baseline-sha256", help="expected SHA-256 of the baseline ZIP")
    cli.add_argument("--resume", action="store_true",
                     help="resume an interrupted extension and let Lake validate every additional target")
    cli.add_argument("--resume-clean", action="store_true",
                     help="continue a clean build after checking the exact inputs and prior target hashes")
    cli.add_argument("--resume-replay", type=Path,
                     help="resume a matching incomplete block replay during an audit-only run")
    cli.add_argument("--replay-block-mib", type=int,
                     help="replay the kernel in ordered blocks targeting this many MiB of local objects")
    opts = cli.parse_args()
    if opts.replay_block_mib is not None and opts.replay_block_mib < 1:
        cli.error("the replay block size must be a positive number of MiB")
    if opts.resume and not opts.extend_from:
        cli.error("--resume requires --extend-from")
    if opts.resume_clean and (opts.extend_from or opts.audit_only):
        cli.error("--resume-clean is a separate build mode")
    if opts.resume_replay and not (opts.audit_only and opts.replay_block_mib):
        cli.error("--resume-replay requires --audit-only and --replay-block-mib")
    if bool(opts.extend_from) != bool(opts.baseline_sha256) or (opts.audit_only and opts.extend_from):
        cli.error("an extension requires the archive and its digest, independently of audit-only mode")
    os.chdir(ROOT)
    os.environ["LEAN_NUM_THREADS"] = "1"
    LOG.mkdir(exist_ok=True)
    sources = [Path("HiddenDegree.lean"), *sorted(Path("HiddenDegree").rglob("*.lean"))]
    checks = Path("scripts/Axioms.lean")
    inputs = [*sources, checks, Path("scripts/KernelReplay.lean"), Path("scripts/verify.py"),
              Path("scripts/make_axiom_list.py"), Path("scripts/baseline.py"), Path("scripts/serial_build.py"),
              Path("scripts/windows_verify.py"), Path("scripts/compare_reference.py"),
              Path("scripts/generate_cap_certificate.py"), Path("scripts/word_source.py"), Path("scripts/generate_successor.py"), Path("lakefile.toml"), Path("lake-manifest.json"),
              Path("lean-toolchain")]
    inputs.extend([Path("scripts/ReplayShard.lean"), Path("scripts/replay_shards.py")])
    starting = {p: hashfile(p) for p in inputs}
    if checks.read_text(encoding="utf-8") != audit_source():
        raise RuntimeError("axiom commands differ from the current source inventory")
    order = build_order(ROOT)
    forbidden = re.compile(r"\b(sorry|admit|sorryAx|native_decide|axiom|unsafe|implemented_by|extern)\b")
    for src in sources:
        if m := forbidden.search(src.read_text(encoding="utf-8")):
            raise RuntimeError(f"source scan found {m[1]} in {src}")
    print("Project source scan passed.", flush=True)
    run("lean-version", "lean", "--version")
    run("lake-version", "lake", "--version")
    run("git-version", "git", "--version")
    objects = [Path(".lake/build/lib/lean") / src.with_suffix(".olean") for src in sources]
    marker = Path("logs/clean-start.sha256")
    def clean_record():
        return ("".join(f"{h}  {p.as_posix()}\n" for p, h in starting.items()) +
                f"{hashfile(Path('logs/clean.txt'))}  logs/clean.txt\n")
    base = None
    if opts.extend_from:
        from baseline import digest, validate
        base = validate(ROOT, opts.extend_from.resolve(), opts.baseline_sha256, resume=opts.resume)
        reused = {p: sha for p, sha in base.items() if p.endswith(".olean")
                  and p != ".lake/build/lib/lean/HiddenDegree.olean"}
        for obj in objects:
            if not opts.resume and obj.as_posix() not in base and obj.exists():
                raise RuntimeError(f"new module must start with no compiled object: {obj}")
        os.environ["HIDDEN_DEGREE_REUSED"] = "\n".join(reused)
        run("incremental-build", sys.executable, "-u", "scripts/serial_build.py",
            "--resume" if opts.resume else "--extension")
        for p, sha in reused.items():
            if digest(ROOT/p) != sha:
                raise RuntimeError(f"reused module changed during incremental build: {p}")
    else:
        os.environ.pop("HIDDEN_DEGREE_REUSED", None)
        if opts.resume_clean or opts.audit_only:
            if marker.read_text(encoding="utf-8") != clean_record():
                raise RuntimeError("input or clean log changed since the initial package clean")
        else:
            run("clean", "lake", "clean", "HiddenDegree")
            if any(obj.is_file() for obj in objects):
                raise RuntimeError("local compiled module survived the package clean")
            RECEIPTS.write_text("", encoding="utf-8")
            marker.write_text(clean_record(), encoding="utf-8")
        if not opts.audit_only:
            run("build", sys.executable, "-u", "scripts/serial_build.py",
                "--resume-clean" if opts.resume_clean else "--cleaned", append=opts.resume_clean)
    expected_files = sources
    for src in expected_files:
        obj = Path(".lake/build/lib/lean") / src.with_suffix(".olean")
        if not obj.is_file():
            raise RuntimeError(f"module missing from clean default build: {src}")
    build_inputs = [*sources, Path("lakefile.toml"), Path("lake-manifest.json"), Path("lean-toolchain")]
    build_record = [*build_inputs, *objects, Path("logs/clean.txt"), Path("logs/build.txt")]
    if base is None:
        build_record.extend([marker, RECEIPTS.relative_to(ROOT)])
    build_hashes = {p: hashfile(p) for p in build_record}
    if base is None:
        expected = "".join(f"{build_hashes[obj]}  {obj.as_posix()}\n" for obj in map(module_object, order))
        if RECEIPTS.read_text(encoding="utf-8") != expected or marker.read_text(encoding="utf-8") != clean_record():
            raise RuntimeError("clean build does not match its ordered target records")
    digests = "".join(f"{h}  {p.as_posix()}\n" for p, h in build_hashes.items())
    if base is not None:
        build_record.append(Path("logs/incremental-build.txt"))
        digests += f"{hashfile(build_record[-1])}  logs/incremental-build.txt\n"
    snapshot = LOG / ("incremental-build.sha256" if base is not None else "clean-build.sha256")
    if opts.audit_only:
        if digests != snapshot.read_text(encoding="utf-8"):
            raise RuntimeError("clean build snapshot mismatch; run the default verification")
    else:
        snapshot.write_text(digests, encoding="utf-8")
    report = run("axioms", "lake", "env", "lean", "-j1", str(checks.resolve()))
    names = re.findall(r"^#(?:print axioms|private_axioms) (\S+)$", checks.read_text(encoding="utf-8"), re.M)
    found = {}
    records = re.findall(r"^'(.+?)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", report, re.M)
    for name, raw in records:
        used = {a.strip() for a in raw.split(",") if a.strip()}
        if used - ALLOWED:
            raise RuntimeError(f"unexpected axioms for {name}: {used - ALLOWED}")
        name = re.sub(r"^_private\..*?\.\d+\.", "", name)
        found[name] = used
    if set(names) != set(found) or len(records) != len(names) or not names:
        raise RuntimeError(f"axiom audit inventory mismatch: {set(names) ^ set(found)}")
    with (LOG / "declarations.tsv").open("w", encoding="utf-8", newline="") as table:
        writer = csv.writer(table, delimiter="\t")
        writer.writerow(["Lean declaration", "source", "line", "visibility", "transitive axioms"])
        for src, line_no, private, decl in theorem_inventory():
            writer.writerow([decl, src.as_posix(), line_no, "private" if private else "public",
                             ", ".join(sorted(found[decl])) or "none"])
    if opts.replay_block_mib:
        directory = opts.resume_replay or LOG / datetime.now(timezone.utc).strftime("replay-%Y%m%dT%H%M%SZ")
        directory = directory.resolve()
        if directory.parent != LOG.resolve() or not re.fullmatch(r"replay-\d{8}T\d{6}Z", directory.name):
            raise RuntimeError("expected the timestamped replay directory under logs")
        replay = run("kernel-replay", sys.executable, "-u", "scripts/replay_shards.py",
                     str(ROOT), str(snapshot), str(directory),
                     "--size-mib", str(opts.replay_block_mib), "--modules", "70",
                     *(["--resume"] if opts.resume_replay else []))
        summary = (directory / "summary.txt").read_text(encoding="utf-8").splitlines()
        if len(summary) != 2 or summary[1] != "exit code 0" or summary[0] not in replay:
            raise RuntimeError("missing independent block replay summary")
        replayed = [m for block in directory.glob("block-*.txt")
                    for m in block.read_text(encoding="utf-8").splitlines()]
    else:
        replay = run("kernel-replay", "lake", "env", "lean", "-j1", "--run",
                     str(Path("scripts/KernelReplay.lean").resolve()))
        replayed = re.findall(r"^(HiddenDegree(?:\.\w+)*): \d+ logical constants submitted", replay, re.M)
    modules = {".".join(src.with_suffix("").parts) for src in sources}
    if set(replayed) != modules or len(replayed) != len(modules):
        raise RuntimeError(f"kernel replay module inventory mismatch: {set(replayed) ^ modules}")
    if any(hashfile(p) != digest for p, digest in starting.items()):
        raise RuntimeError("a source file changed during verification")
    hashes = [f"{digest}  {p.as_posix()}" for p, digest in starting.items()]
    (LOG / "verified-inputs.sha256").write_text("\n".join(hashes) + "\n", encoding="utf-8")
    mode = (f"Incremental build over {opts.extend_from.name}\n"
            f"Baseline archive SHA-256 {opts.baseline_sha256}\n"
            f"Reused {len(reused)} previously verified module objects after SHA-256 checks.\n"
            f"Built {len(objects)-len(reused)-1} new modules and the expanded umbrella.\n"
            "The axiom audit and independent kernel replay cover the combined project.\n"
            if base is not None else "Clean build of the complete source tree.\n")
    (LOG / "verification-mode.txt").write_text(mode, encoding="utf-8")
    print(f"Verified {len(expected_files)} modules and {len(names)} named axiom reports.")


if __name__ == "__main__":
    main()
