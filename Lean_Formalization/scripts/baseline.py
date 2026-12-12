"""Authenticate a verified source release before extending its local module graph."""
import hashlib
import os
from pathlib import Path
import zipfile


def digest(path):
    # Let Windows discard pages behind the read cursor during multi-GiB
    # object scans. Keep the compiler's frequently used imports resident.
    def sequential(name, flags):
        return os.open(name, flags | getattr(os, "O_SEQUENTIAL", 0))

    h = hashlib.sha256()
    with open(path, "rb", opener=sequential) as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def validate(root, archive, expected, *, resume=False):
    actual = digest(archive)
    if actual != expected:
        raise ValueError(f"baseline archive digest mismatch: {actual}")
    with zipfile.ZipFile(archive) as z:
        def contents(name):
            return z.read("Lean_Formalization/" + name)
        def record(name):
            return {p: sha for sha, p in (line.split("  ", 1) for line in
                    contents("logs/" + name).decode("utf-8").splitlines())}
        for log in ["clean", "build", "axioms", "kernel-replay"]:
            if "exit code 0" not in contents("logs/" + log + ".txt").decode("utf-8").splitlines():
                raise ValueError(f"missing baseline verification: {log}")
        if "Lean_Formalization/logs/incremental-build.sha256" in z.namelist():
            if "exit code 0" not in contents("logs/incremental-build.txt").decode("utf-8").splitlines():
                raise ValueError("missing successful incremental baseline build")
            old = record("incremental-build.sha256")
            earlier = record("clean-build.sha256")
            for path, sha in earlier.items():
                if path not in ["HiddenDegree.lean", ".lake/build/lib/lean/HiddenDegree.olean"] and old.get(path) != sha:
                    raise ValueError(f"clean baseline member lost or changed: {path}")
        else:
            old = record("clean-build.sha256")
        for p, sha in old.items():
            local = (root / p).resolve()
            if not local.is_relative_to(root.resolve()):
                raise ValueError(f"unsafe baseline member: {p}")
            if p == "HiddenDegree.lean":
                old_imports = contents(p).decode("utf-8").splitlines()
                new_imports = local.read_text(encoding="utf-8").splitlines()
                if new_imports[:len(old_imports)] != old_imports:
                    raise ValueError("the old umbrella imports must be preserved in order")
            elif resume and p == "logs/incremental-build.txt":
                if hashlib.sha256(contents(p)).hexdigest() != sha:
                    raise ValueError(f"archived baseline log mismatch: {p}")
                if local.exists() and digest(local) != sha:
                    history = local.with_name(f"interrupted-build-{digest(local)}.txt")
                    if history.exists() and digest(history) != digest(local):
                        raise ValueError(f"interruption log mismatch: {history}")
                    if not history.exists():
                        history.write_bytes(local.read_bytes())
            elif resume and p == ".lake/build/lib/lean/HiddenDegree.olean":
                # The new umbrella is always a serial build target and is never reused
                # from the baseline. Force Lake to regenerate an interrupted replacement.
                if local.exists() and digest(local) != sha:
                    saved = root / ".work" / ("previous-umbrella-" + digest(local) + ".olean")
                    saved.parent.mkdir(exist_ok=True)
                    local.replace(saved)
            elif digest(local) != sha:
                raise ValueError(f"baseline file mismatch: {p}")
        for p in ["scripts/KernelReplay.lean", "scripts/make_axiom_list.py"]:
            if (root/p).read_bytes() != contents(p):
                raise ValueError(f"changed audit framework: {p}")
    return old
