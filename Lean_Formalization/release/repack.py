"""Verify an extracted release and reproduce the ZIP with the original member order."""
import argparse
import hashlib
from pathlib import Path, PurePosixPath
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="Optional new ZIP. An existing file is never overwritten.")
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1]
    manifest = (root / "SHA256SUMS").read_bytes()
    members = {}
    for line in manifest.decode("utf8").splitlines():
        expected, name = line.split("  ", 1)
        path = PurePosixPath(name)
        if path.is_absolute() or ".." in path.parts or "\\" in name or name in members or name == "SHA256SUMS":
            raise ValueError("unexpected manifest entry " + name)
        resolved = (root / path).resolve()
        if root not in resolved.parents:
            raise ValueError(name)
        body = resolved.read_bytes()
        if hashlib.sha256(body).hexdigest() != expected:
            raise ValueError("digest mismatch for " + name)
        members[name] = body
    print("Verified", len(members), "SHA-256 digests.")
    if args.output is None:
        return
    members["SHA256SUMS"] = manifest
    with ZipFile(args.output, "x") as z:
        for name, data in members.items():
            info = ZipInfo("Lean_Formalization/" + name, (1980, 1, 1, 0, 0, 0))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            z.writestr(info, data, compress_type=ZIP_DEFLATED, compresslevel=9)
    print(hashlib.sha256(args.output.read_bytes()).hexdigest(), args.output)


if __name__ == "__main__":
    main()
