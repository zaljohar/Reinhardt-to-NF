"""Mutation tests against disposable copies of a successful report."""

import hashlib
from pathlib import Path
import shutil
import sys
import tempfile

sys.dont_write_bytecode = True
from check_artifact import validate, check_revision


def test(root, sha):
    check_revision(sha)
    validate(root, sha)
    print("PASS unmodified evidence")
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp) / "copy"
        shutil.copytree(root, d, ignore=shutil.ignore_patterns("*.olean*"))

        def reject(label, changes):
            for name, value in changes.items():
                p = d / name
                if value is None:
                    p.unlink()
                else:
                    p.write_bytes(value)
            try:
                validate(d, sha)
            except (ValueError, FileNotFoundError, AssertionError) as exc:
                print(f"PASS rejected {label} ({type(exc).__name__})")
            else:
                raise RuntimeError("Accepted tampering: " + label)
            finally:
                for name in changes:
                    shutil.copyfile(root / name, d / name)

        reject("wrong revision", {"commit.txt": b"wrong\n"})
        reject("empty kernel log", {"kernel-Consistency.log": b""})
        reject("missing strict log", {"safe-strict.log": None})
        reject("unrelated safe inventory", {"safe.txt": b"unrelated\n"})
        reject("blank solution", {"Solution.lean": b"-- blank\n"})
        reject("altered control", {"Control.lean": (root / "Challenge.lean").read_bytes()})
        reject("altered primitives", {"prim.txt": b"Quot\n"})
        reject("truncated export", {"safe.ndjson": b""})
        reject(
            "contradictory status",
            {"status.txt": (root / "status.txt").read_bytes() + b"FAIL kernel-Stress\n"},
        )
        reject("omitted audit", {"audits.txt": b"Audit 7 syntactic\n"})
        reject("false acceptance", {"changed-statement.log": b"Frozen.consistency\n"})
        reject(
            "spoofed coverage",
            {
                "coverage.log": (root / "coverage.log")
                .read_bytes()
                .replace(b"ROOT Stress.crossed", b"ROOT missing", 1)
            },
        )
        content = (root / "endpoints.ndjson").read_bytes()
        reject("selected export for full", {"safe.ndjson": content})
        old = hashlib.sha256((root / "safe.ndjson").read_bytes()).hexdigest().encode()
        new = hashlib.sha256(content).hexdigest().encode()
        reject(
            "substitution with matching digests",
            {
                "safe.ndjson": content,
                **{
                    name: (root / name).read_bytes().replace(old, new)
                    for name in ("exports.sha256", "safe-export.log")
                },
            },
        )
        # Even a coordinated edit to both membership lists must fail.
        reject(
            "coordinated inventory rewrite",
            {"safe.txt": b"unrelated\n", "inventory.log": b"EXPORT\tunrelated\n"},
        )
        (d / "Solution.lean").unlink()
        (d / "Solution.lean").symlink_to(root.resolve() / "Solution.lean")
        try:
            validate(d, sha)
        except ValueError as exc:
            if "Unexpected file type" not in str(exc):
                raise
            print("PASS rejected symlink")
        else:
            raise RuntimeError("Accepted symlink")


if __name__ == "__main__":
    test(Path(sys.argv[1]), sys.argv[2])
