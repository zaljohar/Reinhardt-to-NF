"""Check an extracted artifact against the trusted, pinned Git checkout.

Never execute downloaded code or read file paths from the artifact manifest.
The release hashes live in the checkout. CI also compares every downloaded
byte with its original output and repeats kernel replay in a fresh directory.
"""

import contextlib
import hashlib
import io
from pathlib import Path
import re
import subprocess
import sys

sys.dont_write_bytecode = True
from check_exports import AUDITS, audit

HERE = Path(__file__).resolve().parent
REPO = HERE.parent
MODULES = """DirectRoute Measurable Tableau Ground Clauses TermModel Realization
Completeness Consistency PlainZFR ScopedNF Stress Audits""".split()
BUILD = [
    "versions",
    "integrity",
    "build",
    *("kernel-" + m for m in MODULES),
    "leanchecker",
    "inventory",
    "coverage",
    "compile-Challenge",
    "compile-Solution",
    "compile-Control",
]
REPLAY = [
    "endpoints-paranoid",
    "safe-paranoid",
    "Challenge-paranoid",
    "endpoints-strict",
    "safe-strict",
    "comparison",
]
NEGATIVE = {
    "changed-statement": "error: Challenge and solution theorem statement do not match: 'Frozen.consistency'",
    "forbidden": 'Error: export file declares unpermitted axiom "propext"',
}
UNITS = ["Challenge", "Control", "Solution", "endpoints", "safe"]
INPUTS = [
    "roots.txt",
    "safe.txt",
    "prim.txt",
    "Challenge.lean",
    "Solution.lean",
    "Control.lean",
    "comparator.json",
    "safe.json",
    "endpoints.json",
    "forbidden.json",
    "exports.sha256",
]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def check_revision(sha):
    actual = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=REPO, text=True).strip()
    require(actual == sha, "Expected commit differs from checkout")
    subprocess.run(["git", "diff", "--quiet", "HEAD", "--"], cwd=REPO, check=True)


def validate(root, sha):
    def read(name):
        text = (root / name).read_text()
        require(text.strip(), "Empty " + name)
        return text

    require(root.is_dir() and not root.is_symlink(), "Invalid report directory")
    for p in root.iterdir():
        require(not p.is_symlink() and p.is_file(), "Unexpected file type: " + p.name)
    require(read("commit.txt") == sha + "\n", "Wrong commit")
    for name in ["setup.log", "cache.log", "run.log"]:
        read(name)
    for src in [REPO / "AUDIT.md", *(HERE / n for n in INPUTS)]:
        require((root / src.name).read_bytes() == src.read_bytes(), "Changed " + src.name)

    # The file names and expected digests come exclusively from trusted inputs.
    expected = (HERE / "exports.sha256").read_text().splitlines()
    require(len(expected) == len(UNITS), "Invalid pinned manifest")
    for unit, line in zip(UNITS, expected):
        name = unit + ".ndjson"
        digest = hashlib.sha256((root / name).read_bytes()).hexdigest()
        require(line == digest + "  " + name, "Untrusted export: " + name)
        require(read(unit + "-export.log").splitlines()[-1] == line, "Export log: " + name)

    require(read("status.txt").splitlines() == ["PASS " + k for k in BUILD], "Build status")
    status = ["PASS " + k for k in REPLAY]
    status += [f"PASS {k} (expected rejection)" for k in NEGATIVE]
    status += [f"PASS audit {i} {name}" for i, (name, _) in enumerate(AUDITS, 1)]
    require(read("replay-status.txt").splitlines() == status, "Replay status")
    require(
        read("audits.txt").splitlines()
        == [f"Audit {i} {name}: {group}" for i, (name, group) in enumerate(AUDITS, 1)],
        "Audit membership",
    )
    for check in BUILD + REPLAY:
        log = read(check + ".log")
        lines = log.splitlines()
        require(
            lines[-1] == f"PASS {check} (exit 0)"
            and len([s for s in lines if s.startswith("PASS ")]) == 1,
            "Exit marker: " + check,
        )
        require(
            not re.search(r"(?im)^(FAIL\b|error:|WARNING: Sandbox disabled)", log),
            "Contradictory log: " + check,
        )
        if check.startswith("kernel-"):
            require(
                lines[0].strip() == "Command lean --trust=0 " + check[7:] + ".lean",
                "Kernel command: " + check,
            )
        if check.endswith("-strict"):
            require(
                lines[0].strip() == "Command nanoda_bin " + check[:-7] + ".json",
                "NanoDa command: " + check,
            )
        if check.endswith("-paranoid") or check == "comparison":
            command = (
                "lake comparator --challenge-from-export=Challenge.ndjson --paranoid "
                "--solution-from-export=Solution.ndjson"
                if check == "comparison"
                else "lake check --paranoid --from-export=" + check[:-9] + ".ndjson"
            )
            require(lines[0].strip() == "Command " + command, "Replay command: " + check)
            for kernel in [
                "Lean paranoid",
                "Lean default",
                "lean4lean",
                "nanoda",
                "con-leche",
                "con-ron",
            ]:
                require(
                    lines.count(kernel + " kernel accepts the solution") == 1, kernel + ": " + check
                )
            for kernel in ["con-leche", "con-ron"]:
                require(
                    re.search(
                        rf"(?m)^{kernel}: accepted [1-9][0-9]* declarations \(--verified\)$", log
                    ),
                    "Verified mode: " + check,
                )
    for check, diagnostic in NEGATIVE.items():
        lines = read(check + ".log").splitlines()
        require(
            lines[0] == diagnostic and not any(s.startswith(("PASS ", "FAIL ")) for s in lines),
            "Negative control: " + check,
        )
    inventory = read("inventory.log").splitlines()
    require(
        [s[7:] for s in inventory if s.startswith("EXPORT\t")] == read("safe.txt").splitlines(),
        "Inventory roots",
    )
    for dep in (
        "Ground.completeness",
        "Ground.soundness",
        "ZR.nf_direct",
        "Transfer.sourceModel",
        "Transfer.target_iff",
    ):
        require("DEPENDENCY\t" + dep in inventory, "Missing dependency: " + dep)
    # Reconstruct the graph from the actual bytes, including inductive rules.
    output = io.StringIO()
    with contextlib.redirect_stdout(output):
        audit(root)
    require(
        read("coverage.log").splitlines()[1:-1] == output.getvalue().splitlines(),
        "Coverage report differs from independent inspection",
    )


if __name__ == "__main__":
    dest = Path(sys.argv[1])
    check_revision(sys.argv[2])
    validate(dest, sys.argv[2])
    require((dest / "mutations.log").read_bytes() == (HERE / "mutations.log.expected").read_bytes(),
            "Incomplete or unexpected mutation test results")
    print(
        f"Verified {len(BUILD)+len(REPLAY)+len(NEGATIVE)} checks, seven audits and five pinned exports."
    )
