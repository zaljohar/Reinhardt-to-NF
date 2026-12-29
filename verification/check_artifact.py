"""Verify the downloaded Actions artifact against the checked-out revision."""
from pathlib import Path
import hashlib
import sys

root = Path(sys.argv[1])
sha = sys.argv[2]

def read(name):
    data = (root / name).read_text()
    if not data.strip():
        raise SystemExit(f"Empty artifact file {name}")
    return data

def require(data, marker):
    if marker not in data:
        raise SystemExit(f"Missing evidence for {marker}")

if read('commit.txt').strip() != sha:
    raise SystemExit("Artifact is from another commit")
for filename in ('setup.log', 'cache.log', 'run.log'):
    read(filename)
for filename, checks in {
    'status.txt': 'versions integrity build kernel-ReinhardtToNF kernel-ZFRtoNF kernel-Tableau kernel-Ground kernel-Clauses kernel-TermModel kernel-Realization kernel-Completeness kernel-Consistency kernel-Audits inventory coverage compile-Challenge compile-Solution compile-Control',
    'replay-status.txt': 'endpoints-paranoid safe-paranoid Challenge-paranoid endpoints-strict safe-strict comparison changed-statement forbidden'
}.items():
    status = read(filename).splitlines()
    if any(line.startswith('FAIL') for line in status):
        raise SystemExit(f'Failed check in {filename}')
    for check in checks.split():
        log = read(check + '.log')
        if check in ('changed-statement', 'forbidden'):
            require(status, f'PASS {check} (expected rejection)')
            require(log, 'Frozen.consistency' if check == 'changed-statement' else 'unpermitted axiom')
        else:
            require(status, f'PASS {check}')
            require(log, f'PASS {check} (exit 0)')
        if check.endswith('-paranoid') or check == 'comparison':
            for kernel in ('Lean paranoid', 'Lean default', 'lean4lean', 'nanoda', 'con-leche', 'con-ron'):
                require(log, kernel + ' kernel accepts the solution')
        print('Verified', check)
require(status, 'PASS audit 7 (syntactic consistency transfer)')
for source in [Path('AUDIT.md'), Path('verification/roots.txt'), Path('verification/Challenge.lean'), *Path('verification').glob('*.json')]:
    if (root / source.name).read_bytes() != source.read_bytes():
        raise SystemExit(f'Input mismatch for {source}')
for dep in ("Ground.completeness", "Ground.soundness", "ZR.nf_of_zfr", "Transfer.sourceModel", "Transfer.target_iff"):
    require(read("inventory.log").splitlines(), "DEPENDENCY\t" + dep)
coverage = read('coverage.log').split()
for theorem in read('roots.txt').splitlines():
    if coverage.count(theorem) != 2:
        raise SystemExit(f'Incomplete export coverage for {theorem}')
read('safe.txt')
hashes = read('exports.sha256').splitlines()
for unit in ('endpoints', 'safe', 'Challenge', 'Control', 'Solution'):
    name = unit + '.ndjson'
    digest = hashlib.sha256((root / name).read_bytes()).hexdigest()
    require(hashes, f'{digest}  {name}')
    require(read(unit + '-export.log'), digest)
    print('Verified', name, digest)
print('Evidence complete for the implemented checks. Audit 7 verified.')
