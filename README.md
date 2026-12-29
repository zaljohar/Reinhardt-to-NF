# Reinhardt to NF

Given a model of ZFR, **ZR.nf_of_zfr constructs a model of Quine’s New Foundations**. The separate RNF.nf_from_shift theorem assumes an elementary level shift. Both uploaded Lean sources are byte-for-byte unchanged. See [the seven audits](AUDIT.md) for the precise assumptions and limitations.

Lean 4.37.1 checked both sources and Audits.lean at trust level zero. The [inventory](evidence/inventory.log) counts 1,733 safe declarations including 1,028 theorems in the three modules. Their closure uses only propext, Classical.choice and Quot.sound. It reaches none of the 18 excluded unsafe or partial companions.

## Verification results

| Lock | Local evidence |
|---|---|
| 1. Lake comparator | [Three matching theorem types](evidence/comparison.log) and [rejected weakened statement](evidence/changed-statement.log) |
| 2. Lean paranoid kernel | Accepted [24 selected roots](evidence/endpoints-paranoid.log) and [all safe roots](evidence/safe-paranoid.log), as did Lean’s default kernel |
| 3. con-leche | Verified mode accepted 3,559 and 4,747 declarations respectively |
| 4. con-ron | Verified mode accepted 3,559 and 4,747 declarations respectively |
| 5. Strict NanoDa and Lean4Lean | [Both strict runs passed](evidence/replay-status.txt), [forbidden axiom rejected](evidence/forbidden.log). Lean4Lean checked 3,556 and 4,744 declarations |

Lake replay used Bubblewrap. Standalone strict NanoDa ran directly on the same exports. The tools count inductive blocks and built-ins differently. The [coverage check](evidence/coverage.log) confirms all 24 named theorems in both exports. The [reference challenge](verification/Challenge.lean) was prepared during this review and shares project definitions. The five locks check formal acceptance within that scope.

**Audit 7 remains open.** This project proves semantic model transfer. A formal syntactic consistency implication would require additional proof-theoretic work. A successful workflow reports only the implemented checks.

## Reproduce

On Linux with elan, Git, Python 3, zstd and Bubblewrap with user namespaces enabled, run from the repository root in a clean checkout.

```bash
bash cache.sh
bash verify.sh
```

The [workflow](.github/workflows/verification.yml) runs on push, pull request and manual dispatch. Each run uploads the available report directory, including logs, checksums, the semantic review, both proof exports and the three comparison inputs. Incomplete checks have no passing result. The evidence directory records the local review. Rebuilding writes new outputs under report/.

The inventory, comparison scaffolding and private mount helper adapt the verification approach and code in [zaljohar/boffaMac-to-NF](https://github.com/zaljohar/boffaMac-to-NF/tree/main/Boffa-MacLane-to-NF/verification).

After uploading, Actions downloads the archive and checks the commit, logs, expected rejections, theorem coverage and export digests. Run `python3 verification/check_artifact.py PATH_TO_EXTRACTED_REPORT "$(git rev-parse HEAD)"` to repeat this check against the same checkout.
