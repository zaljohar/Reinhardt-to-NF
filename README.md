# Reinhardt to NF

**Con(ZFR) → Con(NF)** is proved in Lean 4.37.1 for a finite signed tableau calculus. The source is ZF with a nontrivial elementary self-embedding j, usable in Separation and Replacement. The conclusion is consistency of Quine’s New Foundations. The theorem assumes source consistency.

```lean
theorem Transfer.conNF_of_conZFR :
    Ground.Consistent Transfer.ZFR → Ground.Consistent Transfer.NF
```

[Consistency.lean](Consistency.lean) defines the first-order theories and proves that their models match the intended structures. [Completeness.lean](Completeness.lean) defines consistency as absence of a finite derivation of contradiction. The proof uses completeness, the uploaded model construction ZR.nf_of_zfr, and soundness. Transfer.finite_contradiction_transfer also proves that an NF refutation entails a refutation from finitely many ZFR sentences.

The two uploads remain byte-for-byte unchanged. The separate RNF.nf_from_shift assumes an elementary level shift. It is independent of the new derivation. See [the seven audits](AUDIT.md) for the exact assumptions and proof route.

The [inventory](evidence/inventory.log) counts 2,107 safe declarations including 1,233 theorems across ten modules. Their closure uses only propext, Classical.choice and Quot.sound. It reaches none of the 22 excluded unsafe or partial companions.

## Verification results

| Lock | Local evidence |
|---|---|
| 1. Lake comparator | [Six matching theorem types](evidence/comparison.log) and [rejected weakened statement](evidence/changed-statement.log) |
| 2. Lean paranoid kernel | Accepted [38 selected roots](evidence/endpoints-paranoid.log) and [all safe roots](evidence/safe-paranoid.log), as did Lean’s default kernel |
| 3. con-leche | Verified mode accepted 9,448 and 10,578 declarations respectively |
| 4. con-ron | Verified mode accepted 9,448 and 10,578 declarations respectively |
| 5. Strict NanoDa and Lean4Lean | [Both strict runs passed](evidence/replay-status.txt), [forbidden axiom rejected](evidence/forbidden.log). Lean4Lean checked 9,445 and 10,575 declarations |

Lake replay used Bubblewrap. Standalone strict NanoDa ran directly on the same exports. The tools count inductive blocks and built-ins differently. The [coverage check](evidence/coverage.log) confirms all 38 named theorems in both exports. The [reference challenge](verification/Challenge.lean) was prepared during this review and shares project definitions. The five locks check formal acceptance within that scope.

## Reproduce

On Linux with elan, Git, Python 3, zstd and Bubblewrap with user namespaces enabled, run from the repository root in a clean checkout.

```bash
bash cache.sh
bash verify.sh
```

The [workflow](.github/workflows/verification.yml) runs on push, pull request and manual dispatch. Each run uploads the available report directory, including logs, checksums, the semantic review, both proof exports and the three comparison inputs. Incomplete checks have no passing result. The evidence directory records the local review. Rebuilding writes new outputs under report/.

The inventory, comparison scaffolding and private mount helper adapt the verification approach and code in [zaljohar/boffaMac-to-NF](https://github.com/zaljohar/boffaMac-to-NF/tree/main/Boffa-MacLane-to-NF/verification).

The main artifact contains the logs and two proof exports. The comparison artifact contains the three comparator exports. Extract both ZIPs into one directory. After uploading, Actions downloads both archives and checks the commit, logs, expected rejections, theorem coverage and export digests. Run `python3 verification/check_artifact.py PATH_TO_EXTRACTED_REPORT "$(git rev-parse HEAD)"` to repeat this check against the same checkout.


## Provenance

The six general logic modules Tableau, Ground, Clauses, Realization, TermModel and Completeness come from [zaljohar/boffaMac-to-NF at 96e1b9f](https://github.com/zaljohar/boffaMac-to-NF/tree/96e1b9feb3e77e63a759d229054c8332e49fbcc4/Boffa-MacLane-to-NF). The ZFR and NF encodings and their consistency proof were developed here. No Boffa hypothesis is added to ZFR.
