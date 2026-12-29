# Reinhardt to NF

**Con(ZFR) → Con(NF)** is proved in Lean 4.37.1 for a finite signed tableau calculus. The source is ZF with a nontrivial elementary self-embedding j, usable in Separation and Replacement. The conclusion is consistency of Quine’s New Foundations. The theorem assumes source consistency.

```lean
theorem Transfer.conNF_of_conZFR :
    Ground.Consistent Transfer.ZFR → Ground.Consistent Transfer.NF
```

[Consistency.lean](Consistency.lean) defines the first-order theories and proves that their models match the intended structures. [Completeness.lean](Completeness.lean) defines consistency as absence of a finite derivation of contradiction. The proof uses completeness, the uploaded model construction ZR.nf_of_zfr, and soundness. Transfer.finite_contradiction_transfer also proves that an NF refutation entails a refutation from finitely many ZFR sentences.

The two uploads remain byte-for-byte unchanged. The separate RNF.nf_from_shift assumes an elementary level shift. It is independent of the new derivation. See [the seven audits](AUDIT.md) for the exact assumptions and proof route.

The [inventory](evidence/inventory.log) counts 2,369 safe declarations including 1,413 theorems across thirteen modules. Their closure uses only propext, Classical.choice and Quot.sound. It reaches none of the 30 excluded unsafe or partial companions.

## Verification results

| Lock | Local evidence |
|---|---|
| 1. Lake comparator | [Eight matching theorem types](evidence/comparison.log) and [rejected weakened statement](evidence/changed-statement.log) |
| 2. Lean paranoid kernel | Accepted [48 selected roots](evidence/endpoints-paranoid.log) and [all safe roots](evidence/safe-paranoid.log), as did Lean’s default kernel |
| 3. con-leche | Verified mode accepted 9,713 and 11,001 declarations respectively |
| 4. con-ron | Verified mode accepted 9,713 and 11,001 declarations respectively |
| 5. Strict NanoDa and Lean4Lean | [Both strict runs passed](evidence/replay-status.txt), [forbidden axiom rejected](evidence/forbidden.log). Lean4Lean checked 9,710 and 10,998 declarations |

Lake replay used Bubblewrap. Standalone strict NanoDa ran directly on the same exports. The tools count inductive blocks and built-ins differently. The [coverage check](evidence/coverage.log) confirms all 48 named theorems in both exports. The [reference challenge](verification/Challenge.lean) was prepared during this review and shares project definitions. The five locks check formal acceptance within that scope.

## Reproduce

On Linux with elan, Git, Python 3, zstd and Bubblewrap with user namespaces enabled, run from the repository root in a clean checkout.

```bash
bash cache.sh
bash verify.sh
```

The [workflow](.github/workflows/verification.yml) runs on push, pull request and manual dispatch. Each run uploads the available report directory, including logs, checksums, the semantic review, both proof exports and the three comparison inputs. Incomplete checks have no passing result. The evidence directory records the local review. Rebuilding writes new outputs under report/.

The inventory, comparison scaffolding and private mount helper adapt the verification approach and code in [zaljohar/boffaMac-to-NF](https://github.com/zaljohar/boffaMac-to-NF/tree/main/Boffa-MacLane-to-NF/verification).

## Adversarial checks and the artifact trust boundary

[PlainZFR](PlainZFR.lean), [ScopedNF](ScopedNF.lean) and [Stress](Stress.lean) are built at trust level zero. Their ten selected roots join the other theorem checks. These include equivalences with exact ZFR axioms and NF comprehension with scoped integer types. The comparator checks both equivalences. See [AUDIT.md](AUDIT.md) for the interpretation of the seven audit groups.

The validator assumes a trusted checkout at the expected commit. Each run regenerates the safe declaration list and five exports, then checks them against [the pinned inventory](verification/safe.txt) and [digests](verification/exports.sha256). Changing a proof or toolchain can require a reviewed update to these references. CI never replaces the references with downloaded values. Inspect the source change, regenerated roots, graph and independent replay results before approving new pins. The comparison proofs share definitions with the project.

The Actions job checks disposable corrupted copies, then uploads two archives. The main archive holds the logs, audit groups and two proof exports. The comparison archive holds the other three exports. After downloading both, the runner compares every file with the pre-upload output and runs the five locks again in a fresh directory. A separate receipt archive records the file digests and this replay. The receipt supplements the pinned checks. It shares the same runner and is not a third-party attestation.

To check a release, extract the two verification archives into one directory and keep the receipt separate. In the matching clean checkout, set REPORT to the extracted directory and run

```bash
python3 verification/test_validator.py "$REPORT" "$(git rev-parse HEAD)"
bash verification/verify_download.sh "$REPORT" "$(git rev-parse HEAD)"
```

Use the GitHub run's archive digests to establish the origin of downloaded logs. The Python validator checks their structure, then reconstructs the proof dependency graphs from the pinned bytes. Running the shell command also verifies those bytes with the kernels. The earlier version at 8d42170 could accept an altered inventory, a blank solution source or substituted proof exports with rewritten checksums. The [mutation suite](verification/test_validator.py) requires rejection of each case.

## Provenance

The six general logic modules Tableau, Ground, Clauses, Realization, TermModel and Completeness come from [zaljohar/boffaMac-to-NF at 96e1b9f](https://github.com/zaljohar/boffaMac-to-NF/tree/96e1b9feb3e77e63a759d229054c8332e49fbcc4/Boffa-MacLane-to-NF). The ZFR and NF encodings and their consistency proof were developed here. No Boffa hypothesis is added to ZFR.
