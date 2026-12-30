# From a measurable cardinal to NF, without forcing

This branch adds one result to the [direct branch](https://github.com/zaljohar/Reinhardt-to-NF/tree/direct): the Reinhardt embedding can be replaced by the embedding of a measurable cardinal. [Measurable.lean](Measurable.lean) proves:

> If a model of ZF has a nontrivial elementary embedding j of its universe into a transitive class M, definable from parameters, then there is a model of NF.

```lean
theorem ZR.nf_of_definable (U : Type u) [ZF U] (H : DefinableEmbedding U) :
    ∃ (N : Type u) (E : N → N → Prop), NFdef.NF E
```

In ZFC, the ultrapower embedding of a measurable cardinal is such a j. **That standard fact is not formalized here.** The paper is [Measurable-to-NF.pdf](paper/Measurable-to-NF.pdf) ([source](paper/Measurable-to-NF.tex)).

The proof finds a model that j maps elementarily into itself and that contains the critical sequence s. The paper uses L[s]. The Lean proof uses W, the class of all x such that, for every n, x is a member of jⁿ(y) for some y. The levels are then built inside that model as in the direct route. The paper's argument through L[s] itself is not formalized.

The build, Lean's paranoid kernel and `leanchecker` cover `Measurable.lean`, and the file fails to build if its two main theorems use any axiom beyond `propext`, `Classical.choice` and `Quot.sound`. The other checks described below cover only the proof from ZFR.

The rest of this file describes the direct route.

# Reinhardt to NF: the direct route

This is a self-contained proof of **Con(ZFR) → Con(NF)** by the direct route only, checked in Lean 4.37.1. ZFR is ZF, without Choice, with a nontrivial elementary embedding j of the universe into itself, where j may be used in Separation and Replacement. NF is Quine's New Foundations. The consistency of ZFR is assumed, not proved.

```lean
theorem Transfer.conNF_of_conZFR :
    Ground.Consistent Transfer.ZFR → Ground.Consistent Transfer.NF
```

The paper is [Direct-Route.pdf](paper/Direct-Route.pdf) ([source](paper/Direct-Route.tex)).

## The idea

The critical sequence s of j satisfies j(s) = s⁻, the same sequence without its first term. For each sequence u there is a set D(u) such that D(u⁻) is in bijection with the set of symmetric subsets of D(u). So D(s), D(s⁻), D(s⁻⁻), … are levels in which each level codes the symmetric subsets of the one before, and j moves each level to the next. The direct limit along j is a model of NF.

There is no forcing, no model with atoms and no permutation model. The language in Lean has only membership and j. The [main branch](https://github.com/zaljohar/Reinhardt-to-NF/tree/main) has the other proof, which goes through a permutation model with atoms.

## Files

| File | Content |
|---|---|
| [DirectRoute.lean](DirectRoute.lean) | `ZR.nf_direct`: every model of ZFR yields a model of NF |
| [Measurable.lean](Measurable.lean) | `ZR.nf_of_definable`: the same from a definable elementary embedding into a transitive class |
| [Consistency.lean](Consistency.lean) | the theories ZFR and NF in first-order syntax, and the consistency theorem |
| [Completeness.lean](Completeness.lean), [Tableau.lean](Tableau.lean), [Ground.lean](Ground.lean), [Clauses.lean](Clauses.lean), [TermModel.lean](TermModel.lean), [Realization.lean](Realization.lean) | a finite tableau calculus with its soundness and completeness |
| [PlainZFR.lean](PlainZFR.lean), [ScopedNF.lean](ScopedNF.lean) | equivalent presentations of the axioms of ZFR and NF |
| [Stress.lean](Stress.lean), [Audits.lean](Audits.lean) | further tests of the definitions, and the main theorems again by separate assembly |

The paper lists the Lean name of each lemma.

## Checks

The proof from ZFR has its own version of the larger set of checks on the main branch.

| Check | What it does |
|---|---|
| Kernels | Lean's default and paranoid kernels, Lean4Lean, NanoDa, con-leche and con-ron replay the exported proofs. `leanchecker` replays all modules |
| Statement comparison | The comparator checks eight restated theorems against the project, and must reject a weakened statement |
| Axioms | Only `propext`, `Classical.choice` and `Quot.sound` are used. A run that forbids them must fail |
| Dependencies | The proof graph must contain each step of the direct route, and nothing from the route through atoms |
| Audits | Seven groups of theorems test the definitions. See [AUDIT.md](AUDIT.md) |
| Tamper tests | A validator must reject sixteen altered copies of the evidence |

The [workflow](.github/workflows/verification.yml) runs all of this on every push, then downloads its own evidence and replays it again. Each run keeps its logs and proof exports as downloadable archives. The pinned digests in [verification](verification) were generated from this branch's own build. A change to a proof needs reviewed new pins.

To run the checks on Linux, with elan, Python 3, zstd and Bubblewrap installed, use a clean checkout:

```bash
bash cache.sh
bash verify.sh
```

## Provenance

The graph and the two codes are adapted from a [four-page AI-generated manuscript](https://github.com/zaljohar/HANSON-PROOF/blob/main/paper/boffa-zfc.pdf) communicated by James E. Hanson. The passage from a power-set shift to NF goes back to Boffa. The six general logic modules come from [boffaMac-to-NF at 96e1b9f](https://github.com/zaljohar/boffaMac-to-NF/tree/96e1b9feb3e77e63a759d229054c8332e49fbcc4/Boffa-MacLane-to-NF). `Consistency.lean`, `PlainZFR.lean`, `ScopedNF.lean`, `Stress.lean`, `Audits.lean` and the verification suite come from the main branch. `ScopedNF.lean` is unchanged, and the others are adapted to `ZR.nf_direct` and to a language without atoms. `DirectRoute.lean` and the paper were developed with the assistance of the AI system Claude. The main branch credits OpenAI Codex for assistance with its Lean files.
