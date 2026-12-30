# Seven audits of the direct proof

The theorem Transfer.conNF_of_conZFR in [Consistency.lean](Consistency.lean) proves Con(ZFR) → Con(NF) for finite signed tableaux. It uses ZR.nf_direct in [DirectRoute.lean](DirectRoute.lean), which maps a Lean structure carrying ZR.ZFR to a nonempty NF structure in the same universe. The construction does not assume Choice inside the source model. Lean uses classical choice externally. No Reinhardt embedding is constructed. Its existence is the hypothesis.

These checks are adapted from the [audits on the main branch](https://github.com/zaljohar/Reinhardt-to-NF/blob/main/AUDIT.md), which concern the proof through a permutation model with atoms. The statements below concern this branch only.

## Seven audits

The judgments concern the displayed encodings. The tests do not mechanize all of the surrounding interpretation.

1. **Language fidelity.** NFdef.Fm has membership, equality, negation, conjunction and universal quantification. RNF.Sat interprets the same formulas with restricted domains, and Review.language proves that it is ordinary satisfaction when all domains are unrestricted. In ZR the language has membership, equality and terms built with j. There is no predicate for atoms. Pure formulas exclude j and parameter terms. Transfer.S has one unary function and one binary relation. Transfer.N has only the binary relation. Transfer.tr_ok and Transfer.nf_ok verify the interpretation under all assignments.
2. **Axiom fidelity.** ZR.ZF includes nonemptiness, extensionality, foundation, covering forms of pairing, union and power, infinity, separation and functional replacement. ZR.ZFR adds nontriviality and elementarity on pure formulas. Review.axiom_fidelity projects those two requirements. Transfer.source_iff proves that the explicit source sentences hold exactly when the structure extends to ZR.ZFR. Transfer.target_iff proves the corresponding equivalence with NFdef.NF. Plain.sentences gives the equivalence with a conventional list of axioms. ZR.zfsetZF shows that the base class has a model.
3. **Full schemes.** ZF.sep and ZF.repl range over all finite source formulas including j. NF comprehension ranges over formulas, natural levels, valuations and the variable being replaced. Review.schemes transfers comprehension from RNF to NFdef and supplies nonemptiness explicitly. Tests include singletons at level 10000 and a higher quantifier.
4. **One embedding.** Review.single_embedding shows that one and the same j fixes the ordinal L, sends the sequence s to its tail, and raises the levels while preserving every typed formula. Stress.not_onto proves that this j is never onto, so no automorphism is assumed silently.
5. **Induction and recursion.** ZR.om_ind requires definability and uses internal separation. ZR.j_nat applies it to fixed points. ZR.step1 obtains a fixed ordinal and a shifted sequence. The levels are numbered by the external natural numbers, and no external well-foundedness of the source membership relation is used.
6. **Axioms and dependencies.** Inventory.lean traverses types, bodies and inductive dependencies. It rejects sorryAx, unsafe or partial dependencies and any axiom outside propext, Classical.choice and Quot.sound. Review.dependencies recomposes the main steps. The graph inspector also requires that the names of the other route, such as the predicate for atoms, the class of models of ZF with atoms and the permutation model, do not occur in the exports at all.
7. **Syntactic relative consistency.** Review.syntactic proves the consistency implication. Transfer.no_refutation_transfer expands both predicates to the absence of finite proof trees. Transfer.finite_contradiction_transfer obtains a finite subset of ZFR with a refutation from any NF refutation.

The seven entries in audits.txt map these categories to checked theorems. Passing them does not automate every mathematical judgment in this document.

## Checks

- **Kernels.** The selected theorems and all safe declarations are exported and replayed by Lean's default and paranoid kernels, Lean4Lean, NanoDa, con-leche and con-ron. All modules are also compiled at trust level zero and replayed with leanchecker.
- **Statement comparison.** [Challenge.lean](verification/Challenge.lean) restates eight theorems, and the comparator checks that the project proves exactly those statements. [Control.lean](verification/Control.lean) weakens the consistency theorem to True and must be rejected.
- **Forbidden axioms.** NanoDa with an empty axiom allowlist must reject the exports.
- **Pinned inputs.** The list of declarations, the exports and the test inputs are compared with digests stored in the repository. The [tamper tests](verification/test_validator.py) alter copies of the report, and the validator must reject each of them.
- **Adversarial theorems.** [Stress.lean](Stress.lean) shows that elementarity for formulas with j would be contradictory, derives a universal set that belongs to itself in every model of NF, and blocks a disguised Russell formula. [ScopedNF.lean](ScopedNF.lean) and [PlainZFR.lean](PlainZFR.lean) prove that independent presentations of NF and ZFR have the same models.

## Limits

The challenge file shares its definitions with the project. Agreement of types cannot detect a shared wrong definition. The digests detect later changes against this snapshot. They do not show that the specification was written independently. The pins of this branch were generated from this branch's own build. Source consistency remains an assumption.
