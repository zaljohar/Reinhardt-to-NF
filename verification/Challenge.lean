import Audits
namespace Frozen
universe u
open ZR
theorem transfer (U : Type u) [ZFR U] : ∃ (M : Type u) (E : M → M → Prop), NFdef.NF E :=
  Review.dependencies U
theorem sequence {U : Type u} [ZFR U] :
    ∃ L s : U, On L ∧ Sq L s ∧ j L = L ∧ j s = sh s := by
  obtain ⟨L, s, a, b, c, d, _⟩ := Review.single_embedding U
  exact ⟨L, s, a, b, c, d⟩
open RNF in
theorem levels {W : Type u} {E : W → W → Prop} {lev : W → ℕ} {J : W → W}
    (h : Elem E lev J) (ne : ∀ n, ∃ x, lev x = n)
    (ext : ∀ y z, lev z = lev y → lev y ≠ 0 →
      (∀ x, lev x + 1 = lev y → (E x y ↔ E x z)) → y = z)
    (comp : ∀ a ty, NFdef.Strat ty a → ∀ k v, (∀ i, lev (v i) = k + ty i) →
      ∀ i, ∃ y, lev y = k + ty i + 1 ∧
        ∀ x, lev x = k + ty i → (E x y ↔ TSat E lev k ty a (Function.update v i x))) :
    NF (LE h) := RNF.nf_of_elem _ _ _ h ne ext comp
end Frozen

theorem Frozen.consistency :
    Ground.Consistent Transfer.ZFR → Ground.Consistent Transfer.NF :=
  Review.syntactic

theorem Frozen.expanded :
    (¬ Tableau.Refute (Ground.Bad Transfer.ZFR) Ground.supp Ground.inst []) →
    (¬ Tableau.Refute (Ground.Bad Transfer.NF) Ground.supp Ground.inst []) :=
  Review.syntactic

theorem Frozen.finiteTransfer (h : Ground.Derivation Transfer.NF []) :
    ∃ s : Finset Transfer.S.Sentence, (s : Transfer.S.Theory) ⊆ Transfer.ZFR ∧
      Ground.Derivation (s : Transfer.S.Theory) [] :=
  Transfer.finite_contradiction_transfer h

open FirstOrder Language in
theorem Frozen.plain {M : Type} [Transfer.S.Structure M] [Nonempty M] :
    M ⊨ Transfer.ZFR ↔ Plain.Standard (@ZR.LS.E M Transfer.source) (@ZR.LS.j M Transfer.source) :=
  Plain.sentences

open FirstOrder Language in
theorem Frozen.scoped {M : Type} [Nonempty M] (r : M → M → Prop) :
    letI := Transfer.target r
    M ⊨ Transfer.NF ↔ CrossNF.Standard r :=
  CrossNF.sentences r
