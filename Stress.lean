import PlainZFR
import ScopedNF

namespace Stress
open FirstOrder Language

-- This direction would be impossible if the source silently assumed
-- the surjective map used on the later model with atoms.
open ZR in
theorem not_onto {M : Type} [ZFR M] : ¬ Function.Surjective (j : M → M) := by
  intro onto
  obtain ⟨a,ha⟩ := ZFR.nontriv (U := M)
  apply ha
  refine ep_ind (P := fun x : M => j x = x) (by dfn) ?_ a
  intro x ih
  apply ZF.ext
  intro z
  constructor
  · intro hz
    obtain ⟨t,rfl⟩ := onto z
    have ht := j_mem.mpr hz
    rwa [ih t ht]
  · intro hz
    exact (ih z hz) ▸ (j_mem.mp hz)

-- Strengthening elementarity to the expanded language would be dangerous:
-- it can express that a given element is moved and every element of it fixed.
open ZR in
theorem expanded_impossible {M : Type} [ZFR M]
    (h : ∀ f : Fm, ∀ w v : ℕ → M, Sat w f v ↔ Sat w f (j ∘ v)) : False := by
  -- The actual contradiction uses a formula with j and no parameters.
  let allFixed := Fm.all (.neg (.and (.mem (.v 0) (.v 1)) (.neg (.eq (.a (.v 0)) (.v 0)))))
  have fix : ∀ x : M, j x = x := by
    refine ep_ind (P := fun x : M => j x = x) (by dfn) ?_
    intro x ih
    by_contra hx
    have hf : Sat (fun _ => x) allFixed (fun _ => x) :=
      fun z p => p.2 (ih z p.1)
    have next := (h allFixed (fun _ => x) (fun _ => x)).mp hf
    -- For an arbitrary moved x, x need not lie in j(x).
    -- Use extensionality and the fixed members of both sets.
    apply hx
    apply ZF.ext
    intro z
    constructor
    · intro hz
      have ez : j z = z := by
        by_contra hn
        exact next z ⟨hz,hn⟩
      exact j_mem.mpr (by rw [ez]; exact hz)
    · intro hz
      have e := j_mem.mp hz
      rwa [ih z hz] at e
  obtain ⟨x,hx⟩ := ZFR.nontriv (U := M)
  exact hx (fix x)

open NFdef in
theorem universal {M : Type} (r : M → M → Prop) (h : NF r) :
    ∃ u, (∀ x, r x u) ∧ r u u := by
  obtain ⟨a⟩ := h.1
  obtain ⟨u,hu⟩ := h.2.2 (.eq 0 0) (fun _ => 0) rfl (fun _ => a) 0
  exact ⟨u,fun x => (hu x).mpr rfl,(hu u).mpr rfl⟩

open NFdef in
theorem diagonal {M : Type} (r : M → M → Prop) (v : ℕ → M) :
    ¬ ∃ y, ∀ x, r x y ↔ Sat r (.all 1 (.neg (.and (.eq 0 1) (.mem 0 1))))
      (Function.update v 0 x) := by
  rintro ⟨y,h⟩
  have e := h y
  simp [Sat] at e

open NFdef in
theorem no_alias (t : ℕ → ℕ) :
    ¬ Strat t (.all 1 (.neg (.and (.eq 0 1) (.mem 0 1)))) := by
  simp only [Strat]; omega

-- Every ordinary target structure is represented by its binary relation.
theorem all_targets {M : Type} (s : Transfer.N.Structure M) :
    ∃ r, s = Transfer.target r := by
  let r : M → M → Prop := fun a b => @Structure.RelMap Transfer.N M s 2 Transfer.R.mem ![a,b]
  refine ⟨r, ?_⟩
  cases s with
  | mk f g =>
    congr 1
    · funext k t; exact Empty.elim t
    · funext k R
      change Transfer.R k at R
      cases R
      funext v
      change g Transfer.R.mem v = g Transfer.R.mem ![v 0,v 1]
      congr 1; funext i; fin_cases i <;> rfl

-- Use the independent characterizations on both sides.
theorem crossed : Ground.Consistent Transfer.ZFR → Ground.Consistent Transfer.NF := by
  intro h
  obtain ⟨D⟩ := Ground.completeness h
  have src := (Plain.sentences (M := D)).mp D.is_model
  obtain ⟨z,_⟩ := @Plain.backwards D Transfer.source (fun _ h => h) src
  obtain ⟨M,r,nf⟩ := @ZR.nf_of_zfr D z
  let s := Transfer.target r
  have ne := nf.1
  have model : M ⊨ Transfer.NF := (CrossNF.sentences r).mpr ((CrossNF.exactNF r).mp nf)
  exact Ground.soundness ⟨Theory.ModelType.of Transfer.NF M⟩

#print axioms not_onto
#print axioms expanded_impossible
#print axioms crossed
end Stress
