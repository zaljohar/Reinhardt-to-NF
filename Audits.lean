import Stress
import Consistency
import DirectRoute

namespace Review
universe u
open NFdef
variable {M : Type u}

-- The levels interpret the same formulas with restricted domains. With
-- unrestricted domains this is ordinary satisfaction.
theorem language (E : M → M → Prop) (f : Fm) (v : ℕ → M) :
    RNF.Sat E (fun _ _ => True) f v ↔ Sat E f v := by
  induction f generalizing v <;> simp [RNF.Sat, Sat, *]

theorem schemes (E : M → M → Prop) (ne : Nonempty M) (h : RNF.NF E) : NF E := by
  refine ⟨ne, h.1, ?_⟩
  intro f t ht v i
  obtain ⟨y, hy⟩ := h.2 f t ht v i
  exact ⟨y, fun x => (hy x).trans (language E f _)⟩

theorem comprehension (E : M → M → Prop) (h : NF E) (a : M) :
    ∃ y, ∀ x, E x y ↔ x = a := by
  obtain ⟨y, hy⟩ := h.2.2 (.eq 0 1) (fun _ => 10000) rfl (fun _ => a) 0
  exact ⟨y, by simpa [Sat] using hy⟩

theorem badCycle (t : ℕ → ℕ) : ¬ Strat t (.and (.mem 0 1) (.mem 1 0)) := by
  simp only [Strat]
  omega

theorem higherBinder : Strat id (.all 2 (.and (.mem 0 1) (.mem 1 2))) := ⟨rfl,rfl⟩

open ZR in
theorem axiom_fidelity (U : Type u) [ZFR U] :
    (∃ x : U, j x ≠ x) ∧ (∀ f : ZR.Fm, f.pure → ∀ w v : ℕ → U,
      ZR.Sat w f v ↔ ZR.Sat w f (fun n => j (v n))) :=
  ⟨ZFR.nontriv, ZFR.elem⟩

-- One embedding j shifts the sequence, fixes the ordinal and raises the levels.
open ZR in
theorem single_embedding (U : Type u) [ZFR U] :
    ∃ (L s : U) (_ : On L) (_ : Sq L s) (hL : j L = L) (hs : j s = sh s),
      RNF.Elem LIn lev (Jl hL hs) := by
  obtain ⟨L, s, oL, ss, hL, hs⟩ := step1 (U := U)
  exact ⟨L, s, oL, ss, hL, hs, Jl_elem hL hs⟩

open ZR in
theorem recursion (U : Type u) [ZFR U] : ∀ n : U, n ε om → j n = n :=
  fun _ hn => j_nat hn

-- Reassemble the steps without invoking the final theorem.
open ZR in
theorem dependencies (U : Type u) [ZFR U] : ∃ (N : Type u) (E : N → N → Prop), NF E := by
  obtain ⟨L, s, oL, ss, hL, hs, h⟩ := single_embedding U
  have sq : ∀ n, Sq L (se s n) := fun n => by
    induction n with
    | zero => exact ss
    | succ n ih => rw [se_succ]; exact ih.sh
  obtain ⟨x, _⟩ := lv_ne (L := L) (s := s) 0
  exact ⟨_, _, schemes _ ⟨Quotient.mk (RNF.lim h) x⟩
    (RNF.nf_of_elem _ _ _ h lv_ne (lv_ext oL sq) (lv_comp oL sq))⟩

-- Semantic contrapositive for comparison with the finite tableau statement below.
theorem semantic (bad : ¬ ∃ (N : Type u) (E : N → N → Prop), NF E) :
    ¬ ∃ U : Type u, Nonempty (ZR.ZFR U) := by
  rintro ⟨U, ⟨h⟩⟩
  exact bad (@ZR.nf_direct U h)
end Review

theorem Review.syntactic : Ground.Consistent Transfer.ZFR → Ground.Consistent Transfer.NF :=
  Transfer.no_refutation_transfer

theorem Review.rejectFalse :
    Ground.Derivation (L := Transfer.N) {FirstOrder.Language.BoundedFormula.falsum} [] :=
  Ground.refute_falsum (by simp)
