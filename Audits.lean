import Stress
import Consistency
import ZFRtoNF
import ReinhardtToNF

namespace Review
universe u
open NFdef
variable {M : Type u}

-- Interpret every formula in the other file's language.
def translate : Fm → RNF.Fm
  | .mem i k => .mem i k
  | .eq i k => .eq i k
  | .neg a => .neg (translate a)
  | .and a b => .and (translate a) (translate b)
  | .all i a => .all i (translate a)

theorem language (E : M → M → Prop) (f : Fm) (v : ℕ → M) :
    RNF.Sat E (fun _ _ => True) (translate f) v ↔ Sat E f v := by
  induction f generalizing v <;> simp [translate, RNF.Sat, Sat, *]

theorem levels (t : ℕ → ℕ) (f : Fm) :
    RNF.Strat t (translate f) ↔ Strat t f := by
  induction f <;> simp [translate, RNF.Strat, Strat, *]

theorem schemes (E : M → M → Prop) (ne : Nonempty M) (h : RNF.NF E) : NF E := by
  refine ⟨ne, h.1, ?_⟩
  intro f t ht v i
  obtain ⟨y, hy⟩ := h.2 (translate f) t ((levels t f).mpr ht) v i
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

open ZR in
theorem single_automorphism (U : Type u) [ZFR U] :
    ∃ (N : Type u) (_ : LS N) (X F : N), ZFA N ∧ Function.Bijective (j : N → N) ∧
      Elt (j : N → N) ∧ Shift X (j X) F := zfa_with_shift U

open ZR in
theorem recursion (U : Type u) [ZFR U] : ∀ n : U, n ε om → j n = n :=
  fun _ hn => j_nat hn

-- Reassemble the two steps without invoking the final theorem.
open ZR in
theorem dependencies (U : Type u) [ZFR U] : ∃ (N : Type u) (E : N → N → Prop), NF E := by
  obtain ⟨N, _, X, F, h, b, e, s⟩ := single_automorphism U
  exact nf_of_zfa h b e s

-- Semantic contrapositive for comparison with the finite tableau statement below.
theorem semantic (bad : ¬ ∃ (N : Type u) (E : N → N → Prop), NF E) :
    ¬ ∃ U : Type u, Nonempty (ZR.ZFR U) := by
  rintro ⟨U, ⟨h⟩⟩
  exact bad (@ZR.nf_of_zfr U h)
end Review

theorem Review.syntactic : Ground.Consistent Transfer.ZFR → Ground.Consistent Transfer.NF :=
  Transfer.no_refutation_transfer

theorem Review.rejectFalse :
    Ground.Derivation (L := Transfer.N) {FirstOrder.Language.BoundedFormula.falsum} [] :=
  Ground.refute_falsum (by simp)
