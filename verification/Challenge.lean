import Audits
namespace Frozen
universe u
open ZR
theorem transfer (U : Type u) [ZFR U] : ∃ (M : Type u) (E : M → M → Prop), NFdef.NF E :=
  Review.dependencies U
theorem shift (U : Type u) [ZFR U] :
    ∃ (N : Type u) (_ : LS N) (X F : N), ZFA N ∧ Function.Bijective (j : N → N) ∧
      Elt (j : N → N) ∧ Shift X (j X) F := zfa_with_shift U
open RNF in
theorem graph {ι : Type u} [LinearOrder ι] [WellFoundedLT ι] (s : RNF.Sq ι)
    (J : Lv s → Lv s) (h : Elem In lv J) :
    ∃ (M : Type u) (E : M → M → Prop), Nonempty M ∧ NF E := nf_from_shift s J h
end Frozen
