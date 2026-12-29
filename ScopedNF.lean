import Consistency

/- Independent typing judgment. A binder can reset the type of a name.
The assignment outside the quantifier is unaffected. -/
namespace CrossNF
open NFdef
variable {M : Type}

def Scoped (t : ℕ → ℤ) : Fm → Prop
  | .mem i j => t j - t i = 1
  | .eq i j => t i = t j
  | .neg a => Scoped t a
  | .and a b => Scoped t a ∧ Scoped t b
  | .all i a => ∃ k : ℤ, Scoped (Function.update t i k) a

def holds (r : M → M → Prop) : Fm → (ℕ → M) → Prop
  | .mem i j, v => r (v i) (v j)
  | .eq i j, v => v i = v j
  | .neg a, v => holds r a v → False
  | .and a b, v => holds r a v ∧ holds r b v
  | .all i a, v => ∀ x, holds r a (fun j => if j = i then x else v j)

def Standard (r : M → M → Prop) : Prop :=
  Nonempty M ∧ (∀ y z, (∀ x, r x y ↔ r x z) → y = z) ∧
  ∀ a t, Scoped t a → ∀ (v : ℕ → M) i, ∃ y, ∀ x,
    r x y ↔ holds r a (fun j => if j = i then x else v j)

theorem assign (v : ℕ → M) i x :
    (fun j => if j = i then x else v j) = Function.update v i x := by
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [h]

theorem same (r : M → M → Prop) (a : Fm) (v : ℕ → M) : holds r a v ↔ Sat r a v := by
  induction a generalizing v <;> simp only [Sat, holds, assign, *]

theorem typed (t : ℕ → ℕ) (a : Fm) (h : Strat t a) :
    Scoped (fun n => (t n : ℤ)) a := by
  induction a with
  | mem i j => simp only [Strat] at h; simp [Scoped,h]
  | eq i j => simp only [Strat] at h; simp [Scoped,h]
  | neg a ih => exact ih h
  | and a b ih ik => exact ⟨ih h.1, ik h.2⟩
  | all i a ih =>
    refine ⟨t i, ?_⟩
    rw [Function.update_eq_self]
    exact ih h

def slot (t : ℕ → ℤ) (i : ℕ) := Encodable.encode (i, t i)
def readSlot (n : ℕ) := (Encodable.decode (α := ℕ × ℤ) n).getD (0,0)
def level (k : ℤ) (n : ℕ) := ((readSlot n).2 + k).toNat

@[simp] theorem read_slot (t i) : readSlot (slot t i) = (i, t i) := by
  unfold readSlot slot; rw [Encodable.encodek]; rfl

-- The lower bound depends on the finite formula, never on the range of t.
theorem compile (r : M → M → Prop) (a : Fm) (t : ℕ → ℤ) (h : Scoped t a) :
    ∃ b : Fm, (∃ K : ℤ, ∀ k ≥ K, Strat (level k) b) ∧
    ∀ w : ℕ → M, Sat r b w ↔ Sat r a (w ∘ slot t) := by
  induction a generalizing t with
  | mem i j =>
    refine ⟨.mem (slot t i) (slot t j), ⟨-t i, fun k hk => ?_⟩, fun _ => Iff.rfl⟩
    simp only [Scoped] at h
    simp only [Strat, level, read_slot]; omega
  | eq i j =>
    refine ⟨.eq (slot t i) (slot t j), ⟨0, fun k _ => ?_⟩, fun _ => Iff.rfl⟩
    simp only [Scoped] at h
    simp only [Strat, level, read_slot, h]
  | neg a ih =>
    obtain ⟨b,k,e⟩ := ih t h
    exact ⟨.neg b,k,fun w => not_congr (e w)⟩
  | and a b ih ik =>
    obtain ⟨c,⟨p,u⟩,e⟩ := ih t h.1
    obtain ⟨d,⟨q,v⟩,f⟩ := ik t h.2
    exact ⟨.and c d, ⟨max p q,fun k hk =>
      ⟨u k ((le_max_left _ _).trans hk),v k ((le_max_right _ _).trans hk)⟩⟩,
      fun w => and_congr (e w) (f w)⟩
  | all i a ih =>
    obtain ⟨z,hz⟩ := h
    let u := Function.update t i z
    obtain ⟨b,k,e⟩ := ih u hz
    refine ⟨.all (slot u i) b,k,fun w => ?_⟩
    rw [Sat, Sat]
    refine forall_congr' fun x => (e _).trans ?_
    have hv : Function.update w (slot u i) x ∘ slot u =
        Function.update (w ∘ slot t) i x := by
      funext j
      by_cases hj : j = i
      · subst j; simp
      · have ne : slot u j ≠ slot u i := fun q =>
          hj (congrArg Prod.fst (Encodable.encode_injective q))
        simp [Function.comp_apply, Function.update_of_ne hj, Function.update_of_ne ne]
        simp [slot,u,Function.update_of_ne hj]
    rw [hv]

theorem exactNF (r : M → M → Prop) : NF r ↔ Standard r := by
  constructor
  · intro h
    refine ⟨h.1,h.2.1,fun a t ha v i => ?_⟩
    obtain ⟨b,⟨K,hK⟩,e⟩ := compile r a t ha
    let w := fun n => v (readSlot n).1
    obtain ⟨y,hy⟩ := h.2.2 b (level K) (hK K le_rfl) w (slot t i)
    refine ⟨y,fun x => ?_⟩
    rw [hy, e, same]
    have hx : Function.update w (slot t i) x ∘ slot t =
        (fun j => if j = i then x else v j) := by
      funext j; by_cases hj : j = i
      · subst j; simp
      · have ne : slot t j ≠ slot t i := fun q =>
          hj (congrArg Prod.fst (Encodable.encode_injective q))
        simp [Function.update_of_ne ne, w, hj]
    rw [hx]
  · intro h
    refine ⟨h.1,h.2.1,fun a t ha v i => ?_⟩
    simpa only [same,assign] using h.2.2 a _ (typed t a ha) v i

open FirstOrder Language in
theorem sentences [Nonempty M] (r : M → M → Prop) :
    letI := Transfer.target r
    M ⊨ Transfer.NF ↔ Standard r :=
  (Transfer.target_iff r).trans (exactNF r)

-- A test that the two typing disciplines really differ on raw syntax.
def shadow := Fm.and (.mem 0 1) (.all 0 (.mem 1 0))
theorem shadow_test : Scoped (fun n => (n : ℤ) - 7) shadow ∧ ¬ ∃ t, Strat t shadow := by
  constructor
  · exact ⟨by simp [Scoped], -5, by simp [Scoped]⟩
  · rintro ⟨t,h⟩
    simp only [shadow,Strat] at h
    omega

#print axioms sentences
end CrossNF
