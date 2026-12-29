import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Monotone.Basic
import Mathlib.Order.WellFounded
import Mathlib.Tactic.Tauto
set_option linter.all false
/-! The coloured graph over strictly increasing sequences, and its homogeneity. -/
universe u
namespace RNF
section Part1
def Sq (ι : Type u) [LinearOrder ι] := {f : ℕ → ι // StrictMono f}
variable {ι : Type u} [LinearOrder ι]
def shift (f : Sq ι) : Sq ι := ⟨fun n => f.1 (n+1), fun _ _ h => f.2 (Nat.succ_lt_succ h)⟩
def Le (v w : Sq ι) : Prop := ∀ n, v.1 n ≤ w.1 n
def Compat (v w : Sq ι) : Prop := Le v (shift w) ∧ Le w (shift v)

variable [WellFoundedLT ι]
/-- a record: colours of a list, equalities and edges inside it, and with a second list -/
def Rec' (a : ι) (C : ∀ b, b < a → Type u) : Type u :=
  List (Σ b : {b // b < a}, {v : Sq ι // v.1 0 = b.1} × C b.1 b.2) ×
    (ℕ → ℕ → Prop) × (ℕ → ℕ → Prop) × (ℕ → ℕ → Prop) × (ℕ → ℕ → Prop)
def Cf : ι → Type u := (wellFounded_lt (α := ι)).fix (fun a C => Set (Rec' a C))
abbrev Rec (a : ι) : Type u := Rec' a (fun b _ => Cf b)
theorem Cf_eq (a : ι) : Cf a = Set (Rec a) := WellFounded.fix_eq _ _ a
def dec (a : ι) : Cf a ≃ Set (Rec a) := Equiv.cast (Cf_eq a)
variable (ι) in
abbrev Color := Σ v : Sq ι, Cf (v.1 0)

variable (ι) in
inductive Tr : Type u
  | mk (n : ℕ) (b : Color ι) (F : List Tr) : Tr
def Tr.st : Tr ι → ℕ | .mk n _ _ => n
def Tr.col : Tr ι → Color ι | .mk _ b _ => b
def Tr.nb : Tr ι → List (Tr ι) | .mk _ _ F => F
inductive Ok : Tr ι → Prop
  | mk (n b F) : (∀ y ∈ F, Ok y) → (∀ y ∈ F, y.st < n ∧ Compat y.col.1 b.1) → Ok (.mk n b F)
theorem Ok.sub {x : Tr ι} (h : Ok x) : ∀ y ∈ x.nb, Ok y := by cases h with | mk n b F a c => exact a
theorem Ok.lt {x : Tr ι} (h : Ok x) : ∀ y ∈ x.nb, y.st < x.st ∧ Compat y.col.1 x.col.1 := by
  cases h with | mk n b F a c => exact c
variable (ι) in
def V := {x : Tr ι // Ok x}
def st (x : V ι) : ℕ := x.1.st
def col (x : V ι) : Color ι := x.1.col
def nb (x : V ι) : List (V ι) := x.1.nb.pmap Subtype.mk x.2.sub
theorem nb_val (x : V ι) : (nb x).map Subtype.val = x.1.nb := by
  show (x.1.nb.pmap (Subtype.mk (p := Ok)) x.2.sub).map Subtype.val = _
  simp [List.map_pmap]
theorem nb_lt {x y : V ι} (h : y ∈ nb x) : st y < st x ∧ Compat (col y).1 (col x).1 :=
  x.2.lt y.1 (by rw [← nb_val]; exact List.mem_map_of_mem h)
theorem V_ext {x y : V ι} (a : st x = st y) (b : col x = col y) (c : nb x = nb y) : x = y := by
  have c' := congrArg (List.map Subtype.val) c
  rw [nb_val, nb_val] at c'
  obtain ⟨⟨n, p, F⟩, hx⟩ := x; obtain ⟨⟨m, q, G⟩, hy⟩ := y
  simp only [st, col, Tr.st, Tr.col, Tr.nb] at a b c'
  subst a b c'; rfl
theorem mkV (n : ℕ) (b : Color ι) (L : List (V ι)) (h : ∀ y ∈ L, st y < n ∧ Compat (col y).1 b.1) :
    ∃ x : V ι, st x = n ∧ col x = b ∧ nb x = L := by
  have ok : Ok (.mk n b (L.map Subtype.val)) := by
    constructor
    · intro y hy; obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy; exact z.2
    · intro y hy; obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy; exact h z hz
  refine ⟨⟨_, ok⟩, rfl, rfl, ?_⟩
  apply List.map_injective_iff.mpr Subtype.val_injective
  exact nb_val (⟨_, ok⟩ : V ι)
def adj (x y : V ι) : Prop := y ∈ nb x ∨ x ∈ nb y
theorem Compat.symm {v w : Sq ι} (h : Compat v w) : Compat w v := ⟨h.2, h.1⟩
theorem adj_compat {x y : V ι} (h : adj x y) : Compat (col x).1 (col y).1 :=
  h.elim (fun h => (nb_lt h).2.symm) (fun h => (nb_lt h).2)

structure PI (R : V ι → V ι → Prop) : Prop where
  col : ∀ {x y}, R x y → col x = col y
  eq : ∀ {x y x' y'}, R x y → R x' y' → (x = x' ↔ y = y')
  adj : ∀ {x y x' y'}, R x y → R x' y' → (adj x x' ↔ adj y y')
structure Good (R : V ι → V ι → Prop) (O : List (V ι × V ι)) : Prop extends PI R where
  inO : ∀ p ∈ O, R p.1 p.2
  bd : ∃ m, ∀ x y, R x y → st x < m
  br : ∃ m, ∀ x y, R x y → st y < m
  cd : ∀ x y, R x y → (x, y) ∉ O → ∀ z ∈ nb x, ∃ w, R z w
  cr : ∀ x y, R x y → (x, y) ∉ O → ∀ z ∈ nb y, ∃ w, R w z
theorem Good.flip {R : V ι → V ι → Prop} {O} (h : Good R O) : Good (fun x y => R y x) (O.map Prod.swap) where
  col a := (h.col a).symm
  eq a b := (h.eq a b).symm
  adj a b := (h.adj a b).symm
  inO p hp := by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact h.inO q hq
  bd := let ⟨m, hm⟩ := h.br; ⟨m, fun x y a => hm y x a⟩
  br := let ⟨m, hm⟩ := h.bd; ⟨m, fun x y a => hm y x a⟩
  cd x y a n := h.cr y x a fun q => n (List.mem_map.mpr ⟨(y, x), q, rfl⟩)
  cr x y a n := h.cd y x a fun q => n (List.mem_map.mpr ⟨(y, x), q, rfl⟩)

theorem split_eq {α : Type*} (P : α → Prop) : ∀ (A A' B B' : List α), (∀ a ∈ A, P a) → (∀ a ∈ A', P a) →
    (∀ b ∈ B, ¬ P b) → (∀ b ∈ B', ¬ P b) → A ++ B = A' ++ B' → A = A'
  | [], [], _, _, _, _, _, _, _ => rfl
  | [], a :: A', B, B', _, h, k, _, e => by
      simp only [List.nil_append] at e; subst e; exact absurd (h a (by simp)) (k a (by simp))
  | a :: A, [], B, B', h, _, _, k, e => by
      simp only [List.nil_append] at e; subst e; exact absurd (h a (by simp)) (k a (by simp))
  | a :: A, a' :: A', B, B', h, h', k, k', e => by
      simp only [List.cons_append, List.cons.injEq] at e
      rw [e.1, split_eq P A A' B B' (fun x hx => h x (by simp [hx])) (fun x hx => h' x (by simp [hx])) k k' e.2]

/-- Add a whole stage to the domain. -/
theorem step {R : V ι → V ι → Prop} {O} (h : Good R O) (n : ℕ) (cov : ∀ x, st x < n → ∃ y, R x y) :
    ∃ R', Good R' O ∧ (∀ x y, R x y → R' x y) ∧ ∀ x, st x < n+1 → ∃ y, R' x y := by
  classical
  obtain ⟨m, hm⟩ := h.br
  let f : V ι → V ι := fun x => if q : ∃ y, R x y then q.choose else x
  have hf : ∀ x y, R x y → R x (f x) := fun x y a => by
    have q : ∃ y, R x y := ⟨y, a⟩
    simp only [f, dif_pos q]; exact q.choose_spec
  have hf' : ∀ x y, R x y → f x = y := fun x y a => (h.eq (hf x y a) a).mp rfl
  let L : V ι → List (V ι) := fun x => ((O.filter fun p => decide (x ∈ nb p.1)).map Prod.snd)
  have memL : ∀ x y, y ∈ L x ↔ ∃ p ∈ O, x ∈ nb p.1 ∧ p.2 = y := by
    intro x y; simp only [L, List.mem_map, List.mem_filter, decide_eq_true_eq, and_assoc]
  have nbcov : ∀ x, st x = n → ∀ z ∈ nb x, R z (f z) := fun x hx z hz => by
    obtain ⟨y, hy⟩ := cov z (by have := (nb_lt hz).1; omega)
    exact hf z y hy
  have ex : ∀ x, st x = n → ∃ y, st y = m ∧ col y = col x ∧ nb y = (nb x).map f ++ L x := by
    intro x hx
    refine mkV m (col x) _ ?_
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      have := nbcov x hx z hz
      exact ⟨hm _ _ this, by rw [← h.col this]; exact (nb_lt hz).2⟩
    · obtain ⟨p, hp, q, rfl⟩ := (memL x y).mp hy
      have := h.inO p hp
      exact ⟨hm _ _ this, by rw [← h.col this]; exact (nb_lt q).2.symm⟩
  let N : V ι → V ι → Prop := fun x y => st x = n ∧ (¬ ∃ y, R x y) ∧ st y = m ∧ col y = col x ∧ nb y = (nb x).map f ++ L x
  have Nfun : ∀ {x y y'}, N x y → N x y' → y = y' := fun a b =>
    V_ext (a.2.2.1.trans b.2.2.1.symm) (a.2.2.2.1.trans b.2.2.2.1.symm) (a.2.2.2.2.trans b.2.2.2.2.symm)
  have low : ∀ x, st x = n → ∀ a ∈ (nb x).map f, ∃ z, R z a ∧ st z < n := by
    intro x hx a ha; obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
    exact ⟨z, nbcov x hx z hz, by have := (nb_lt hz).1; omega⟩
  have high : ∀ x, st x = n → ∀ a ∈ L x, ¬ ∃ z, R z a ∧ st z < n := by
    rintro x hx a ha ⟨z, hz, l⟩
    obtain ⟨p, hp, q, rfl⟩ := (memL x a).mp ha
    have e := (h.eq hz (h.inO p hp)).mpr rfl
    have := (nb_lt q).1; rw [e] at l; omega
  have Ninj : ∀ {x y x'}, N x y → N x' y → x = x' := by
    intro x y x' a b
    have e := split_eq (fun a => ∃ z, R z a ∧ st z < n) _ _ _ _ (low x a.1) (low x' b.1) (high x a.1) (high x' b.1)
      (a.2.2.2.2.symm.trans b.2.2.2.2)
    refine V_ext (a.1.trans b.1.symm) (a.2.2.2.1.symm.trans b.2.2.2.1) ?_
    have inv : ∀ l l' : List (V ι), (∀ z ∈ l, R z (f z)) → (∀ z ∈ l', R z (f z)) → l.map f = l'.map f → l = l' := by
      intro l; induction l with
      | nil => intro l' _ _ e; cases l' with | nil => rfl | cons c l' => simp at e
      | cons c l ih =>
        intro l' p q e; cases l' with
        | nil => simp at e
        | cons d l' =>
          simp only [List.map_cons, List.cons.injEq] at e
          rw [(h.eq (p c (by simp)) (q d (by simp))).mpr e.1,
            ih l' (fun z hz => p z (by simp [hz])) (fun z hz => q z (by simp [hz])) e.2]
    exact inv _ _ (nbcov x a.1) (nbcov x' b.1) e
  have adjN : ∀ {x y x' y'}, R x y → N x' y' → (adj x x' ↔ adj y y') := by
    intro x y x' y' a b
    have no : y' ∉ nb y := fun q => by have := (nb_lt q).1; have := hm _ _ a; rw [b.2.2.1] at *; omega
    have key : y ∈ nb y' ↔ (x ∈ nb x' ∨ x' ∈ nb x) := by
      rw [b.2.2.2.2, List.mem_append, memL]
      constructor
      · rintro (q | ⟨p, hp, q, e⟩)
        · obtain ⟨z, hz, e⟩ := List.mem_map.mp q
          left; rw [(h.eq a (nbcov x' b.1 z hz)).mpr e.symm]; exact hz
        · right; rw [(h.eq a (h.inO p hp)).mpr e.symm]; exact q
      · rintro (q | q)
        · left; exact List.mem_map.mpr ⟨x, q, hf' x y a⟩
        · right
          by_cases o : (x, y) ∈ O
          · exact ⟨_, o, q, rfl⟩
          · exact absurd (h.cd x y a o x' q) b.2.1
    unfold adj; rw [key]; tauto
  have asym : ∀ {x y : V ι}, adj x y ↔ adj y x := by intro x y; unfold adj; tauto
  have same : ∀ {x y : V ι}, st x = st y → ¬ adj x y := by
    rintro x y e (q | q) <;> have := (nb_lt q).1 <;> omega
  refine ⟨fun x y => R x y ∨ N x y, ⟨⟨?_, ?_, ?_⟩, fun p hp => .inl (h.inO p hp), ?_, ?_, ?_, ?_⟩, fun _ _ => .inl, ?_⟩
  · rintro x y (a | a); exacts [h.col a, a.2.2.2.1.symm]
  · rintro x y x' y' (a | a) (b | b)
    · exact h.eq a b
    · exact ⟨fun e => absurd ⟨y, e ▸ a⟩ b.2.1, fun e => by have := hm _ _ a; rw [e, b.2.2.1] at this; omega⟩
    · exact ⟨fun e => absurd ⟨y', e ▸ b⟩ a.2.1, fun e => by have := hm _ _ b; rw [← e, a.2.2.1] at this; omega⟩
    · exact ⟨fun e => by subst e; exact Nfun a b, fun e => by subst e; exact Ninj a b⟩
  · rintro x y x' y' (a | a) (b | b)
    · exact h.adj a b
    · exact adjN a b
    · rw [asym, adjN b a, asym]
    · exact iff_of_false (same (a.1.trans b.1.symm)) (same (a.2.2.1.trans b.2.2.1.symm))
  · obtain ⟨k, hk⟩ := h.bd
    refine ⟨max k (n+1), ?_⟩
    rintro x y (a | a)
    · have := hk _ _ a; omega
    · have := a.1; omega
  · refine ⟨m+1, ?_⟩
    rintro x y (a | a)
    · have := hm _ _ a; omega
    · have := a.2.2.1; omega
  · rintro x y (a | a) o z hz
    · obtain ⟨w, hw⟩ := h.cd x y a o z hz; exact ⟨w, .inl hw⟩
    · exact ⟨_, .inl (nbcov x a.1 z hz)⟩
  · rintro x y (a | a) o z hz
    · obtain ⟨w, hw⟩ := h.cr x y a o z hz; exact ⟨w, .inl hw⟩
    · rw [a.2.2.2.2] at hz
      rcases List.mem_append.mp hz with hz | hz
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz; exact ⟨w, .inl (nbcov x a.1 w hw)⟩
      · obtain ⟨p, hp, _, rfl⟩ := (memL x z).mp hz; exact ⟨p.1, .inl (h.inO p hp)⟩
  · intro x hx
    by_cases q : ∃ y, R x y
    · obtain ⟨y, hy⟩ := q; exact ⟨y, .inl hy⟩
    · have e : st x = n := by by_contra ne; exact q (cov x (by omega))
      obtain ⟨y, hy⟩ := ex x e; exact ⟨y, .inr ⟨e, q, hy⟩⟩

/-- Every finite colour-preserving partial isomorphism extends to an automorphism. -/
theorem homogeneous (O : List (V ι × V ι)) (h : PI (fun x y => (x, y) ∈ O)) :
    ∃ g : V ι ≃ V ι, (∀ x, col (g x) = col x) ∧ (∀ x y, adj (g x) (g y) ↔ adj x y) ∧ ∀ p ∈ O, g p.1 = p.2 := by
  classical
  have bound : ∀ l : List (V ι × V ι), ∃ m, ∀ p ∈ l, st p.1 < m ∧ st p.2 < m := by
    intro l; induction l with
    | nil => exact ⟨0, by simp⟩
    | cons a l ih =>
      obtain ⟨m, hm⟩ := ih
      refine ⟨m + st a.1 + st a.2 + 1, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · omega
      · have := hm p hp; omega
  obtain ⟨m, hm⟩ := bound O
  have g0 : Good (fun x y => (x, y) ∈ O) O :=
    ⟨h, fun p hp => hp, ⟨m, fun x y a => (hm _ a).1⟩, ⟨m, fun x y a => (hm _ a).2⟩, fun x y a n => absurd a n, fun x y a n => absurd a n⟩
  let St := fun n => {R : V ι → V ι → Prop // Good R O ∧ (∀ x, st x < n → ∃ y, R x y) ∧ ∀ y, st y < n → ∃ x, R x y}
  have nx : ∀ n (R : St n), ∃ R' : St (n+1), ∀ x y, R.1 x y → R'.1 x y := by
    rintro n ⟨R, a, b, c⟩
    obtain ⟨R1, a1, i1, b1⟩ := step a n b
    obtain ⟨R2, a2, i2, b2⟩ := step a1.flip n (fun y hy => let ⟨x, hx⟩ := c y hy; ⟨x, i1 _ _ hx⟩)
    have a3 := a2.flip
    have e : (O.map Prod.swap).map Prod.swap = O := by simp
    rw [e] at a3
    exact ⟨⟨fun x y => R2 y x, a3, fun x hx => let ⟨y, hy⟩ := b1 x hx; ⟨y, i2 _ _ hy⟩, fun y hy => b2 y hy⟩,
      fun x y r => i2 _ _ (i1 _ _ r)⟩
  choose nxt hn using nx
  let R : ∀ n, St n := fun n => Nat.rec ⟨_, g0, by simp, by simp⟩ (fun n r => nxt n r) n
  have mono : ∀ k n x y, (R n).1 x y → (R (n+k)).1 x y := by
    intro k; induction k with
    | zero => intro n x y a; exact a
    | succ k ih => intro n x y a; exact hn _ _ _ _ (ih n x y a)
  have up : ∀ {n m x y}, n ≤ m → (R n).1 x y → (R m).1 x y := by
    intro n m x y e a; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le e; exact mono k n x y a
  have tot : ∀ x, ∃ y, ∃ n, (R n).1 x y := fun x => let ⟨y, hy⟩ := (R (st x + 1)).2.2.1 x (by omega); ⟨y, st x + 1, hy⟩
  have tot' : ∀ y, ∃ x, ∃ n, (R n).1 x y := fun y => let ⟨x, hx⟩ := (R (st y + 1)).2.2.2 y (by omega); ⟨x, st y + 1, hx⟩
  choose g hg using tot
  choose g' hg' using tot'
  have join : ∀ {x y x' y'}, (∃ n, (R n).1 x y) → (∃ n, (R n).1 x' y') → ∃ n, (R n).1 x y ∧ (R n).1 x' y' := by
    rintro x y x' y' ⟨n, a⟩ ⟨k, b⟩; exact ⟨max n k, up (le_max_left _ _) a, up (le_max_right _ _) b⟩
  refine ⟨⟨g, g', fun x => ?_, fun y => ?_⟩, fun x => ?_, fun x y => ?_, fun p hp => ?_⟩
  · obtain ⟨n, a, b⟩ := join (hg' (g x)) (hg x); exact ((R n).2.1.eq a b).mpr rfl
  · obtain ⟨n, a, b⟩ := join (hg (g' y)) (hg' y); exact ((R n).2.1.eq a b).mp rfl
  · obtain ⟨n, a⟩ := hg x; exact ((R n).2.1.col a).symm
  · obtain ⟨n, a, b⟩ := join (hg x) (hg y); exact ((R n).2.1.adj a b).symm
  · obtain ⟨n, a, b⟩ := join (hg p.1) ⟨0, (show (R 0).1 p.1 p.2 from hp)⟩; exact ((R n).2.1.eq a b).mp rfl
end Part1
end RNF

/-! A tower of levels with a level-raising elementary map gives a model of NF (direct limit). -/
namespace RNF
section Part2
inductive Fm
  | mem (i k : ℕ) | eq (i k : ℕ) | neg (a : Fm) | and (a b : Fm) | all (i : ℕ) (a : Fm)
def Strat (ty : ℕ → ℕ) : Fm → Prop
  | .mem i k => ty k = ty i + 1
  | .eq i k => ty k = ty i
  | .neg a => Strat ty a
  | .and a b => Strat ty a ∧ Strat ty b
  | .all _ a => Strat ty a
def Below (N : ℕ) : Fm → Prop
  | .mem i k => i < N ∧ k < N
  | .eq i k => i < N ∧ k < N
  | .neg a => Below N a
  | .and a b => Below N a ∧ Below N b
  | .all i a => i < N ∧ Below N a
/-- quantifier over variable i ranges over D i -/
def Sat {W : Type u} (E : W → W → Prop) (D : ℕ → W → Prop) : Fm → (ℕ → W) → Prop
  | .mem i k, v => E (v i) (v k)
  | .eq i k, v => v i = v k
  | .neg a, v => ¬ Sat E D a v
  | .and a b, v => Sat E D a v ∧ Sat E D b v
  | .all i a, v => ∀ x, D i x → Sat E D a (Function.update v i x)
/-- NF: extensionality and comprehension for every stratified formula, with parameters.  (The domain must also be nonempty; the main theorem says so.) -/
def NF {M : Type u} (E : M → M → Prop) : Prop :=
  (∀ y z, (∀ x, E x y ↔ E x z) → y = z) ∧
  ∀ (a : Fm) (ty : ℕ → ℕ), Strat ty a → ∀ (v : ℕ → M) (i : ℕ), ∃ y, ∀ x, E x y ↔ Sat E (fun _ _ => True) a (Function.update v i x)

theorem Below.mono {N M : ℕ} (h : N ≤ M) : ∀ a, Below N a → Below M a
  | .mem _ _, q => ⟨q.1.trans_le h, q.2.trans_le h⟩
  | .eq _ _, q => ⟨q.1.trans_le h, q.2.trans_le h⟩
  | .neg a, q => Below.mono h a q
  | .and a b, q => ⟨Below.mono h a q.1, Below.mono h b q.2⟩
  | .all _ a, q => ⟨q.1.trans_le h, Below.mono h a q.2⟩
theorem ex_below : ∀ a, ∃ N, Below N a
  | .mem i k => ⟨i + k + 1, by constructor <;> omega⟩
  | .eq i k => ⟨i + k + 1, by constructor <;> omega⟩
  | .neg a => ex_below a
  | .and a b => let ⟨n, h⟩ := ex_below a; let ⟨m, k⟩ := ex_below b
      ⟨n + m, h.mono (by omega), k.mono (by omega)⟩
  | .all i a => let ⟨n, h⟩ := ex_below a; ⟨n + i + 1, by omega, h.mono (by omega)⟩
theorem sat_congr {W : Type u} (E : W → W → Prop) (D D' : ℕ → W → Prop) (N : ℕ) (hD : ∀ i < N, D i = D' i) : ∀ (a : Fm), Below N a → ∀ v w : ℕ → W,
    (∀ i < N, v i = w i) → (Sat E D a v ↔ Sat E D' a w)
  | .mem i k, b, v, w, h => by simp only [Sat]; rw [h i b.1, h k b.2]
  | .eq i k, b, v, w, h => by simp only [Sat]; rw [h i b.1, h k b.2]
  | .neg a, b, v, w, h => not_congr (sat_congr E D D' N hD a b v w h)
  | .and a c, b, v, w, h => and_congr (sat_congr E D D' N hD a b.1 v w h) (sat_congr E D D' N hD c b.2 v w h)
  | .all i a, b, v, w, h => by
      simp only [Sat]; rw [hD i b.1]
      refine forall_congr' fun x => imp_congr_right fun _ => sat_congr E D D' N hD a b.2 _ _ fun k hk => ?_
      by_cases e : k = i
      · subst e; simp
      · simp [Function.update_of_ne e, h k hk]

variable {W : Type u} (E : W → W → Prop) (lev : W → ℕ) (J : W → W)
/-- truth in the levels k, k+1, k+2, ... -/
def TSat (k : ℕ) (ty : ℕ → ℕ) (a : Fm) (v : ℕ → W) : Prop := Sat E (fun i x => lev x = k + ty i) a v
/-- J raises the level by one and preserves every typed formula. -/
def Elem : Prop := (∀ x, lev (J x) = lev x + 1) ∧ ∀ a ty, Strat ty a → ∀ k v, (∀ i, lev (v i) = k + ty i) →
  (TSat E lev k ty a v ↔ TSat E lev (k+1) ty a (fun i => J (v i)))

section
variable {E lev J}
theorem lev_it (h : Elem E lev J) (r : ℕ) (x : W) : lev (J^[r] x) = lev x + r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', h.1, ih]; omega
theorem up_it (h : Elem E lev J) (a ty) (hs : Strat ty a) (r k : ℕ) (v : ℕ → W) (hv : ∀ i, lev (v i) = k + ty i) :
    TSat E lev k ty a v ↔ TSat E lev (k+r) ty a (fun i => J^[r] (v i)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [ih, h.2 a ty hs (k+r) _ (fun i => by rw [lev_it h, hv]; omega)]
    simp only [Function.iterate_succ_apply']; rfl
theorem mem_it (h : Elem E lev J) (r : ℕ) (x y : W) (l : lev y = lev x + 1) : E (J^[r] x) (J^[r] y) ↔ E x y :=
  (up_it h (.mem 0 1) (fun i => if i = 0 then 0 else 1) (by simp [Strat]) r (lev x) (fun i => if i = 0 then x else y)
    (by intro i; by_cases e : i = 0 <;> simp [e, l])).symm
theorem eq_it (h : Elem E lev J) (r : ℕ) (x y : W) (l : lev y = lev x) : J^[r] x = J^[r] y ↔ x = y :=
  (up_it h (.eq 0 1) (fun _ => 0) (by simp [Strat]) r (lev x) (fun i => if i = 0 then x else y)
    (by intro i; by_cases e : i = 0 <;> simp [e, l])).symm

def lim (h : Elem E lev J) : Setoid W where
  r x y := ∃ p q, J^[p] x = J^[q] y
  iseqv := ⟨fun _ => ⟨0, 0, rfl⟩, fun ⟨p, q, e⟩ => ⟨q, p, e.symm⟩, fun {x y z} ⟨p, q, e⟩ ⟨p', q', e'⟩ =>
    ⟨p' + p, q + q', by rw [Function.iterate_add_apply, e, ← Function.iterate_add_apply, add_comm p' q, Function.iterate_add_apply, e', ← Function.iterate_add_apply]⟩⟩
def LE (h : Elem E lev J) (a b : Quotient (lim h)) : Prop := ∃ x y, ⟦x⟧ = a ∧ ⟦y⟧ = b ∧ lev y = lev x + 1 ∧ E x y

theorem it_mk (h : Elem E lev J) (r : ℕ) (x : W) : (⟦J^[r] x⟧ : Quotient (lim h)) = ⟦x⟧ := Quotient.sound ⟨0, r, rfl⟩
theorem mk_eq (h : Elem E lev J) (x y : W) (l : lev y = lev x) : (⟦x⟧ : Quotient (lim h)) = ⟦y⟧ ↔ x = y := by
  refine ⟨fun e => ?_, fun e => by rw [e]⟩
  obtain ⟨p, q, e⟩ := Quotient.exact e
  have := congrArg lev e; rw [lev_it h, lev_it h] at this
  have : p = q := by omega
  subst this; exact (eq_it h p x y l).mp e
theorem mk_mem (h : Elem E lev J) (x y : W) (l : lev y = lev x + 1) : LE h ⟦x⟧ ⟦y⟧ ↔ E x y := by
  refine ⟨?_, fun e => ⟨x, y, rfl, rfl, l, e⟩⟩
  rintro ⟨x', y', ex, ey, l', e⟩
  have a : J^[lev x'] x = J^[lev x] x' := (mk_eq h _ _ (by rw [lev_it h, lev_it h]; omega)).mp (by rw [it_mk, it_mk, ex])
  have b : J^[lev x'] y = J^[lev x] y' := (mk_eq h _ _ (by rw [lev_it h, lev_it h]; omega)).mp (by rw [it_mk, it_mk, ey])
  rw [← mem_it h (lev x') x y l, a, b, mem_it h _ _ _ l']; exact e

/-- The limit satisfies a stratified formula exactly when the levels do. -/
theorem limit (h : Elem E lev J) (ty : ℕ → ℕ) : ∀ a, Strat ty a → ∀ k v, (∀ i, lev (v i) = k + ty i) →
    (Sat (LE h) (fun _ _ => True) a (fun i => ⟦v i⟧) ↔ TSat E lev k ty a v)
  | .mem i m, hs, k, v, hv => mk_mem h _ _ (by simp only [Strat] at hs; rw [hv, hv, hs]; omega)
  | .eq i m, hs, k, v, hv => mk_eq h _ _ (by simp only [Strat] at hs; rw [hv, hv, hs])
  | .neg a, hs, k, v, hv => not_congr (limit h ty a hs k v hv)
  | .and a b, hs, k, v, hv => and_congr (limit h ty a hs.1 k v hv) (limit h ty b hs.2 k v hv)
  | .all i a, hs, k, v, hv => by
      have mv : ∀ (w : ℕ → W) x, (fun m => (⟦Function.update w i x m⟧ : Quotient (lim h))) = Function.update (fun m => ⟦w m⟧) i ⟦x⟧ := by
        intro w x; funext m; by_cases e : m = i
        · subst e; simp
        · simp [Function.update_of_ne e]
      have tv : ∀ (k : ℕ) (w : ℕ → W) x, (∀ m, lev (w m) = k + ty m) → lev x = k + ty i → ∀ m, lev (Function.update w i x m) = k + ty m := by
        intro k w x hw hx m; by_cases e : m = i
        · subst e; simpa using hx
        · simpa [Function.update_of_ne e] using hw m
      constructor
      · intro H x hx
        refine (limit h ty a hs k _ (tv k v x hv hx)).mp ?_
        rw [mv]; exact H _ trivial
      · intro H q _
        obtain ⟨x, rfl⟩ := Quotient.exists_rep q
        have H2 := (up_it h (.all i a) ty hs (lev x) k v hv).mp H
        have hw : ∀ m, lev (J^[lev x] (v m)) = (k + lev x) + ty m := fun m => by rw [lev_it h, hv]; omega
        have hx : lev (J^[k + ty i] x) = (k + lev x) + ty i := by rw [lev_it h]; omega
        have := (limit h ty a hs (k + lev x) _ (tv _ _ _ hw hx)).mpr (H2 _ hx)
        rw [mv] at this; simpa only [it_mk] using this
end

/-- What is needed of the levels: extensionality, and every definable set is an object. -/
theorem nf_of_elem (h : Elem E lev J) (ne : ∀ n, ∃ x, lev x = n)
    (ext : ∀ y z, lev z = lev y → lev y ≠ 0 → (∀ x, lev x + 1 = lev y → (E x y ↔ E x z)) → y = z)
    (comp : ∀ a ty, Strat ty a → ∀ k v, (∀ i, lev (v i) = k + ty i) → ∀ i, ∃ y, lev y = k + ty i + 1 ∧
      ∀ x, lev x = k + ty i → (E x y ↔ TSat E lev k ty a (Function.update v i x))) : NF (LE h) := by
  constructor
  · intro y z H
    obtain ⟨y, rfl⟩ := Quotient.exists_rep y
    obtain ⟨z, rfl⟩ := Quotient.exists_rep z
    rw [← it_mk h (lev z + 1) y, ← it_mk h (lev y + 1) z] at H ⊢
    congr 1
    refine ext _ _ (by rw [lev_it h, lev_it h]; omega) (by rw [lev_it h]; omega) fun x hx => ?_
    rw [← mk_mem h _ _ hx.symm, ← mk_mem h x _ (by rw [lev_it h] at *; omega)]; exact H _
  · intro a ty hs v i
    obtain ⟨N, hN⟩ := ex_below a
    choose r hr using fun m => Quotient.exists_rep (v m)
    choose d hd using ne
    let k := (Finset.range N).sup fun m => lev (r m)
    have hk : ∀ m < N, lev (r m) ≤ k := fun m hm => Finset.le_sup (f := fun m => lev (r m)) (Finset.mem_range.mpr hm)
    let w : ℕ → W := fun m => if m < N then J^[k + ty m - lev (r m)] (r m) else d (k + ty m)
    have hw : ∀ m, lev (w m) = k + ty m := by
      intro m; by_cases e : m < N
      · simp only [w, if_pos e]; rw [lev_it h]; have := hk m e; omega
      · simp only [w, if_neg e]; exact hd _
    have wv : ∀ m < N, (⟦w m⟧ : Quotient (lim h)) = v m := fun m e => by simp only [w, if_pos e]; rw [it_mk, hr]
    obtain ⟨y, ly, hy⟩ := comp a ty hs k w hw i
    refine ⟨⟦y⟧, fun q => ?_⟩
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    -- move everything up by R = lev x levels
    have F : ∀ R x, lev x = k + R + ty i → (E x (J^[R] y) ↔ TSat E lev (k+R) ty a (Function.update (fun m => J^[R] (w m)) i x)) := by
      obtain ⟨N', big⟩ : ∃ N', N' = N + i + 1 := ⟨_, rfl⟩
      let ty' : ℕ → ℕ := Function.update ty N' (ty i + 1)
      let nn : Fm → Fm → Fm := fun p q => .neg (.and p (.neg q))
      let f : Fm := .all i (.and (nn (.mem i N') a) (nn a (.mem i N')))
      have hsa : ∀ b, Below N b → Strat ty b → Strat ty' b := by
        intro b; induction b with
        | mem p q => intro b s; simp only [Strat, Below, ty'] at *; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact s
        | eq p q => intro b s; simp only [Strat, Below, ty'] at *; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact s
        | neg b ih => intro b s; exact ih b s
        | and b c i1 i2 => intro b s; exact ⟨i1 b.1 s.1, i2 b.2 s.2⟩
        | all p b ih => intro b s; exact ih b.2 s
      have hf : Strat ty' f := by
        have a1 := hsa a hN hs
        have a2 : ty' N' = ty' i + 1 := by simp only [ty']; rw [Function.update_self, Function.update_of_ne (by omega)]
        exact ⟨⟨a2, a1⟩, ⟨a1, a2⟩⟩
      have ev : ∀ K (z : ℕ → W) t, TSat E lev K ty' f (Function.update z N' t) ↔
          ∀ x, lev x = K + ty i → (E x t ↔ TSat E lev K ty a (Function.update z i x)) := by
        intro K z t
        have ti : ty' i = ty i := Function.update_of_ne (by omega) _ _
        simp only [TSat, f, nn, Sat, ti]
        refine forall_congr' fun x => imp_congr_right fun _ => ?_
        have c : Sat E (fun i x => lev x = K + ty' i) a (Function.update (Function.update z N' t) i x) ↔
            Sat E (fun i x => lev x = K + ty i) a (Function.update z i x) := by
          refine sat_congr E _ _ N (fun m hm => ?_) a hN _ _ fun m hm => ?_
          · funext x; simp only [ty']; rw [Function.update_of_ne (by omega)]
          · by_cases e : m = i
            · subst e; simp
            · rw [Function.update_of_ne e, Function.update_of_ne e, Function.update_of_ne (by omega)]
        rw [c, Function.update_self, Function.update_of_ne (by omega : N' ≠ i), Function.update_self]; tauto
      intro R x hx
      have lv : ∀ m, lev (Function.update w N' y m) = k + ty' m := by
        intro m; by_cases e : m = N'
        · subst e; simp only [ty', Function.update_self]; omega
        · simp only [ty', Function.update_of_ne e]; exact hw m
      have := (up_it h f ty' hf R k _ lv).mp ((ev k w y).mpr hy)
      have e2 : (fun m => J^[R] (Function.update w N' y m)) = Function.update (fun m => J^[R] (w m)) N' (J^[R] y) := by
        funext m; by_cases e : m = N'
        · subst e; simp
        · simp [Function.update_of_ne e]
      rw [e2, ev] at this; exact this x hx
    have lx : lev (J^[k + ty i] x) = k + lev x + ty i := by rw [lev_it h]; omega
    have G := F (lev x) _ lx
    rw [← it_mk h (k + ty i) x, ← it_mk h (lev x) y, mk_mem h _ _ (by rw [lev_it h, lev_it h]; omega), G,
      ← limit h ty a hs (k + lev x) _ (by
        intro m; by_cases e : m = i
        · subst e; simpa using lx
        · simp only [Function.update_of_ne e]; rw [lev_it h, hw]; omega)]
    refine sat_congr _ _ _ N (fun _ _ => rfl) a hN _ _ fun m hm => ?_
    by_cases e : m = i
    · subst e; simp
    · simp only [Function.update_of_ne e]; rw [it_mk, wv m hm]
end Part2
end RNF

/-! From a shift of the critical sequence to a model of NF, with no forcing. -/
namespace RNF
section Part3
variable {ι : Type u} [LinearOrder ι] [WellFoundedLT ι]
abbrev L (ι : Type u) [LinearOrder ι] [WellFoundedLT ι] := List (V ι)
/-- colour-preserving automorphisms of the graph -/
def IsA (g : V ι ≃ V ι) : Prop := (∀ x, col (g x) = col x) ∧ ∀ x y, adj (g x) (g y) ↔ adj x y
theorem IsA.symm {g : V ι ≃ V ι} (h : IsA g) : IsA g.symm :=
  ⟨fun x => by have := h.1 (g.symm x); simpa using this.symm, fun x y => by have := h.2 (g.symm x) (g.symm y); simpa using this.symm⟩
def act (g : V ι ≃ V ι) (S : Set (L ι)) : Set (L ι) := {l | l.map g.symm ∈ S}
def act2 (g : V ι ≃ V ι) (S : Set (Set (L ι))) : Set (Set (L ι)) := {l | act g.symm l ∈ S}
theorem map_symm (g : V ι ≃ V ι) (l : L ι) : (l.map g).map g.symm = l := by simp
theorem map_symm' (g : V ι ≃ V ι) (l : L ι) : (l.map g.symm).map g = l := by simp
theorem act_symm (g : V ι ≃ V ι) (S) : act g.symm (act g S) = S := by ext l; simp [act]
theorem act_symm' (g : V ι ≃ V ι) (S) : act g (act g.symm S) = S := by ext l; simp [act]
/-- finite support -/
def Fs (S : Set (L ι)) : Prop := ∃ c : L ι, ∀ g, IsA g → (∀ x ∈ c, g x = x) → act g S = S
def Fs2 (S : Set (Set (L ι))) : Prop := ∃ c : L ι, ∀ g, IsA g → (∀ x ∈ c, g x = x) → act2 g S = S
def Xs (u : Sq ι) : Set (L ι) := {l | ∀ x ∈ l, Le (col x).1 u}
def D (u : Sq ι) := {S : Set (L ι) // S ⊆ Xs u ∧ Fs S}
def D2 (u : Sq ι) := {S : Set (Set (L ι)) // (∀ x ∈ S, x ⊆ Xs u ∧ Fs x) ∧ Fs2 S}

theorem fix_conj {g h : V ι ≃ V ι} {c : L ι} (k : ∀ x ∈ c.map g, h x = x) : ∀ x ∈ c, ((g.trans h).trans g.symm) x = x := by
  intro x hx; have := k (g x) (List.mem_map_of_mem hx); simp [this]
theorem IsA.trans {g h : V ι ≃ V ι} (a : IsA g) (b : IsA h) : IsA (g.trans h) :=
  ⟨fun x => (b.1 _).trans (a.1 x), fun x y => (b.2 _ _).trans (a.2 x y)⟩
theorem act_trans (g h : V ι ≃ V ι) (S) : act (g.trans h) S = act h (act g S) := by
  ext l; simp only [act, Set.mem_setOf_eq, List.map_map]; rfl
theorem act2_trans (g h : V ι ≃ V ι) (S) : act2 (g.trans h) S = act2 h (act2 g S) := by
  ext l; simp only [act2, Set.mem_setOf_eq]; rw [show (g.trans h).symm = h.symm.trans g.symm from rfl, act_trans]
theorem act2_symm (g : V ι ≃ V ι) (S) : act2 g.symm (act2 g S) = S := by
  ext l; show act g.symm (act g.symm.symm l) ∈ S ↔ _; rw [Equiv.symm_symm, act_symm]
theorem act2_symm' (g : V ι ≃ V ι) (S) : act2 g (act2 g.symm S) = S := by
  ext l; show act g.symm.symm (act g.symm l) ∈ S ↔ _; rw [Equiv.symm_symm, act_symm']
theorem Fs.act {S : Set (L ι)} (h : Fs S) {g} (a : IsA g) : Fs (act g S) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c.map g, fun k b q => ?_⟩
  have := hc _ ((a.trans b).trans a.symm) (fix_conj q)
  rw [act_trans, act_trans] at this
  have := congrArg (RNF.act g) this; rwa [act_symm'] at this
theorem Fs2.act {S : Set (Set (L ι))} (h : Fs2 S) {g} (a : IsA g) : Fs2 (act2 g S) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c.map g, fun k b q => ?_⟩
  have := hc _ ((a.trans b).trans a.symm) (fix_conj q)
  rw [act2_trans, act2_trans] at this
  have := congrArg (RNF.act2 g) this; rwa [act2_symm'] at this
theorem Xs_map {u : Sq ι} {g} (a : IsA g) {l : L ι} : l.map g ∈ Xs u ↔ l ∈ Xs u := by
  simp only [Xs, Set.mem_setOf_eq, List.forall_mem_map, a.1]
def aD {u : Sq ι} (g : V ι ≃ V ι) (a : IsA g) (S : D u) : D u :=
  ⟨act g S.1, fun _ hl => (Xs_map a.symm).mp (S.2.1 hl), S.2.2.act a⟩
def aD2 {u : Sq ι} (g : V ι ≃ V ι) (a : IsA g) (S : D2 u) : D2 u :=
  ⟨act2 g S.1, fun x hx => by
    have := S.2.1 _ hx
    rw [← act_symm' g x]
    exact ⟨fun _ hl => (Xs_map a.symm).mp (this.1 hl), this.2.act a⟩, S.2.2.act a⟩

/-! ### First code: members of X_(u⁻) as subsets of X_u -/
def E1 (u : Sq ι) (b : L ι) : Set (L ι) :=
  {l | ∃ i x y, b[i]? = some y ∧ Le (col x).1 u ∧ adj x y ∧ l = List.replicate (i+1) x}
theorem E1_act (u : Sq ι) {g} (a : IsA g) (b : L ι) : E1 u (b.map g) = act g (E1 u b) := by
  ext l; constructor
  · rintro ⟨i, x, y, h, k, m, rfl⟩
    rw [List.getElem?_map, Option.map_eq_some_iff] at h
    obtain ⟨z, h, rfl⟩ := h
    exact ⟨i, g.symm x, z, h, by rw [a.symm.1]; exact k, by have := (a.symm.2 _ _).mpr m; simpa using this, by simp⟩
  · rintro ⟨i, x, y, h, k, m, e⟩
    refine ⟨i, g x, g y, by rw [List.getElem?_map, h]; rfl, by rw [a.1]; exact k, (a.2 _ _).mpr m, ?_⟩
    rw [← map_symm' g l, e]; simp
theorem meet (u v : Sq ι) (h : Le v (shift u)) : ∃ w : Sq ι, Le w u ∧ Compat v w := by
  refine ⟨⟨fun n => min (u.1 n) (v.1 n), fun a b e => lt_min_iff.mpr ⟨(min_le_left _ _).trans_lt (u.2 e), (min_le_right _ _).trans_lt (v.2 e)⟩⟩,
    fun n => min_le_left _ _, fun n => le_min (h n) (v.2 (Nat.lt_succ_self n)).le, fun n => (min_le_right _ _).trans (v.2 (Nat.lt_succ_self n)).le⟩
theorem nbr (u : Sq ι) (y : V ι) (h : Le (col y).1 (shift u)) (n : ℕ) : ∃ x, Le (col x).1 u ∧ nb x = [y] ∧ n < st x := by
  obtain ⟨w, h1, h2⟩ := meet u _ h
  obtain ⟨x, a, b, c⟩ := mkV (max (st y) n + 1) (⟨w, (dec _).symm ∅⟩ : Color ι) [y] (by simp only [List.mem_singleton]; rintro _ rfl; exact ⟨by omega, h2⟩)
  exact ⟨x, by rw [b]; exact h1, c, by omega⟩
theorem E1_inj (u : Sq ι) {b b' : L ι} (h : b ∈ Xs (shift u)) (h' : b' ∈ Xs (shift u)) (e : E1 u b = E1 u b') : b = b' := by
  have one : ∀ b b' : L ι, b ∈ Xs (shift u) → E1 u b = E1 u b' → ∀ (i : ℕ) (y : V ι), b[i]? = some y → b'[i]? = some y := by
    intro b b' h e i y hy
    -- a common bound on stages in b'
    have bd : ∀ l : L ι, ∃ n, ∀ z ∈ l, st z ≤ n := by
      intro l; induction l with
      | nil => exact ⟨0, by simp⟩
      | cons a l ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + st a, fun z hz => by rcases List.mem_cons.mp hz with rfl | hz; omega; have := hn z hz; omega⟩
    obtain ⟨n, hn⟩ := bd b'
    obtain ⟨x, h1, h2, h3⟩ := nbr u y (h y (List.mem_of_getElem? hy)) n
    have : List.replicate (i+1) x ∈ E1 u b' := by rw [← e]; exact ⟨i, x, y, hy, h1, .inl (by rw [h2]; simp), rfl⟩
    obtain ⟨i', x', y', k1, _, k3, k4⟩ := this
    have li := congrArg List.length k4
    simp only [List.length_replicate, Nat.add_right_cancel_iff] at li
    subst li
    have : x = x' := by simp only [List.replicate_succ, List.cons.injEq] at k4; exact k4.1
    subst this
    rcases k3 with k3 | k3
    · rw [h2] at k3; rw [k1, List.mem_singleton.mp k3]
    · have := (nb_lt k3).1; have := hn _ (List.mem_of_getElem? k1); omega
  apply List.ext_getElem?; intro i
  cases p : b[i]? with
  | some y => exact (one b b' h e i y p).symm
  | none => cases q : b'[i]? with
    | none => rfl
    | some y => rw [one b' b h' e.symm i y q] at p; cases p

/-! ### Second code: every supported subset of X_u is decoded from a member of X_(u⁻) -/
def kol (a : ι) (c : Color ι) (h : c.1.1 0 < a) : Σ b : {b // b < a}, {v : Sq ι // v.1 0 = b.1} × Cf b.1 := ⟨⟨c.1.1 0, h⟩, ⟨c.1, rfl⟩, c.2⟩
def bk (a : ι) (p : Σ b : {b // b < a}, {v : Sq ι // v.1 0 = b.1} × Cf b.1) : Color ι := ⟨p.2.1.1, cast (by rw [p.2.1.2]) p.2.2⟩
def low (a : ι) (l : L ι) : Prop := ∀ x ∈ l, (col x).1.1 0 < a
def recd (a : ι) (l : L ι) (h : low a l) (b : L ι) : Rec a :=
  (l.pmap (fun x h => kol a (col x) h) h, fun i k => ∃ x, l[i]? = some x ∧ l[k]? = some x,
    fun i k => ∃ x y, l[i]? = some x ∧ l[k]? = some y ∧ adj x y, fun i k => ∃ x, l[i]? = some x ∧ b[k]? = some x,
    fun i k => ∃ x y, l[i]? = some x ∧ b[k]? = some y ∧ adj x y)
theorem pm1 {α β γ : Type*} {P : α → Prop} (f : ∀ x, P x → β) (k : β → γ) (q : α → γ) (e : ∀ x h, k (f x h) = q x) :
    ∀ l h, (List.pmap f l h).map k = l.map q
  | [], _ => rfl
  | a :: l, h => by simp only [List.pmap, List.map_cons, e]; rw [pm1 f k q e l]
theorem pm2 {α β : Type*} {P : α → Prop} (f : ∀ x, P x → β) (g : α → α) (e : ∀ x h h', f (g x) h = f x h') :
    ∀ l h h', List.pmap f (l.map g) h = List.pmap f l h'
  | [], _, _ => rfl
  | a :: l, h, h' => by
    simp only [List.map_cons, List.pmap]; rw [pm2 f g e l _ fun x hx => h' x (List.mem_cons_of_mem _ hx), e]
theorem bk_kol (a : ι) (c : Color ι) (h) : bk a (kol a c h) = c := rfl
theorem recd_col {a : ι} {l l' b b' h h'} (e : recd a l h b = recd a l' h' b') : l.map col = l'.map col := by
  have := congrArg (fun r : Rec a => r.1.map (bk a)) e
  exact (pm1 _ (bk a) col (fun x h => bk_kol a (col x) h) l h).symm.trans (this.trans (pm1 _ (bk a) col (fun x h => bk_kol a (col x) h) l' h'))
theorem kol_eq (a : ι) {c c' : Color ι} (e : c = c') (h h') : kol a c h = kol a c' h' := by subst e; rfl
theorem recd_act (a : ι) {g} (hg : IsA g) (l h h') (b : L ι) : recd a (l.map g) h' (b.map g) = recd a l h b := by
  unfold recd
  have m : ∀ (l : L ι) (i : ℕ) (x : V ι), (l.map g)[i]? = some x ↔ l[i]? = some (g.symm x) := by
    intro l i x; rw [List.getElem?_map, Option.map_eq_some_iff]
    exact ⟨fun ⟨y, h, e⟩ => by rw [h, ← e]; simp, fun h => ⟨_, h, by simp⟩⟩
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · exact pm2 _ g (fun x h1 h2 => kol_eq a (hg.1 x) h1 h2) l h' h
  all_goals
    funext i k; apply propext; simp only [m]
  · exact ⟨fun ⟨x, p⟩ => ⟨_, p⟩, fun ⟨x, p⟩ => ⟨g x, by simpa using p⟩⟩
  · exact ⟨fun ⟨x, y, p, q, r⟩ => ⟨_, _, p, q, (hg.symm.2 _ _).mpr r⟩, fun ⟨x, y, p, q, r⟩ => ⟨g x, g y, by simpa using p, by simpa using q, (hg.2 _ _).mpr r⟩⟩
  · exact ⟨fun ⟨x, p⟩ => ⟨_, p⟩, fun ⟨x, p⟩ => ⟨g x, by simpa using p⟩⟩
  · exact ⟨fun ⟨x, y, p, q, r⟩ => ⟨_, _, p, q, (hg.symm.2 _ _).mpr r⟩, fun ⟨x, y, p, q, r⟩ => ⟨g x, g y, by simpa using p, by simpa using q, (hg.2 _ _).mpr r⟩⟩
def qc (u : Sq ι) (c : Color ι) (b : L ι) : Set (L ι) := {l | l ∈ Xs u ∧ ∃ h : low (c.1.1 0) l, recd _ l h b ∈ dec _ c.2}
def E2 (u : Sq ι) : L ι → Set (L ι)
  | [] => ∅
  | z :: b => qc u (col z) b
theorem E2_act (u : Sq ι) {g} (a : IsA g) : ∀ b : L ι, E2 u (b.map g) = act g (E2 u b)
  | [] => rfl
  | z :: b => by
    show qc u (col (g z)) (b.map g) = act g (qc u (col z) b)
    rw [a.1]; ext l
    have lo : low ((col z).1.1 0) l ↔ low ((col z).1.1 0) (l.map g.symm) := by simp only [low, List.forall_mem_map, a.symm.1]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨(Xs_map a.symm).mpr h1, lo.mp h2, ?_⟩
      have := recd_act _ a.symm l h2 (lo.mp h2) (b.map g)
      rw [map_symm] at this; rw [this]; exact h3
    · rintro ⟨h1, h2, h3⟩
      refine ⟨(Xs_map a.symm).mp h1, lo.mpr h2, ?_⟩
      have := recd_act _ a.symm l (lo.mpr h2) h2 (b.map g)
      rw [map_symm] at this; rw [← this]; exact h3

theorem E2_onto (u : Sq ι) (Y : D u) : ∃ b ∈ Xs (shift u), E2 u b = Y.1 := by
  classical
  obtain ⟨Y, hY, c, hc⟩ := Y
  let t := shift u
  let b : L ι := c.filter fun x => decide (Le (col x).1 t)
  have hb : ∀ x, x ∈ b ↔ x ∈ c ∧ Le (col x).1 t := by intro x; simp [b]
  have lo : ∀ l ∈ Xs u, low (t.1 0) l := fun l hl x hx => (hl x hx 0).trans_lt (u.2 Nat.zero_lt_one)
  let H : Set (Rec (t.1 0)) := {r | ∃ l ∈ Y, ∃ h, r = recd _ l h b}
  obtain ⟨z, _, hz, _⟩ := mkV 0 (⟨t, (dec _).symm H⟩ : Color ι) [] (by simp)
  refine ⟨z :: b, ?_, ?_⟩
  · intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · rw [hz]; exact fun _ => le_rfl
    · exact ((hb x).mp hx).2
  show qc u (col z) b = Y
  rw [hz]; ext l; constructor
  swap
  · intro hl; exact ⟨hY hl, lo l (hY hl), by rw [Equiv.apply_symm_apply]; exact ⟨l, hl, _, rfl⟩⟩
  rintro ⟨h1, h2, h3⟩
  rw [Equiv.apply_symm_apply] at h3
  obtain ⟨l', hl', h4, e⟩ := h3
  have ec := recd_col e
  have len : l.length = l'.length := by simpa using congrArg List.length ec
  have e2 := fun i k => iff_of_eq (congrFun (congrFun (congrArg (fun r : Rec (t.1 0) => r.2.1) e) i) k)
  have e3 := fun i k => iff_of_eq (congrFun (congrFun (congrArg (fun r : Rec (t.1 0) => r.2.2.1) e) i) k)
  have e4 := fun i k => iff_of_eq (congrFun (congrFun (congrArg (fun r : Rec (t.1 0) => r.2.2.2.1) e) i) k)
  have e5 := fun i k => iff_of_eq (congrFun (congrFun (congrArg (fun r : Rec (t.1 0) => r.2.2.2.2) e) i) k)
  simp only [recd] at e2 e3 e4 e5
  let O := l'.zip l ++ c.map fun x => (x, x)
  have mO : ∀ x y, (x, y) ∈ O ↔ (∃ i : ℕ, l'[i]? = some x ∧ l[i]? = some y) ∨ (x ∈ c ∧ x = y) := by
    intro x y; simp only [O, List.mem_append, List.mem_map, Prod.mk.injEq]
    refine or_congr ?_ ⟨fun ⟨z, h, a, b⟩ => ⟨a ▸ h, a.symm.trans b⟩, fun ⟨h, e⟩ => ⟨x, h, rfl, e⟩⟩
    rw [List.mem_iff_getElem?]; simp only [List.getElem?_zip_eq_some]
  have hl'' := hY hl'
  -- vertices of the two lists compared with a vertex of c
  have cc : ∀ {i : ℕ} {x y w : V ι}, l'[i]? = some x → l[i]? = some y → w ∈ c → (x = w ↔ y = w) ∧ (adj x w ↔ adj y w) := by
    intro i x y w hx hy hw
    by_cases k : Le (col w).1 t
    · obtain ⟨m, hm⟩ := List.mem_iff_getElem?.mp ((hb w).mpr ⟨hw, k⟩)
      have a := e4 i m; have b := e5 i m
      simp only [hx, hy, hm, Option.some.injEq] at a b
      constructor
      · constructor
        · intro q; obtain ⟨_, p, q⟩ := a.mpr ⟨x, rfl, q.symm⟩; exact p.trans q.symm
        · intro q; obtain ⟨_, p, q⟩ := a.mp ⟨y, rfl, q.symm⟩; exact p.trans q.symm
      · constructor
        · intro q; obtain ⟨_, _, p, q, r⟩ := b.mpr ⟨x, w, rfl, rfl, q⟩; rw [p, q]; exact r
        · intro q; obtain ⟨_, _, p, q, r⟩ := b.mp ⟨y, w, rfl, rfl, q⟩; rw [p, q]; exact r
    · have far : ∀ x, Le (col x).1 u → x ≠ w ∧ ¬ adj x w := fun x hx => ⟨fun q => k (q ▸ fun n => (hx n).trans (u.2 (Nat.lt_succ_self n)).le),
        fun q => k fun n => ((adj_compat q).2 n).trans (hx (n+1))⟩
      have a := far x (hl'' x (List.mem_of_getElem? hx)); have b := far y (h1 y (List.mem_of_getElem? hy))
      exact ⟨iff_of_false a.1 b.1, iff_of_false a.2 b.2⟩
  have sy : ∀ {x y : V ι}, adj x y ↔ adj y x := Or.comm
  obtain ⟨g, g1, g2, g3⟩ := homogeneous O ⟨by
      intro x y h; rcases (mO x y).mp h with ⟨i, a, b⟩ | ⟨_, rfl⟩
      · have := congrArg (fun q : List (Color ι) => q[i]?) ec
        simp only [List.getElem?_map, a, b, Option.map_some, Option.some.injEq] at this; exact this.symm
      · rfl, by
      intro x y x' y' h h'
      rcases (mO _ _).mp h with ⟨i, a, b⟩ | ⟨k, rfl⟩ <;> rcases (mO _ _).mp h' with ⟨i', a', b'⟩ | ⟨k', rfl⟩
      · have q := e2 i i'; simp only [a, b, a', b', Option.some.injEq] at q
        constructor
        · intro r; obtain ⟨_, p, s⟩ := q.mpr ⟨x, rfl, r.symm⟩; exact p.trans s.symm
        · intro r; obtain ⟨_, p, s⟩ := q.mp ⟨y, rfl, r.symm⟩; exact p.trans s.symm
      · exact (cc a b k').1
      · rw [eq_comm, (cc a' b' k).1, eq_comm]
      · exact Iff.rfl, by
      intro x y x' y' h h'
      rcases (mO _ _).mp h with ⟨i, a, b⟩ | ⟨k, rfl⟩ <;> rcases (mO _ _).mp h' with ⟨i', a', b'⟩ | ⟨k', rfl⟩
      · have q := e3 i i'; simp only [a, b, a', b', Option.some.injEq] at q
        constructor
        · intro r; obtain ⟨_, _, p, s, r⟩ := q.mpr ⟨x, x', rfl, rfl, r⟩; rw [p, s]; exact r
        · intro r; obtain ⟨_, _, p, s, r⟩ := q.mp ⟨y, y', rfl, rfl, r⟩; rw [p, s]; exact r
      · exact (cc a b k').2
      · rw [sy, (cc a' b' k).2, sy]
      · exact Iff.rfl⟩
  have gl : l'.map g = l := by
    apply List.ext_getElem?; intro i
    rw [List.getElem?_map]
    cases p : l'[i]? with
    | none => have := List.getElem?_eq_none_iff.mp p; rw [← len] at this; rw [List.getElem?_eq_none_iff.mpr this]; rfl
    | some x =>
      have : i < l.length := by rw [len]; exact (List.getElem?_eq_some_iff.mp p).1
      have q := List.getElem?_eq_getElem this
      rw [q]; exact congrArg some (g3 _ ((mO _ _).mpr (.inl ⟨i, p, q⟩)))
  have fx := hc g ⟨g1, g2⟩ fun x hx => g3 (x, x) ((mO x x).mpr (.inr ⟨hx, rfl⟩))
  rw [← fx]; show l.map g.symm ∈ Y; rw [← gl, map_symm]; exact hl'

/-! ### The power step, by an explicit Cantor–Bernstein bijection -/
theorem E_D (u : Sq ι) (F : L ι → Set (L ι)) (hF : ∀ b, F b ⊆ Xs u) (eq : ∀ g, IsA g → ∀ b, F (b.map g) = act g (F b)) (b) :
    F b ⊆ Xs u ∧ Fs (F b) :=
  ⟨hF b, b, fun g a h => by rw [← eq g a, List.map_congr_left (g := id) h, List.map_id]⟩
theorem E1_sub (u : Sq ι) (b) : E1 u b ⊆ Xs u := by
  rintro l ⟨i, x, y, _, h, _, rfl⟩ z hz; rw [List.eq_of_mem_replicate hz]; exact h
theorem E2_sub (u : Sq ι) : ∀ b, E2 u b ⊆ Xs u
  | [] => Set.empty_subset _
  | _ :: _ => fun _ h => h.1
def up (u : Sq ι) (S : D (shift u)) : D2 u := ⟨{T | ∃ b ∈ S.1, E1 u b = T}, by
  rintro _ ⟨b, _, rfl⟩; exact E_D u _ (E1_sub u) (fun g a b => E1_act u a b) b, by
  obtain ⟨c, hc⟩ := S.2.2
  refine ⟨c, fun g a h => ?_⟩
  ext T; constructor
  · rintro ⟨b, hb, e⟩
    refine ⟨b.map g, ?_, by rw [E1_act u a, e, act_symm']⟩
    rw [← hc g a h]; show (b.map g).map g.symm ∈ S.1; rw [map_symm]; exact hb
  · rintro ⟨b, hb, rfl⟩
    rw [← hc g a h] at hb; exact ⟨_, hb, E1_act u a.symm b⟩⟩
def dn (u : Sq ι) (S : D2 u) : D (shift u) := ⟨{b | b ∈ Xs (shift u) ∧ E2 u b ∈ S.1}, fun _ h => h.1, by
  obtain ⟨c, hc⟩ := S.2.2
  refine ⟨c, fun g a h => ?_⟩
  ext b
  show (b.map g.symm ∈ Xs _ ∧ E2 u (b.map g.symm) ∈ S.1) ↔ _
  rw [Xs_map a.symm, E2_act u a.symm]
  have : act g.symm (E2 u b) ∈ S.1 ↔ E2 u b ∈ S.1 := by conv_rhs => rw [← hc g a h]
                                                        rfl
  rw [this]; rfl⟩
theorem up_inj (u : Sq ι) : Function.Injective (up u) := by
  intro S T e; apply Subtype.ext
  have one : ∀ S T : D (shift u), up u S = up u T → S.1 ⊆ T.1 := by
    intro S T e b hb
    have : E1 u b ∈ (up u T).1 := by rw [← e]; exact ⟨b, hb, rfl⟩
    obtain ⟨b', h, k⟩ := this
    rw [← E1_inj u (T.2.1 h) (S.2.1 hb) k]; exact h
  exact Set.Subset.antisymm (one S T e) (one T S e.symm)
theorem dn_inj (u : Sq ι) : Function.Injective (dn u) := by
  intro S T e; apply Subtype.ext
  have one : ∀ S T : D2 u, dn u S = dn u T → S.1 ⊆ T.1 := by
    intro S T e y hy
    obtain ⟨b, h, rfl⟩ := E2_onto u ⟨y, S.2.1 y hy⟩
    have : b ∈ (dn u T).1 := by rw [← e]; exact ⟨h, hy⟩
    exact this.2
  exact Set.Subset.antisymm (one S T e) (one T S e.symm)
theorem up_act (u : Sq ι) {g} (a : IsA g) (S) : up u (aD g a S) = aD2 g a (up u S) := by
  apply Subtype.ext; ext T; constructor
  · rintro ⟨b, hb, rfl⟩; exact ⟨_, hb, E1_act u a.symm b⟩
  · rintro ⟨b, hb, e⟩
    refine ⟨b.map g, ?_, by rw [E1_act u a, e, act_symm']⟩
    show (b.map g).map g.symm ∈ S.1; rw [map_symm]; exact hb
theorem dn_act (u : Sq ι) {g} (a : IsA g) (S) : dn u (aD2 g a S) = aD g a (dn u S) := by
  apply Subtype.ext; ext b
  show (b ∈ Xs _ ∧ act g.symm (E2 u b) ∈ S.1) ↔ (b.map g.symm ∈ Xs _ ∧ E2 u (b.map g.symm) ∈ S.1)
  rw [Xs_map a.symm, E2_act u a.symm]

section CB
variable {A B : Type*}
inductive Ch (f : A → B) (g : B → A) : A → Prop
  | base (a) : (∀ b, g b ≠ a) → Ch f g a
  | step (a) : Ch f g a → Ch f g (g (f a))
open Classical in
/-- defined without any choice: outside the chain set, g⁻¹(a) is unique -/
noncomputable def cb (f : A → B) (g : B → A) (a : A) : B :=
  if h : ¬ Ch f g a ∧ ∃ b, g b = a then h.2.choose else f a
variable {f : A → B} {g : B → A} (hf : Function.Injective f) (hg : Function.Injective g)
include hf hg
theorem cb1 {a} (h : Ch f g a) : cb f g a = f a := dif_neg fun q => q.1 h
theorem cb2 {a} (h : ¬ Ch f g a) : g (cb f g a) = a := by
  have : ∃ b, g b = a := by by_contra q; exact h (.base a fun b e => q ⟨b, e⟩)
  rw [cb, dif_pos ⟨h, this⟩]; exact this.choose_spec
theorem ch_step {a} : Ch f g (g (f a)) ↔ Ch f g a := by
  refine ⟨fun h => ?_, .step a⟩
  generalize e : g (f a) = x at h
  cases h with
  | base _ h => exact absurd e (h _)
  | step a' h => rw [hf (hg e)]; exact h
theorem cb_bij : Function.Bijective (cb f g) := by
  constructor
  · intro a b e
    by_cases p : Ch f g a <;> by_cases q : Ch f g b
    · rw [cb1 hf hg p, cb1 hf hg q] at e; exact hf e
    · have := cb2 hf hg q; rw [← e, cb1 hf hg p] at this; exact absurd (this ▸ .step a p) q
    · have := cb2 hf hg p; rw [e, cb1 hf hg q] at this; exact absurd (this ▸ .step b q) p
    · rw [← cb2 hf hg p, e, cb2 hf hg q]
  · intro b
    by_cases p : Ch f g (g b)
    · generalize e : g b = x at p
      cases p with
      | base _ h => exact absurd e (h _)
      | step a h => exact ⟨a, by rw [cb1 hf hg h]; exact (hg e).symm⟩
    · exact ⟨g b, hg (cb2 hf hg p)⟩
theorem cb_comm (σ σ' : A → A) (τ τ' : B → B) (s1 : ∀ a, σ (σ' a) = a) (s2 : ∀ a, σ' (σ a) = a)
    (f1 : ∀ a, f (σ a) = τ (f a)) (f2 : ∀ a, f (σ' a) = τ' (f a)) (g1 : ∀ b, g (τ b) = σ (g b)) (g2 : ∀ b, g (τ' b) = σ' (g b)) (a) :
    cb f g (σ a) = τ (cb f g a) := by
  have one : ∀ (σ σ' : A → A) (τ τ' : B → B), (∀ a, σ' (σ a) = a) → (∀ a, f (σ a) = τ (f a)) → (∀ b, g (τ b) = σ (g b)) →
      (∀ b, g (τ' b) = σ' (g b)) → ∀ a, Ch f g a → Ch f g (σ a) := by
    intro σ σ' τ τ' s f1 g1 g2 a h
    induction h with
    | base a h => exact .base _ fun b e => h (τ' b) (by rw [g2, e, s])
    | step a _ ih => rw [← g1, ← f1]; exact .step _ ih
  by_cases p : Ch f g a
  · rw [cb1 hf hg p, cb1 hf hg (one σ σ' τ τ' s2 f1 g1 g2 a p), f1]
  · have q : ¬ Ch f g (σ a) := fun q => p (by have := one σ' σ τ' τ s1 f2 g2 g1 _ q; rwa [s2] at this)
    apply hg; rw [cb2 hf hg q, g1, cb2 hf hg p]
end CB
/-- D(u⁻) is in bijection with the supported power set of D(u). -/
noncomputable def pw (u : Sq ι) : D (shift u) → D2 u := cb (up u) (dn u)
theorem pw_bij (u : Sq ι) : Function.Bijective (pw u) := cb_bij (up_inj u) (dn_inj u)
theorem pw_act (u : Sq ι) {g} (a : IsA g) (S) : pw u (aD g a S) = aD2 g a (pw u S) :=
  cb_comm (up_inj u) (dn_inj u) (aD g a) (aD g.symm a.symm) (aD2 g a) (aD2 g.symm a.symm)
    (fun S => Subtype.ext (act_symm' g S.1)) (fun S => Subtype.ext (act_symm g S.1))
    (up_act u a) (up_act u a.symm) (dn_act u a) (dn_act u a.symm) S

/-! ### The levels over a sequence s, and NF -/
def tail (s : Sq ι) : ℕ → Sq ι
  | 0 => s
  | n+1 => shift (tail s n)
def Lv (s : Sq ι) := Σ n, D (tail s n)
def lv {s : Sq ι} (x : Lv s) : ℕ := x.1
def In {s : Sq ι} (x y : Lv s) : Prop := ∃ n, ∃ a : D (tail s n), ∃ b : D (tail s (n+1)), x = ⟨n, a⟩ ∧ y = ⟨n+1, b⟩ ∧ a.1 ∈ (pw (tail s n) b).1
theorem In_iff {s : Sq ι} {n} (a : D (tail s n)) (b : D (tail s (n+1))) : In (⟨n, a⟩ : Lv s) ⟨n+1, b⟩ ↔ a.1 ∈ (pw (tail s n) b).1 := by
  constructor
  · rintro ⟨m, a', b', e1, e2, h⟩; cases e1; cases e2; exact h
  · exact fun h => ⟨n, a, b, rfl, rfl, h⟩
def aL {s : Sq ι} (g : V ι ≃ V ι) (a : IsA g) (x : Lv s) : Lv s := ⟨x.1, aD g a x.2⟩
theorem aL_symm {s : Sq ι} {g} (a : IsA g) (x : Lv s) : aL g a (aL g.symm a.symm x) = x := by
  obtain ⟨n, x⟩ := x; exact congrArg (Sigma.mk n) (Subtype.ext (act_symm' g x.1))
theorem aL_symm' {s : Sq ι} {g} (a : IsA g) (x : Lv s) : aL g.symm a.symm (aL g a x) = x := by
  obtain ⟨n, x⟩ := x; exact congrArg (Sigma.mk n) (Subtype.ext (act_symm g x.1))
theorem In_act1 {s : Sq ι} {g} (a : IsA g) {x y : Lv s} (h : In x y) : In (aL g a x) (aL g a y) := by
  obtain ⟨n, p, q, rfl, rfl, h⟩ := h
  refine ⟨n, aD g a p, aD g a q, rfl, rfl, ?_⟩
  refine (congrArg (fun z : D2 _ => act g p.1 ∈ z.1) (pw_act (tail s n) a q)).mpr ?_
  show act g.symm (act g p.1) ∈ (pw (tail s n) q).1; rw [act_symm]; exact h
theorem In_act {s : Sq ι} {g} (a : IsA g) (x y : Lv s) : In (aL g a x) (aL g a y) ↔ In x y :=
  ⟨fun h => by have := In_act1 a.symm h; rwa [aL_symm', aL_symm'] at this, In_act1 a⟩
theorem sat_act {s : Sq ι} {g} (a : IsA g) (k ty) : ∀ φ (v : ℕ → Lv s), TSat In lv k ty φ (fun i => aL g a (v i)) ↔ TSat In lv k ty φ v
  | .mem _ _, _ => In_act a _ _
  | .eq _ _, _ => (Function.LeftInverse.injective (aL_symm' a)).eq_iff
  | .neg φ, v => not_congr (sat_act a k ty φ v)
  | .and φ ψ, v => and_congr (sat_act a k ty φ v) (sat_act a k ty ψ v)
  | .all i φ, v => by
      have key : ∀ x, (fun m => aL g a (Function.update v i x m)) = Function.update (fun m => aL g a (v m)) i (aL g a x) := by
        intro x; funext m; by_cases e : m = i
        · subst e; simp
        · simp [Function.update_of_ne e]
      constructor
      · intro H x hx; refine (sat_act a k ty φ _).mp ?_; rw [key]; exact H _ hx
      · intro H y hy
        have := (sat_act a k ty φ _).mpr (H (aL g.symm a.symm y) hy); rw [key, aL_symm] at this; exact this
theorem aL_upd {s : Sq ι} {g} (a : IsA g) (v : ℕ → Lv s) (i m : ℕ) (z : Lv s) (h : aL g a (v m) = v m) :
    aL g a (Function.update v i z m) = Function.update v i (aL g a z) m := by
  by_cases e : m = i
  · subst e; rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne e, Function.update_of_ne e, h]
theorem supports {s : Sq ι} (v : ℕ → Lv s) : ∀ N, ∃ c : L ι, ∀ g (a : IsA g), (∀ x ∈ c, g x = x) → ∀ i < N, aL g a (v i) = v i
  | 0 => ⟨[], by simp⟩
  | N+1 => by
    obtain ⟨c, hc⟩ := supports v N; obtain ⟨d, hd⟩ := (v N).2.2.2
    refine ⟨c ++ d, fun g a h i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact hc g a (fun x hx => h x (by simp [hx])) i hi
    · exact congrArg (Sigma.mk _) (Subtype.ext (hd g a fun x hx => h x (by simp [hx])))

/-- Main theorem.  s is an increasing sequence (the critical sequence) and J is a map raising each level
over s by one and preserving all typed formulas (the restriction of the Reinhardt embedding).  Then the
direct limit of the levels along J is a model of NF. -/
theorem nf_from_shift (s : Sq ι) (J : Lv s → Lv s) (h : Elem In lv J) : ∃ (M : Type u) (E : M → M → Prop), Nonempty M ∧ NF E := by
  refine ⟨_, LE h, ⟨Quotient.mk (lim h) (⟨0, ⟨∅, Set.empty_subset _, [], fun g _ _ => rfl⟩⟩ : Lv s)⟩, nf_of_elem _ _ _ h (fun n => ⟨⟨n, ∅, Set.empty_subset _, [], fun g _ _ => rfl⟩, rfl⟩) ?_ ?_⟩
  · rintro ⟨n, y⟩ ⟨m, z⟩ l ne H
    simp only [lv] at l ne H; subst l
    obtain _ | n := m
    · exact absurd rfl ne
    refine congrArg (Sigma.mk _) ((pw_bij _).1 (Subtype.ext (Set.ext fun x => ?_)))
    have one : ∀ y z : D (tail s (n+1)), (∀ x : Lv s, x.1 + 1 = n + 1 → (In x ⟨n+1, y⟩ ↔ In x ⟨n+1, z⟩)) → x ∈ (pw (tail s n) y).1 → x ∈ (pw (tail s n) z).1 := by
      intro y z H hx
      exact (In_iff ⟨x, (pw _ y).2.1 x hx⟩ z).mp ((H ⟨n, _⟩ rfl).mp ((In_iff ⟨x, (pw _ y).2.1 x hx⟩ y).mpr hx))
    exact ⟨one y z H, one z y fun x hx => (H x hx).symm⟩
  · intro φ ty hs k v hv i
    obtain ⟨N, hN⟩ := ex_below φ
    obtain ⟨c, hc⟩ := supports v N
    let n := k + ty i
    let T : Set (Set (L ι)) := {S | ∃ p, TSat In lv k ty φ (Function.update v i ⟨n, ⟨S, p⟩⟩)}
    have mv : ∀ g (a : IsA g), (∀ x ∈ c, g x = x) → ∀ x : D (tail s n), TSat In lv k ty φ (Function.update v i ⟨n, x⟩) →
        TSat In lv k ty φ (Function.update v i ⟨n, aD g a x⟩) := by
      intro g a hg x hx
      refine (sat_congr _ _ _ N (fun _ _ => rfl) φ hN _ _ fun m hm => ?_).mp ((sat_act a k ty φ _).mpr hx)
      exact aL_upd a v i m ⟨n, x⟩ (hc g a hg m hm)
    have hT : Fs2 T := by
      refine ⟨c, fun g a hg => Set.ext fun S => ⟨fun ⟨p, hp⟩ => ?_, fun ⟨p, hp⟩ => ?_⟩⟩
      · have := mv g a hg _ hp
        have e : aD g a ⟨act g.symm S, p⟩ = ⟨S, (act_symm' g S) ▸ (aD g a ⟨act g.symm S, p⟩).2⟩ := Subtype.ext (act_symm' g S)
        rw [e] at this; exact ⟨_, this⟩
      · exact ⟨_, mv g.symm a.symm (fun x hx => by rw [Equiv.symm_apply_eq]; exact (hg x hx).symm) _ hp⟩
    obtain ⟨y, hy⟩ := (pw_bij (tail s n)).2 ⟨T, fun x hx => hx.1, hT⟩
    refine ⟨⟨n+1, y⟩, rfl, ?_⟩
    rintro ⟨m, x⟩ hm
    simp only [lv] at hm; subst hm
    refine (In_iff (n := k + ty i) x y).trans ?_
    rw [hy]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨x.2, h⟩⟩
end Part3
end RNF

namespace RNF
/-- the levels over s⁻ are the levels over s moved up by one -/
theorem tail_shift {ι : Type u} [LinearOrder ι] (s : Sq ι) : ∀ n, tail (shift s) n = tail s (n+1)
  | 0 => rfl
  | n+1 => congrArg shift (tail_shift s n)
/-- sanity: "x ∉ x" is not stratified -/
theorem russell_not_strat (ty : ℕ → ℕ) : ¬ Strat ty (.neg (.mem 0 0)) := by simp [Strat]
/-- sanity: comprehension for all formulas, stratified or not, is contradictory -/
theorem full_comprehension_false {M : Type u} (E : M → M → Prop) (v : ℕ → M)
    (h : ∀ a : Fm, ∀ i, ∃ y, ∀ x, E x y ↔ Sat E (fun _ _ => True) a (Function.update v i x)) : False := by
  obtain ⟨y, hy⟩ := h (.neg (.mem 0 0)) 0
  have := hy y; simp [Sat] at this
end RNF
#print axioms RNF.nf_from_shift
#print axioms RNF.tail_shift
#print axioms RNF.full_comprehension_false
