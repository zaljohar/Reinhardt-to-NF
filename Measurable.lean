import DirectRoute
set_option linter.all false
set_option warn.classDefReducibility false
/-!
# From a definable elementary embedding to NF, without forcing

`ZR.nf_of_definable` : if a model U of ZF has a nontrivial elementary embedding of its universe into a
transitive class M, definable from parameters, then there is a model of NF.

For a measurable cardinal, the ultrapower embedding has these properties (in ZFC).  That standard
fact is not formalized here.

The proof uses the class W, the intersection of the classes M_n, where x is in M_n if x is a member
of j^n(y) for some y.  W is a transitive model of ZF, j maps W elementarily into itself, and W has the
critical sequence s of j as a member.  The construction of `DirectRoute.lean` is then applied inside W.
-/
/-! Part 1. Formulas without parameters, and definitions that are uniform in the model. -/
namespace ZR
universe u
/-- no parameters; j is allowed -/
def Tm.np : Tm → Prop | .v _ => True | .p _ => False | .a t => t.np
def Fm.np : Fm → Prop
  | .mem s t => s.np ∧ t.np | .eq s t => s.np ∧ t.np
  | .neg f => f.np | .and f g => f.np ∧ g.np | .all f => f.np
/-- turn parameters into variables -/
def Tm.q (f g : ℕ → ℕ) : Tm → Tm | .v n => .v (f n) | .p n => .v (g n) | .a t => .a (t.q f g)
def Fm.q : (ℕ → ℕ) → (ℕ → ℕ) → Fm → Fm
  | f, g, .mem s t => .mem (s.q f g) (t.q f g) | f, g, .eq s t => .eq (s.q f g) (t.q f g)
  | f, g, .neg a => .neg (a.q f g) | f, g, .and a b => .and (a.q f g) (b.q f g) | f, g, .all a => .all (a.q (lift f) fun n => g n + 1)
theorem Tm.q_np (f g) : ∀ t : Tm, (t.q f g).np | .v _ => trivial | .p _ => trivial | .a t => Tm.q_np f g t
theorem Fm.q_np : ∀ (a : Fm) (f g), (a.q f g).np
  | .mem s t, f, g => ⟨s.q_np f g, t.q_np f g⟩ | .eq s t, f, g => ⟨s.q_np f g, t.q_np f g⟩
  | .neg a, f, g => Fm.q_np a f g | .and a b, f, g => ⟨Fm.q_np a f g, Fm.q_np b f g⟩ | .all a, f, g => Fm.q_np a _ _
theorem Tm.rn_np (f g) : ∀ t : Tm, t.np → (t.ren f g).np | .v _, _ => trivial | .a t, h => Tm.rn_np f g t h
theorem Fm.rn_np : ∀ (a : Fm) (f g), a.np → (a.ren f g).np
  | .mem s t, f, g, h => ⟨s.rn_np f g h.1, t.rn_np f g h.2⟩ | .eq s t, f, g, h => ⟨s.rn_np f g h.1, t.rn_np f g h.2⟩
  | .neg a, f, g, h => Fm.rn_np a f g h
  | .and a b, f, g, h => ⟨a.rn_np f g h.1, b.rn_np f g h.2⟩ | .all a, f, g, h => Fm.rn_np a _ g h
theorem Tm.pure_np : ∀ t : Tm, t.pure → t.np | .v _, _ => trivial
theorem Fm.pure_np : ∀ a : Fm, a.pure → a.np
  | .mem s t, h => ⟨s.pure_np h.1, t.pure_np h.2⟩ | .eq s t, h => ⟨s.pure_np h.1, t.pure_np h.2⟩
  | .neg a, h => Fm.pure_np a h | .and a b, h => ⟨a.pure_np h.1, b.pure_np h.2⟩ | .all a, h => Fm.pure_np a h
section
variable {X : Type u} [LS X]
theorem Tm.ev_q (f g) (w u : ℕ → X) : ∀ t : Tm, (t.q f g).ev w u = t.ev (fun n => u (g n)) (fun n => u (f n))
  | .v _ => rfl | .p _ => rfl | .a t => congrArg j (Tm.ev_q f g w u t)
theorem sat_q (w : ℕ → X) : ∀ (a : Fm) (f g) (u : ℕ → X), Sat w (a.q f g) u ↔ Sat (fun n => u (g n)) a (fun n => u (f n))
  | .mem s t, f, g, v => by simp only [Fm.q, Sat, Tm.ev_q]
  | .eq s t, f, g, v => by simp only [Fm.q, Sat, Tm.ev_q]
  | .neg a, f, g, v => not_congr (sat_q w a f g v)
  | .and a b, f, g, v => and_congr (sat_q w a f g v) (sat_q w b f g v)
  | .all a, f, g, v => forall_congr' fun x => by
      rw [sat_q w a]
      have : (fun n => cons x v (lift f n)) = cons x (fun n => v (f n)) := by funext n; cases n <;> rfl
      rw [this]; rfl
theorem Tm.ev_np (w w' v : ℕ → X) : ∀ t : Tm, t.np → t.ev w v = t.ev w' v
  | .v _, _ => rfl | .a t, h => congrArg j (Tm.ev_np w w' v t h)
theorem sat_np (w w' : ℕ → X) : ∀ (a : Fm), a.np → ∀ v, Sat w a v ↔ Sat w' a v
  | .mem s t, h, v => by simp only [Sat]; rw [s.ev_np w w' v h.1, t.ev_np w w' v h.2]
  | .eq s t, h, v => by simp only [Sat]; rw [s.ev_np w w' v h.1, t.ev_np w w' v h.2]
  | .neg a, h, v => not_congr (sat_np w w' a h v)
  | .and a b, h, v => and_congr (sat_np w w' a h.1 v) (sat_np w w' b h.2 v)
  | .all a, h, v => forall_congr' fun x => sat_np w w' a h _
end
theorem Tm.bd : ∀ t : Tm, ∃ K : ℕ, ∀ K' ≥ K, ∀ (X : Type u) [LS X] (w v v' : ℕ → X), (∀ n < K', v n = v' n) → t.ev w v = t.ev w v'
  | .v n => ⟨n+1, fun K' hK X _ w v v' h => h n (by omega)⟩
  | .p n => ⟨0, fun K' hK X _ w v v' h => rfl⟩
  | .a t => let ⟨K, h⟩ := Tm.bd t; ⟨K, fun K' hK X _ w v v' e => congrArg j (h K' hK X w v v' e)⟩
/-- the truth of a formula depends on finitely many variables -/
theorem Fm.bd : ∀ a : Fm, ∃ K : ℕ, ∀ K' ≥ K, ∀ (X : Type u) [LS X] (w v v' : ℕ → X), (∀ n < K', v n = v' n) → (Sat w a v ↔ Sat w a v')
  | .mem s t => let ⟨K, h⟩ := s.bd; let ⟨L, k⟩ := t.bd
    ⟨K+L, fun K' hK X _ w v v' e => by simp only [Sat]; rw [h K' (by omega) X w v v' e, k K' (by omega) X w v v' e]⟩
  | .eq s t => let ⟨K, h⟩ := s.bd; let ⟨L, k⟩ := t.bd
    ⟨K+L, fun K' hK X _ w v v' e => by simp only [Sat]; rw [h K' (by omega) X w v v' e, k K' (by omega) X w v v' e]⟩
  | .neg a => let ⟨K, h⟩ := a.bd; ⟨K, fun K' hK X _ w v v' e => not_congr (h K' hK X w v v' e)⟩
  | .and a b => let ⟨K, h⟩ := a.bd; let ⟨L, k⟩ := b.bd
    ⟨K+L, fun K' hK X _ w v v' e => and_congr (h K' (by omega) X w v v' e) (k K' (by omega) X w v v' e)⟩
  | .all a => let ⟨K, h⟩ := a.bd; ⟨K, fun K' hK X _ w v v' e => forall_congr' fun x => h (K'+1) (by omega) X w _ _ fun n hn => by
      cases n with | zero => rfl | succ n => exact e n (by omega)⟩
theorem all_it {X : Type u} [LS X] (w : ℕ → X) : ∀ (K : ℕ) (g : Fm) (v : ℕ → X), Sat w (Fm.all^[K] g) v ↔ ∀ v', (∀ n, v' (n+K) = v n) → Sat w g v'
  | 0, g, v => ⟨fun h v' e => by rw [show v' = v from funext e]; exact h, fun h => h v fun _ => rfl⟩
  | K+1, g, v => by
    rw [Function.iterate_succ_apply, all_it w K]
    constructor
    · intro h v' e
      have := h (tl v') (fun n => e n) (v' 0)
      rwa [show cons (v' 0) (tl v') = v' by funext n; cases n <;> rfl] at this
    · exact fun h v' e x => h (cons x v') fun n => e n
theorem all_np : ∀ (K : ℕ) (g : Fm), g.np → (Fm.all^[K] g).np
  | 0, g, h => h | K+1, g, h => by rw [Function.iterate_succ_apply]; exact all_np K _ h
/-- universal closure in all variables but one -/
theorem clos (a : Fm) (ha : a.np) : ∃ b : Fm, b.np ∧ ∀ (X : Type u) [LS X] (w v : ℕ → X), Sat w b v ↔ ∀ u, Sat w a (cons (v 0) u) := by
  obtain ⟨K, hK⟩ := a.bd
  refine ⟨Fm.all^[K] (a.ren (fun | 0 => K | n+1 => n) id), all_np _ _ (a.rn_np _ _ ha), fun X _ w v => ?_⟩
  rw [all_it]
  constructor
  · intro h u
    have := h (fun n => if n < K then u n else v (n-K)) fun n => by simp
    rw [sat_ren] at this
    refine (hK (K+1) (by omega) X w _ _ fun n hn => ?_).mp this
    cases n with
    | zero => simp [cons]
    | succ n => simp only [cons]; rw [if_pos (by omega)]
  · intro h v' e
    rw [sat_ren]
    refine (hK K le_rfl X w _ _ fun n hn => ?_).mp (h v')
    cases n with
    | zero => simp only [cons]; rw [← e 0]; simp
    | succ n => rfl

end ZR
namespace ZR
universe u
/-- a predicate given by one formula, without parameters, in all models at once -/
def Uf (P : ∀ (X : Type u) [ZF X], (ℕ → X) → Prop) : Prop := ∃ a : Fm, a.np ∧ ∀ (X : Type u) [ZF X] (w v : ℕ → X), P X v ↔ Sat w a v
def Ut (t : ∀ (X : Type u) [ZF X], (ℕ → X) → X) : Prop := Uf fun X _ v => v 0 = t X (fun n => v (n+1))
section
variable {P Q : ∀ (X : Type u) [ZF X], (ℕ → X) → Prop} {s t : ∀ (X : Type u) [ZF X], (ℕ → X) → X}
theorem Uf.congr (h : Uf P) (e : ∀ X [ZF X] v, Q X v ↔ P X v) : Uf Q := let ⟨a, p, q⟩ := h; ⟨a, p, fun X _ w v => (e X v).trans (q X w v)⟩
theorem Uf.ren (h : Uf P) (f : ℕ → ℕ) : Uf fun X _ v => P X fun n => v (f n) :=
  let ⟨a, p, q⟩ := h; ⟨a.ren f id, a.rn_np _ _ p, fun X _ w v => by rw [sat_ren]; exact q X _ _⟩
theorem Uf.neg (h : Uf P) : Uf fun X _ v => ¬ P X v := let ⟨a, p, q⟩ := h; ⟨.neg a, p, fun X _ w v => not_congr (q X w v)⟩
theorem Uf.and (h : Uf P) (k : Uf Q) : Uf fun X _ v => P X v ∧ Q X v :=
  let ⟨a, p, q⟩ := h; let ⟨a', p', q'⟩ := k; ⟨.and a a', ⟨p, p'⟩, fun X _ w v => and_congr (q X w v) (q' X w v)⟩
theorem Uf.all {P : ∀ (X : Type u) [ZF X], X → (ℕ → X) → Prop} (h : Uf fun X _ v => P X (v 0) (fun n => v (n+1))) : Uf fun X _ v => ∀ x, P X x v :=
  let ⟨a, p, q⟩ := h; ⟨.all a, p, fun X _ w v => forall_congr' fun x => q X w (cons x v)⟩
theorem Uf.ex {P : ∀ (X : Type u) [ZF X], X → (ℕ → X) → Prop} (h : Uf fun X _ v => P X (v 0) (fun n => v (n+1))) : Uf fun X _ v => ∃ x, P X x v :=
  (Uf.neg (Uf.all (P := fun X _ x v => ¬ P X x v) h.neg)).congr fun X _ v => by simp
theorem Uf.or (h : Uf P) (k : Uf Q) : Uf fun X _ v => P X v ∨ Q X v := (h.neg.and k.neg).neg.congr fun X _ v => by tauto
theorem Uf.imp (h : Uf P) (k : Uf Q) : Uf fun X _ v => P X v → Q X v := (h.and k.neg).neg.congr fun X _ v => by tauto
theorem Uf.iff (h : Uf P) (k : Uf Q) : Uf fun X _ v => (P X v ↔ Q X v) := ((h.imp k).and (k.imp h)).congr fun X _ v => by tauto
theorem Uf.allv {P : ∀ (X : Type u) [ZF X], X → (ℕ → X) → Prop} (h : Uf fun X _ v => P X (v 0) (fun n => v (n+1))) : Uf fun X _ v => ∀ u, P X (v 0) u := by
  obtain ⟨a, p, q⟩ := h; obtain ⟨b, hb, k⟩ := clos a p
  exact ⟨b, hb, fun X _ w v => by rw [k X w v]; exact forall_congr' fun u => q X w (cons (v 0) u)⟩
theorem Ut.var (k : ℕ) : Ut (fun X _ v => v k) := ⟨.eq (.v 0) (.v (k+1)), ⟨trivial, trivial⟩, fun _ _ _ _ => Iff.rfl⟩
theorem Uf.two {R : ∀ (X : Type u) [ZF X], X → X → Prop} (hR : Uf fun X _ v => R X (v 1) (v 0)) (hs : Ut s) (ht : Ut t) : Uf fun X _ v => R X (s X v) (t X v) :=
  (Uf.ex (P := fun X _ x v => x = s X v ∧ ∃ y, y = t X v ∧ R X x y)
    (Uf.and hs (Uf.ex (P := fun X _ y v => y = t X (fun n => v (n+1)) ∧ R X (v 0) y)
      (Uf.and ((Uf.ren ht (fun n => if n = 0 then 0 else n+1)).congr fun X _ v => Iff.rfl) (hR.congr fun _ _ _ => Iff.rfl))))).congr
    fun X _ v => by simp
theorem Uf.mem (hs : Ut s) (ht : Ut t) : Uf fun X _ v => s X v ε t X v :=
  Uf.two (R := fun X _ x y => x ε y) ⟨.mem (.v 1) (.v 0), ⟨trivial, trivial⟩, fun _ _ _ _ => Iff.rfl⟩ hs ht
theorem Uf.eq (hs : Ut s) (ht : Ut t) : Uf fun X _ v => s X v = t X v :=
  Uf.two (R := fun X _ x y => x = y) ⟨.eq (.v 1) (.v 0), ⟨trivial, trivial⟩, fun _ _ _ _ => Iff.rfl⟩ hs ht
theorem Ut.shift (h : Ut t) : Ut fun X _ v => t X fun n => v (n+1) := (Uf.ren h (fun n => if n = 0 then 0 else n+1)).congr fun _ _ _ => Iff.rfl
theorem Ut.ap (ht : Ut t) : Ut fun X _ v => j (t X v) :=
  Uf.two (s := fun X _ v => v 0) (t := fun X _ v => t X fun n => v (n+1)) (R := fun X _ x y => x = j y)
    ⟨.eq (.v 1) (.a (.v 0)), ⟨trivial, trivial⟩, fun _ _ _ _ => Iff.rfl⟩ (Ut.var 0) ht.shift
theorem Uf.sub (h : Uf Q) (t : ℕ → ∀ (X : Type u) [ZF X], (ℕ → X) → X) (ht : ∀ n, Ut (t n)) : Uf fun X _ v => Q X fun n => t n X v := by
  obtain ⟨a, p, q⟩ := h
  refine Uf.congr (P := fun X _ v => Sat (fun _ => ZF.ne.some) a fun n => t n X v) ?_ fun X _ v => q X _ _
  have tm : ∀ (s : Tm), s.np → ∀ t : ℕ → ∀ (X : Type u) [ZF X], (ℕ → X) → X, (∀ n, Ut (t n)) → Ut fun X _ v => s.ev (fun _ => ZF.ne.some) fun n => t n X v := by
    intro s; induction s with
    | v n => intro _ t ht; exact ht n
    | p n => intro p; exact p.elim
    | a s ih => intro p t ht; exact Ut.ap (ih p t ht)
  clear q
  induction a generalizing t with
  | mem s s' => exact Uf.mem (tm s p.1 t ht) (tm s' p.2 t ht)
  | eq s s' => exact Uf.eq (tm s p.1 t ht) (tm s' p.2 t ht)
  | neg a ih => exact (ih t ht p).neg
  | and a a' ih ih' => exact (ih t ht p.1).and (ih' t ht p.2)
  | all a ih =>
    refine Uf.all (P := fun X _ x v => Sat (fun _ => ZF.ne.some) a (cons x fun n => t n X v)) ?_
    refine (ih (fun n => match n with | 0 => fun X _ v => v 0 | n+1 => fun X _ v => t n X fun n => v (n+1)) ?_ p).congr fun X _ v => ?_
    · intro n; cases n with | zero => exact Ut.var 0 | succ n => exact (ht n).shift
    · refine iff_of_eq (congrArg _ (funext fun n => ?_)); cases n <;> rfl
variable {t1 t2 t3 : ∀ (X : Type u) [ZF X], (ℕ → X) → X}
theorem Uf.s1 {R : ∀ (X : Type u) [ZF X], X → Prop} (h : Uf fun X _ v => R X (v 0)) (h1 : Ut t1) : Uf fun X _ v => R X (t1 X v) := h.sub (fun _ => t1) fun _ => h1
theorem Uf.s2 {R : ∀ (X : Type u) [ZF X], X → X → Prop} (h : Uf fun X _ v => R X (v 0) (v 1)) (h1 : Ut t1) (h2 : Ut t2) : Uf fun X _ v => R X (t1 X v) (t2 X v) :=
  h.sub (fun | 0 => t1 | _ => t2) fun | 0 => h1 | _+1 => h2
theorem Uf.s3 {R : ∀ (X : Type u) [ZF X], X → X → X → Prop} (h : Uf fun X _ v => R X (v 0) (v 1) (v 2)) (h1 : Ut t1) (h2 : Ut t2) (h3 : Ut t3) :
    Uf fun X _ v => R X (t1 X v) (t2 X v) (t3 X v) := h.sub (fun | 0 => t1 | 1 => t2 | _ => t3) fun | 0 => h1 | 1 => h2 | _+2 => h3
theorem Ut.s1 {F : ∀ (X : Type u) [ZF X], X → X} (h : Ut fun X _ v => F X (v 0)) (h1 : Ut t1) : Ut fun X _ v => F X (t1 X v) :=
  Uf.s2 (R := fun X _ x y => x = F X y) h (Ut.var 0) h1.shift
theorem Ut.s2 {F : ∀ (X : Type u) [ZF X], X → X → X} (h : Ut fun X _ v => F X (v 0) (v 1)) (h1 : Ut t1) (h2 : Ut t2) : Ut fun X _ v => F X (t1 X v) (t2 X v) :=
  Uf.s3 (R := fun X _ x y z => x = F X y z) h (Ut.var 0) h1.shift h2.shift
/-- a uniform definition is a definition in each model -/
theorem Uf.df (h : Uf P) (X : Type u) [ZF X] : Df true (P X) := let ⟨a, _, q⟩ := h; ⟨a, fun _ => ZF.ne.some, fun e => (nomatch e), fun v => q X _ v⟩
end
syntax "ustep" : tactic
macro_rules | `(tactic| ustep) => `(tactic| with_reducible apply Ut.ap)
macro_rules | `(tactic| ustep) => `(tactic| with_reducible exact Ut.var _)
macro_rules | `(tactic| ustep) => `(tactic| with_reducible apply Uf.eq)
macro_rules | `(tactic| ustep) => `(tactic| with_reducible apply Uf.mem)
macro_rules | `(tactic| ustep) => `(tactic| with_reducible apply Uf.all)
macro_rules | `(tactic| ustep) => `(tactic| with_reducible apply Uf.ex)
macro_rules | `(tactic| ustep) => `(tactic| with_reducible apply Uf.imp)
macro_rules | `(tactic| ustep) => `(tactic| with_reducible apply Uf.iff)
macro_rules | `(tactic| ustep) => `(tactic| with_reducible apply Uf.or)
macro_rules | `(tactic| ustep) => `(tactic| with_reducible apply Uf.and)
macro_rules | `(tactic| ustep) => `(tactic| with_reducible apply Uf.neg)
macro "ufn" : tactic => `(tactic| (repeat' first | with_reducible assumption | ustep))
theorem Ut.emp' : Ut (fun X _ _ => emp) :=
  (show Uf fun X _ v => ∀ x, ¬ x ε v 0 by ufn).congr fun X _ v => eq_emp
macro_rules | `(tactic| ustep) => `(tactic| with_reducible exact Ut.emp')
theorem Ut.mk {P : ∀ (X : Type u) [ZF X], X → (ℕ → X) → Prop} (h : Uf fun X _ v => P X (v 0) (fun n => v (n+1))) : Ut fun X _ v => mk fun x => P X x v := by
  have h2 : Uf fun X _ v => P X (v 0) (fun n => v (n+2)) := (h.ren fun n => if n = 0 then 0 else n+1).congr fun _ _ _ => Iff.rfl
  have h3 : Uf fun X _ v => P X (v 0) (fun n => v (n+3)) := (h.ren fun n => if n = 0 then 0 else n+2).congr fun _ _ _ => Iff.rfl
  have : Uf fun X _ v => (∀ x, x ε v 0 ↔ P X x (fun n => v (n+1))) ∨ (¬ ∃ b, ∀ x, x ε b ↔ P X x (fun n => v (n+1))) ∧ v 0 = emp := by
    refine Uf.or (Uf.all (Uf.iff (by ufn) h2)) (Uf.and (Uf.neg (Uf.ex (Uf.all (Uf.iff (by ufn) h3)))) (by ufn))
  refine this.congr fun X _ v => ?_
  by_cases q : isS fun x => P X x (fun n => v (n+1))
  · constructor
    · intro e; left; intro x; rw [e, mem_mk q]
    · rintro (e | e)
      · exact ext fun x => by rw [e, mem_mk q]
      · exact absurd q e.1
  · have e : ZR.mk (fun x => P X x (fun n => v (n+1))) = emp := dif_neg q
    show v 0 = ZR.mk (fun x => P X x fun n => v (n+1)) ↔ _
    rw [e]; constructor
    · exact fun e => .inr ⟨q, e⟩
    · rintro (e | e); exacts [absurd ⟨_, e⟩ q, e.2]
macro_rules | `(tactic| ustep) => `(tactic| with_reducible apply Ut.mk)
theorem Uf.sb' : Uf fun X _ v => sb (v 0) (v 1) := by unfold sb; ufn
theorem Ut.pr' : Ut fun X _ v => pr (v 0) (v 1) := by unfold pr; ufn
theorem Ut.un' : Ut fun X _ v => un (v 0) := by unfold un; ufn
macro_rules | `(tactic| ustep) => `(tactic| with_reducible apply Uf.s2 Uf.sb')
macro_rules | `(tactic| ustep) => `(tactic| with_reducible apply Ut.s2 Ut.pr')
macro_rules | `(tactic| ustep) => `(tactic| with_reducible apply Ut.s1 Ut.un')
theorem Ut.su' : Ut fun X _ v => su (v 0) := by unfold su uni sg; ufn
theorem Ut.op' : Ut fun X _ v => op (v 0) (v 1) := by unfold op sg; ufn
macro_rules | `(tactic| ustep) => `(tactic| with_reducible apply Ut.s1 Ut.su')
macro_rules | `(tactic| ustep) => `(tactic| with_reducible apply Ut.s2 Ut.op')
theorem Ut.om' : Ut fun X _ _ => om := by unfold om ind; ufn
theorem Uf.On' : Uf fun X _ v => On (v 0) := by unfold On trn; ufn
theorem Ut.rk' : Ut fun X _ v => rk (v 0) := by unfold rk rc Rc Att Grk; ufn
macro_rules | `(tactic| ustep) => `(tactic| with_reducible exact Ut.om')
macro_rules | `(tactic| ustep) => `(tactic| with_reducible apply Uf.s1 Uf.On')
macro_rules | `(tactic| ustep) => `(tactic| with_reducible apply Ut.s1 Ut.rk')

end ZR
namespace ZR
universe u
/-! Part 2. The iterates jⁿ(y), the classes Mₙ and their intersection W, in any model. -/
section
variable {X : Type u} [ZF X]
/-- z is jⁿ(y) -/
def JJ (y n z : X) : Prop := ∃ f, op n z ε f ∧ ∀ m z, op m z ε f → (m = emp ∧ z = y) ∨ ∃ m' z', m = su m' ∧ z = j z' ∧ op m' z' ε f
theorem Df.JJ' : Df true fun v : ℕ → X => JJ (v 0) (v 1) (v 2) := by unfold JJ; dfn
theorem JJ_ex (y : X) : ∀ n, n ε om → ∃ z, JJ y n z ∧ ∀ z', JJ y n z' → z' = z := by
  refine om_ind (P := fun n => ∃ z, JJ y n z ∧ ∀ z', JJ y n z' → z' = z) ?_ ?_ ?_
  · unfold JJ; dfn
  · refine ⟨y, ⟨sg (op emp y), by simp, fun m z h => .inl (op_inj.mp (mem_sg.mp h))⟩, ?_⟩
    rintro z ⟨f, h, k⟩
    rcases k _ _ h with h | ⟨m, z, e, _⟩
    · exact h.2
    · exact absurd e.symm (su_ne m)
  · rintro n hn ⟨z, ⟨f, h, k⟩, u⟩
    refine ⟨j z, ⟨uni f (sg (op (su n) (j z))), by simp, fun m z' hz => ?_⟩, ?_⟩
    · rw [mem_uni, mem_sg] at hz
      rcases hz with hz | hz
      · rcases k _ _ hz with q | ⟨m', z', a, b, c⟩
        · exact .inl q
        · exact .inr ⟨m', z', a, b, by simp [c]⟩
      · obtain ⟨rfl, rfl⟩ := op_inj.mp hz
        exact .inr ⟨n, z, rfl, rfl, by simp [h]⟩
    · rintro y' ⟨f', h', k'⟩
      rcases k' _ _ h' with q | ⟨m', z', a, b, c⟩
      · exact absurd q.1 (su_ne n)
      · rw [b, u z' ⟨f', su_inj a ▸ c, k'⟩]
/-- jⁿ(y) -/
noncomputable def ji (n y : X) : X := un (mk fun z => JJ y n z)
theorem ji_iff {n y z : X} (hn : n ε om) : JJ y n z ↔ z = ji n y := by
  obtain ⟨z', h, u⟩ := JJ_ex y n hn
  have e : ji n y = z' := un_the h u
  rw [e]; exact ⟨u z, fun q => q ▸ h⟩
theorem ji_zero (y : X) : ji emp y = y := ((ji_iff zero_om).mp ⟨sg (op emp y), by simp, fun m z h => .inl (op_inj.mp (mem_sg.mp h))⟩).symm
theorem ji_su {n : X} (hn : n ε om) (y : X) : ji (su n) y = j (ji n y) := by
  obtain ⟨f, h, k⟩ := (ji_iff (y := y) hn).mpr rfl
  refine ((ji_iff (su_om hn)).mp ⟨uni f (sg (op (su n) (j (ji n y)))), by simp, fun m z' hz => ?_⟩).symm
  rw [mem_uni, mem_sg] at hz
  rcases hz with hz | hz
  · rcases k _ _ hz with q | ⟨m', z', a, b, c⟩
    · exact .inl q
    · exact .inr ⟨m', z', a, b, by simp [c]⟩
  · obtain ⟨rfl, rfl⟩ := op_inj.mp hz
    exact .inr ⟨n, _, rfl, rfl, by simp [h]⟩
end
theorem Ut.ji' : Ut fun X _ v => ji (v 0) (v 1) := by unfold ji JJ; ufn
macro_rules | `(tactic| ustep) => `(tactic| with_reducible apply Ut.s2 Ut.ji')
section
variable {X : Type u} [ZF X]
def Mn (n x : X) : Prop := ∃ y, x ε ji n y
def Wc' (x : X) : Prop := ∀ n, n ε om → Mn n x
end
theorem Uf.Mn' : Uf fun X _ v => Mn (v 0) (v 1) := by unfold Mn; ufn
macro_rules | `(tactic| ustep) => `(tactic| with_reducible apply Uf.s2 Uf.Mn')
theorem Uf.Wc' : Uf fun X _ v => Wc' (v 0) := by unfold ZR.Wc'; ufn
macro_rules | `(tactic| ustep) => `(tactic| with_reducible apply Uf.s1 Uf.Wc')

end ZR
namespace ZR
universe u
/-! Part 3. An elementary embedding of the universe into a transitive class M. -/
/-- j is elementary from (U, ε, j) to (M, ε, k), where M is a transitive class -/
class Emb (U : Type u) [ZF U] where
  M : U → Prop
  k : {x // M x} → {x // M x}
  tr : ∀ {x y : U}, M x → y ε x → M y
  jm : ∀ x : U, M (j x)
  el : ∀ a : Fm, a.np → ∀ (w v : ℕ → U) (w' : ℕ → {x // M x}),
    Sat w a v ↔ @Sat {x // M x} ⟨fun x y => x.1 ε y.1, k⟩ w' a (fun n => ⟨j (v n), jm _⟩)
  nontriv : ∃ x : U, j x ≠ x
export Emb (M)
def Nt (U : Type u) [ZF U] [Emb U] : Type u := {x : U // M x}
section
variable {U : Type u} [ZF U] [Emb U]
instance : LS (Nt U) := ⟨fun x y => x.1 ε y.1, Emb.k⟩
def i (x : U) : Nt U := ⟨j x, Emb.jm x⟩
theorem mem_N {x y : Nt U} : x ε y ↔ x.1 ε y.1 := Iff.rfl
theorem trs (a : Fm) (ha : a.np) (w : ℕ → U) (h : ∀ u : ℕ → U, Sat w a u) (w' u' : ℕ → Nt U) : Sat w' a u' := by
  obtain ⟨b, hb, q⟩ := clos (a.ren (· + 1) id) (a.rn_np _ _ ha)
  have h1 : Sat w b w := (q U w w).mpr fun u => by rw [sat_ren]; exact h _
  have h2 := (Emb.el b hb w w w').mp h1
  have := (q (Nt U) w' _).mp h2 u'
  rwa [sat_ren] at this
def Fm.im (a b : Fm) : Fm := .neg (.and a (.neg b))
def Fm.ex' (a : Fm) : Fm := .neg (.all (.neg a))
section
variable {X : Type u} [LS X] {w v : ℕ → X} {a b : Fm}
theorem sat_im : Sat w (a.im b) v ↔ (Sat w a v → Sat w b v) := by simp [Fm.im, Sat]
theorem sat_ex : Sat w (a.ex') v ↔ ∃ x, Sat w a (cons x v) := by simp [Fm.ex', Sat]
end
abbrev vm (a b : ℕ) : Fm := .mem (.v a) (.v b)
abbrev ve (a b : ℕ) : Fm := .eq (.v a) (.v b)
def Fm.eqv (a b : Fm) : Fm := .and (a.im b) (b.im a)
theorem sat_eqv {X : Type u} [LS X] {w v : ℕ → X} {a b : Fm} : Sat w (a.eqv b) v ↔ (Sat w a v ↔ Sat w b v) := by
  simp only [Fm.eqv, Sat, sat_im]; exact iff_iff_implies_and_implies.symm
def mg {X : Type u} (a : X) (w v : ℕ → X) : ℕ → X := fun n => if n = 0 then a else if n % 2 = 1 then v (n/2) else w (n/2-1)
section
variable {X : Type u} (a : X) (w v : ℕ → X)
theorem mg0 : mg a w v 0 = a := rfl
theorem mgv (n) : mg a w v (2*n+1) = v n := by unfold mg; rw [if_neg (by omega), if_pos (by omega)]; congr 1; omega
theorem mgw (n) : mg a w v (2*n+2) = w n := by unfold mg; rw [if_neg (by omega), if_neg (by omega)]; congr 1; omega
end
def sepF (f : Fm) : Fm := .ex' (.all (.eqv (vm 0 1) (.and (vm 0 2) (f.q (fun | 0 => 0 | n+1 => 2*n+1+2) fun n => 2*n+2+2))))
theorem sat_sepF {X : Type u} [LS X] (f : Fm) (w' u : ℕ → X) : Sat w' (sepF f) u ↔
    ∃ c, ∀ x, x ε c ↔ x ε u 0 ∧ Sat (fun n => u (2*n+2)) f (cons x fun n => u (2*n+1)) := by
  unfold sepF; rw [sat_ex]
  refine exists_congr fun c => forall_congr' fun x => ?_
  rw [sat_eqv]; refine iff_congr Iff.rfl (and_congr Iff.rfl ?_)
  rw [sat_q]; refine iff_of_eq (congrArg _ (funext fun n => ?_)); cases n <;> rfl
def replF (f : Fm) : Fm :=
  .im (.all (.im (vm 0 1) (.ex' (.and (f.q (fun | 0 => 0 | 1 => 1 | n+2 => 2*n+1+2) fun n => 2*n+2+2)
      (.all (.im (f.q (fun | 0 => 0 | 1 => 2 | n+2 => 2*n+1+3) fun n => 2*n+2+3) (ve 0 1)))))))
    (.ex' (.all (.im (vm 0 2) (.ex' (.and (vm 0 2) (f.q (fun | 0 => 0 | 1 => 1 | n+2 => 2*n+1+3) fun n => 2*n+2+3))))))
theorem sat_replF {X : Type u} [LS X] (f : Fm) (w' u : ℕ → X) : Sat w' (replF f) u ↔
    ((∀ x, x ε u 0 → ∃! y, Sat (fun n => u (2*n+2)) f (cons y (cons x fun n => u (2*n+1)))) →
      ∃ c, ∀ x, x ε u 0 → ∃ y, y ε c ∧ Sat (fun n => u (2*n+2)) f (cons y (cons x fun n => u (2*n+1)))) := by
  unfold replF; rw [sat_im]
  refine imp_congr (forall_congr' fun x => ?_) ?_
  · rw [sat_im, sat_ex]; refine imp_congr Iff.rfl (exists_congr fun y => and_congr ?_ (forall_congr' fun y' => ?_))
    · rw [sat_q]; exact iff_of_eq (congrArg _ (funext fun | 0 => rfl | 1 => rfl | n+2 => rfl))
    · rw [sat_im, sat_q]; exact imp_congr (iff_of_eq (congrArg _ (funext fun | 0 => rfl | 1 => rfl | n+2 => rfl))) Iff.rfl
  · rw [sat_ex]; refine exists_congr fun c => forall_congr' fun x => ?_
    rw [sat_im, sat_ex]; refine imp_congr Iff.rfl (exists_congr fun y => and_congr Iff.rfl ?_)
    rw [sat_q]; exact iff_of_eq (congrArg _ (funext fun | 0 => rfl | 1 => rfl | n+2 => rfl))
/-- M is a model of ZF, also for formulas with k -/
noncomputable instance : ZF (Nt U) where
  ne := ⟨i emp⟩
  ext a b h := by
    refine Subtype.ext (ext fun x => ⟨fun q => ?_, fun q => ?_⟩)
    · exact (h ⟨x, Emb.tr a.2 q⟩).mp q
    · exact (h ⟨x, Emb.tr b.2 q⟩).mpr q
  found a x h := by
    obtain ⟨y, hy, k⟩ := ZF.found a.1 x.1 h
    exact ⟨⟨y, Emb.tr a.2 hy⟩, hy, fun z hz => k z.1 hz⟩
  pair a b := by
    have := trs (.ex' (.and (vm 1 0) (vm 2 0))) (by simp [Fm.ex', Fm.np, Tm.np]) (fun _ => (emp : U)) (fun u => by
      rw [sat_ex]; exact ZF.pair (u 0) (u 1)) (fun _ => a) (cons a fun _ => b)
    rw [sat_ex] at this; exact this
  union a := by
    have := trs (.ex' (.all (.all (.im (vm 1 0) (.im (vm 0 3) (vm 1 2)))))) (by simp [Fm.ex', Fm.im, Fm.np, Tm.np]) (fun _ => (emp : U)) (fun u => by
      simp only [sat_ex, Sat, sat_im]; exact ZF.union (u 0)) (fun _ => a) (fun _ => a)
    simp only [sat_ex, Sat, sat_im] at this; exact this
  power a := by
    have := trs (.ex' (.all (.im (.all (.im (vm 0 1) (vm 0 3))) (vm 0 1)))) (by simp [Fm.ex', Fm.im, Fm.np, Tm.np]) (fun _ => (emp : U)) (fun u => by
      simp only [sat_ex, Sat, sat_im]; exact ZF.power (u 0)) (fun _ => a) (fun _ => a)
    simp only [sat_ex, Sat, sat_im] at this; exact this
  inf := by
    have := trs (.ex' (.and (.ex' (.and (vm 0 1) (.all (.neg (vm 0 1))))) (.all (.im (vm 0 1) (.ex' (.and (vm 0 2)
      (.all (.eqv (vm 0 1) (.neg (.and (.neg (vm 0 2)) (.neg (ve 0 2)))))))))))) (by simp [Fm.eqv, Fm.ex', Fm.im, Fm.np, Tm.np]) (fun _ => (emp : U)) (fun u => by
      simp only [sat_ex, Sat, sat_im, sat_eqv, ← not_or, not_not]; exact ZF.inf (U := U)) (fun _ => i emp) (fun _ => i emp)
    simp only [sat_ex, Sat, sat_im, sat_eqv, ← not_or, not_not] at this; exact this
  sep f w v a := by
    have := trs (sepF f) (by simp [sepF, Fm.eqv, Fm.ex', Fm.im, Fm.np, Tm.np, Fm.q_np]) (fun _ => (emp : U)) (fun u => by
      rw [sat_sepF]; exact ZF.sep f _ _ _) (fun _ => a) (mg a w v)
    rw [sat_sepF] at this; simpa only [mg0, mgv, mgw] using this
  repl f w v a := by
    have := trs (replF f) (by simp [replF, Fm.eqv, Fm.ex', Fm.im, Fm.np, Tm.np, Fm.q_np]) (fun _ => (emp : U)) (fun u => by
      rw [sat_replF]; exact ZF.repl f _ _ _) (fun _ => a) (mg a w v)
    rw [sat_replF] at this; simpa only [mg0, mgv, mgw] using this
/-- elementarity for uniform definitions -/
theorem ue {P : ∀ (X : Type u) [ZF X], (ℕ → X) → Prop} (h : Uf P) (v : ℕ → U) : P U v ↔ P (Nt U) fun n => i (v n) := by
  obtain ⟨a, p, q⟩ := h
  rw [q U (fun _ => emp), q (Nt U) (fun _ => i emp)]; exact Emb.el a p _ _ _
theorem ut {t : ∀ (X : Type u) [ZF X], (ℕ → X) → X} (h : Ut t) (v : ℕ → U) : i (t U v) = t (Nt U) fun n => i (v n) := (ue h (cons (t U v) v)).mp rfl
end
end ZR
namespace ZR
universe u
/-! Part 4. Absoluteness for transitive classes. -/
section
variable {U : Type u} [ZF U] {C : U → Prop}
/-- a transitive class with the membership of U -/
class TC (C : U → Prop) (inst : ZF {x // C x}) : Prop where
  tr : ∀ {x y : U}, C x → y ε x → C y
  mem : ∀ x y : {x // C x}, x ε y ↔ x.1 ε y.1
variable [I : ZF {x // C x}] [T : TC C I]
include T
theorem tc_ext {a : {x // C x}} {b : U} (h : ∀ x : {x // C x}, x ε a ↔ x.1 ε b) (k : ∀ x, x ε b → C x) : a.1 = b := by
  refine ext fun x => ⟨fun q => ?_, fun q => ?_⟩
  · exact (h ⟨x, T.tr a.2 q⟩).mp ((T.mem _ _).mpr q)
  · exact (T.mem ⟨x, k x q⟩ a).mp ((h ⟨x, k x q⟩).mpr q)
theorem emp_v : (emp : {x // C x}).1 = emp := tc_ext (fun x => iff_of_false (nmem_emp _) (nmem_emp _)) fun x h => absurd h (nmem_emp x)
theorem pr_v (a b : {x // C x}) : (pr a b).1 = pr a.1 b.1 := tc_ext (fun x => by rw [mem_pr, mem_pr, Subtype.ext_iff, Subtype.ext_iff]) fun x h => by
  rcases mem_pr.mp h with rfl | rfl; exacts [a.2, b.2]
theorem op_v (a b : {x // C x}) : (op a b).1 = op a.1 b.1 := by simp only [op, sg, pr_v]
theorem su_v (a : {x // C x}) : (su a).1 = su a.1 := tc_ext (fun x => by rw [mem_su, mem_su, T.mem, Subtype.ext_iff]) fun x h => by
  rcases mem_su.mp h with h | rfl; exacts [T.tr a.2 h, a.2]
theorem sb_v {a b : {x // C x}} : sb a b ↔ sb a.1 b.1 :=
  ⟨fun h x q => (T.mem _ _).mp (h ⟨x, T.tr a.2 q⟩ ((T.mem _ _).mpr q)), fun h x q => (T.mem _ _).mpr (h _ ((T.mem _ _).mp q))⟩
theorem trn_v {a : {x // C x}} : trn a ↔ trn a.1 :=
  ⟨fun h x q => sb_v.mp (h ⟨x, T.tr a.2 q⟩ ((T.mem _ _).mpr q)), fun h x q => sb_v.mpr (h _ ((T.mem _ _).mp q))⟩
theorem On_v {a : {x // C x}} : On a ↔ On a.1 := and_congr trn_v
  ⟨fun h x q => trn_v.mp (h ⟨x, T.tr a.2 q⟩ ((T.mem _ _).mpr q)), fun h x q => trn_v.mpr (h _ ((T.mem _ _).mp q))⟩
theorem om_v : (om : {x // C x}).1 = om := by
  refine sb_ext ?_ ?_
  · intro x
    refine ep_ind (P := fun x => x ε (om : {x // C x}).1 → x ε om) (by dfn) (fun x ih hx => ?_) x
    have h : (⟨x, T.tr (om : {x // C x}).2 hx⟩ : {x // C x}) ε om := (T.mem _ _).mpr hx
    rcases om_cases h with e | ⟨m, hm, e⟩
    · have := congrArg Subtype.val e; rw [emp_v] at this; rw [show x = emp from this]; exact zero_om
    · have := congrArg Subtype.val e; rw [su_v] at this; rw [show x = su m.1 from this]
      exact su_om (ih m.1 (by rw [show x = su m.1 from this]; simp) ((T.mem _ _).mp hm))
  · intro x hx
    refine mem_om.mp hx _ ⟨?_, fun y hy => ?_⟩
    · rw [← emp_v (C := C)]; exact (T.mem _ _).mp zero_om
    · have : su (⟨y, T.tr (om : {x // C x}).2 hy⟩ : {x // C x}) ε om := su_om ((T.mem _ _).mpr hy)
      rw [T.mem, su_v] at this; exact this
end
/-- the value of a term when j is read as the identity -/
def Tm.evp {X : Type u} (w v : ℕ → X) : Tm → X | .v n => v n | .p n => w n | .a t => t.evp w v
section
variable {U : Type u} [ZF U] {C : U → Prop}
/-- truth in C, as a formula of U; j is read as the identity -/
def RC (C : U → Prop) : Fm → (ℕ → U) → (ℕ → U) → Prop
  | .mem s t, w, v => s.evp w v ε t.evp w v | .eq s t, w, v => s.evp w v = t.evp w v
  | .neg f, w, v => ¬ RC C f w v | .and f g, w, v => RC C f w v ∧ RC C g w v | .all f, w, v => ∀ x, C x → RC C f w (cons x v)
end
section
variable {U : Type u} [ZF U] {C : U → Prop}
theorem RC_D (hC : D1 C) (w : ℕ → U) : ∀ a, Df true fun v => RC C a w v := by
  have tm : ∀ t : Tm, Dt true fun v => t.evp w v := by
    intro t; induction t with
    | v n => exact Dt.var n
    | p n => exact Dt.const _
    | a t ih => exact ih
  intro a; induction a with
  | mem s t => exact Df.mem (tm s) (tm t)
  | eq s t => exact Df.eq (tm s) (tm t)
  | neg a ih => exact ih.neg
  | and a b h k => exact h.and k
  | all a ih =>
    refine Df.all (P := fun x v => C x → RC C a w (cons x v)) (Df.imp (hC.ren fun _ => 0) (ih.congr fun v => ?_))
    exact iff_of_eq (congrArg _ (funext fun n => by cases n <;> rfl))
theorem Tm.evp_pure {C : U → Prop} [LS {x // C x}] (w v : ℕ → {x // C x}) : ∀ t : Tm, t.pure → (t.ev w v).1 = t.evp (fun n => (w n).1) (fun n => (v n).1) | .v _, _ => rfl
theorem RC_pure [I : ZF {x // C x}] [T : TC C I] (w : ℕ → {x // C x}) : ∀ a : Fm, a.pure → ∀ v, Sat w a v ↔ RC C a (fun n => (w n).1) (fun n => (v n).1)
  | .mem s t, h, v => by simp only [Sat, RC]; rw [T.mem, Tm.evp_pure w v s h.1, Tm.evp_pure w v t h.2]
  | .eq s t, h, v => by simp only [Sat, RC]; rw [Subtype.ext_iff, Tm.evp_pure w v s h.1, Tm.evp_pure w v t h.2]
  | .neg a, h, v => not_congr (RC_pure w a h v)
  | .and a b, h, v => and_congr (RC_pure w a h.1 v) (RC_pure w b h.2 v)
  | .all a, h, v => by
    have e : ∀ x : {x // C x}, (fun n => (cons x v n).1) = cons x.1 (fun n => (v n).1) := fun x => by funext n; cases n <;> rfl
    exact ⟨fun H x hx => by have := (RC_pure w a h _).mp (H ⟨x, hx⟩); rwa [e] at this, fun H x => (RC_pure w a h _).mpr (by rw [e]; exact H _ x.2)⟩
theorem rk_v [I : ZF {x // C x}] [T : TC C I] (hC : D1 C) (x : {x // C x}) : (rk x).1 = rk x.1 := by
  obtain ⟨a, w, p, q⟩ := (Dt.rk' : Dt false fun v : ℕ → {x // C x} => rk (v 0))
  have key : ∀ x y : {x // C x}, y = rk x ↔ RC C a (fun n => (w n).1) (cons y.1 fun _ => x.1) := fun x y => by
    refine (q (cons y fun _ => x)).trans ((RC_pure w a (p rfl) _).trans (iff_of_eq (congrArg _ (funext fun n => by cases n <;> rfl))))
  have d := RC_D hC (fun n => (w n).1) a
  have main : ∀ x : U, C x → ∃ y, RC C a (fun n => (w n).1) (cons y fun _ => x) ∧ C y ∧ y = rk x := by
    refine ep_ind (P := fun x => C x → ∃ y, RC C a (fun n => (w n).1) (cons y fun _ => x) ∧ C y ∧ y = rk x) ?_ fun x ih hx => ?_
    · refine Df.imp hC (Df.ex (P := fun y v => RC C a (fun n => (w n).1) (cons y fun _ => v 0) ∧ C y ∧ y = rk (v 0)) (Df.and ?_ (Df.and (hC.ren fun _ => 0) (by dfn))))
      exact (d.ren fun n => if n = 0 then 0 else 1).congr fun v => iff_of_eq (congrArg _ (funext fun n => by cases n <;> rfl))
    · refine ⟨_, (key ⟨x, hx⟩ _).mp rfl, (rk (⟨x, hx⟩ : {x // C x})).2, ?_⟩
      have ih' : ∀ t : {x // C x}, t.1 ε x → (rk t).1 = rk t.1 := fun t ht => by
        obtain ⟨y, h1, h2, h3⟩ := ih t.1 ht t.2
        rw [← (key t ⟨y, h2⟩).mpr h1]; exact h3
      refine tc_ext (fun z => ?_) fun z hz => ?_
      · rw [mem_rk, mem_rk]; constructor
        · rintro ⟨t, ht, h⟩; have ht := (T.mem _ _).mp ht; exact ⟨t.1, ht, by rwa [T.mem, su_v, ih' t ht] at h⟩
        · rintro ⟨t, ht, h⟩; exact ⟨⟨t, T.tr hx ht⟩, (T.mem _ _).mpr ht, by rw [T.mem, su_v, ih' ⟨t, _⟩ ht]; exact h⟩
      · obtain ⟨t, ht, h⟩ := mem_rk.mp hz
        rw [← ih' ⟨t, T.tr hx ht⟩ ht, ← su_v] at h; exact T.tr (su (rk (⟨t, T.tr hx ht⟩ : {x // C x}))).2 h
  obtain ⟨y, h1, h2, h3⟩ := main x.1 x.2
  rw [← (key x ⟨y, h2⟩).mpr h1]; exact h3
end

/-! Part 5. The step from Mₙ, computed in M, to Mₙ₊₁. -/
section
variable {U : Type u} [ZF U] [Emb U]
noncomputable instance : ZF {x : U // M x} := inferInstanceAs (ZF (Nt U))
instance : TC (M (U := U)) inferInstance := ⟨Emb.tr, fun _ _ => Iff.rfl⟩
theorem N_emp : (emp : Nt U).1 = emp := emp_v (C := M (U := U))
theorem N_su (a : Nt U) : (su a).1 = su a.1 := su_v (C := M (U := U)) a
theorem N_op (a b : Nt U) : (op a b).1 = op a.1 b.1 := op_v (C := M (U := U)) a b
theorem N_om : (om : Nt U).1 = om := om_v (C := M (U := U))
theorem N_sb {a b : Nt U} : sb a b ↔ sb a.1 b.1 := sb_v (C := M (U := U))
theorem N_On {a : Nt U} : On a ↔ On a.1 := On_v (C := M (U := U))
theorem jmem {x y : U} : x ε y ↔ j x ε j y := ue (P := fun X _ v => v 0 ε v 1) (by ufn) (cons x fun _ => y)
theorem jeq {x y : U} : x = y ↔ j x = j y := (ue (P := fun X _ v => v 0 = v 1) (by ufn) (cons x fun _ => y)).trans Subtype.ext_iff
theorem jOn {x : U} : On x ↔ On (j x) := (ue (P := fun X _ v => On (v 0)) (by ufn) (fun _ => x)).trans N_On
theorem jsb {x y : U} : sb x y ↔ sb (j x) (j y) := (ue (P := fun X _ v => sb (v 0) (v 1)) (by ufn) (cons x fun _ => y)).trans N_sb
theorem jemp : j (emp : U) = emp := (congrArg Subtype.val (ut (t := fun X _ _ => emp) (by ufn) fun _ => (emp : U))).trans N_emp
theorem jsu (x : U) : j (su x) = su (j x) := (congrArg Subtype.val (ut (t := fun X _ v => su (v 0)) (by ufn) fun _ => x)).trans (N_su _)
theorem jnat {n : U} (h : n ε om) : j n = n := om_ind (P := fun n => j n = n) (by dfn) jemp (fun n _ e => by rw [jsu, e]) n h
theorem ij (x : U) : (j (i x) : Nt U) = i (j x) := (ut (t := fun X _ v => j (v 0)) (by ufn) fun _ => x).symm
/-- an ordinal is not above its image -/
theorem jge {a : U} (h : On a) : ¬ j a ε a := by
  refine ep_ind (P := fun a => On a → ¬ j a ε a) (by dfn) (fun a ih h q => ?_) a h
  exact ih _ q (h.mem q) (jmem.mp q)
theorem On_M {a : U} (h : On a) : M a := by
  rcases h.tri (jOn.mp h) with q | q | q
  · exact Emb.tr (Emb.jm a) q
  · rw [q]; exact Emb.jm a
  · exact absurd q (jge h)
end
section
variable {X : Type u} [ZF X]
/-- the sets of rank below a are covered by a set -/
theorem Vex : ∀ a : X, ∃ b, ∀ z, rk z ε a → z ε b := by
  refine ep_ind (P := fun a => ∃ b, ∀ z, rk z ε a → z ε b) (by dfn) fun a ih => ?_
  have m : ∀ c, c ε a → ∀ z, z ε mk (fun z => rk z ε c) ↔ rk z ε c := fun c hc z => by
    obtain ⟨b, hb⟩ := ih c hc; exact mem_mk (isS_sub b hb (by dfn))
  refine ⟨un (mk fun y => ∃ c, c ε a ∧ y = pw (mk fun z => rk z ε c)), fun z hz => ?_⟩
  rw [mem_im (F := fun c => pw (mk fun z => rk z ε c)) (by dfn)]
  exact ⟨_, hz, mem_pw.mpr fun t ht => (m _ hz t).mpr (rk_lt ht)⟩
end
section
variable {U : Type u} [ZF U] [Emb U]
/-- every element of M is an element of some j(y) -/
theorem cof {x : U} (h : M x) : ∃ y, x ε j y := by
  let x' : Nt U := ⟨x, h⟩
  have o : On (rk x').1 := N_On.mp (On_rk x')
  have lt : (rk x').1 ε j (su (rk x').1) := by
    rw [jsu]; rcases o.tri (jOn.mp o) with q | q | q
    · simp [q]
    · rw [mem_su]; exact .inr q
    · exact absurd q (jge o)
  obtain ⟨b, hb⟩ := Vex (su (rk x').1)
  have := (ue (P := fun X _ v => ∀ z, rk z ε v 0 → z ε v 1) (by ufn) (cons (su (rk x').1) fun _ => b)).mp hb
  exact ⟨b, this x' lt⟩
theorem M_D : D1 (M (U := U)) := (show Df true fun v : ℕ → U => ∃ y, v 0 ε j y by dfn).congr fun v => ⟨cof, fun ⟨y, h⟩ => Emb.tr (Emb.jm y) h⟩
theorem N_rk (a : Nt U) : (rk a).1 = rk a.1 := rk_v (C := M (U := U)) M_D a
theorem i_nat {n : U} (h : n ε om) : i n = (⟨n, On_M (om_On h)⟩ : Nt U) := Subtype.ext (jnat h)
theorem N_nat {n : Nt U} : n ε om ↔ n.1 ε om := by rw [mem_N, N_om]
theorem i_ji (n y : U) : i (ji n y) = ji (i n) (i y) := ut (t := fun X _ v => ji (v 0) (v 1)) (by ufn) (cons n fun _ => y)
theorem ji_mono {n : U} (hn : n ε om) : ∀ x y : U, sb x y → sb (ji n x) (ji n y) := by
  refine om_ind (P := fun n => ∀ x y : U, sb x y → sb (ji n x) (ji n y)) (Uf.df (P := fun X _ v => ∀ x y, sb x y → sb (ji (v 0) x) (ji (v 0) y)) (by ufn) U) ?_ ?_ n hn
  · intro x y h; rwa [ji_zero, ji_zero]
  · intro n hn ih x y h; rw [ji_su hn, ji_su hn]; exact jsb.mp (ih x y h)
/-- Mₙ computed in M is Mₙ₊₁ -/
theorem Mn_N {n : U} (hn : n ε om) (x : Nt U) : Mn (i n) x ↔ Mn (su n) x.1 := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨y, hy⟩ := cof z.2
    have s1 : sb z.1 (j (un y)) := by
      have := (ue (P := fun X _ v => ∀ z, z ε v 0 → sb z (v 1)) (by ufn) (cons y fun _ => un y)).mp (fun z hz x hx => mem_un.mpr ⟨z, hz, hx⟩)
      exact N_sb.mp (this z hy)
    have s2 := (ue (P := fun X _ v => ∀ x y, sb x y → sb (ji (v 0) x) (ji (v 0) y)) (by ufn) (fun _ => n)).mp (ji_mono hn) z (i (un y)) (N_sb.mpr s1) x hz
    rw [← i_ji] at s2
    exact ⟨un y, by rw [ji_su hn]; exact s2⟩
  · rintro ⟨y, hy⟩
    rw [ji_su hn] at hy
    exact ⟨i y, by rw [← i_ji]; exact hy⟩
theorem Mn_zero (x : U) : Mn emp x := ⟨sg x, by rw [ji_zero]; simp⟩
theorem W_N (x : Nt U) : Wc' x ↔ Wc' x.1 := by
  constructor
  · intro h n hn
    rcases om_cases hn with rfl | ⟨m, hm, rfl⟩
    · exact Mn_zero _
    · exact (Mn_N hm x).mp (h _ (by rw [N_nat]; show j m ε om; rwa [jnat hm]))
  · intro h n hn
    have hn' := N_nat.mp hn
    have := (Mn_N hn' x).mpr (h _ (su_om hn'))
    rwa [i_nat hn'] at this
theorem W_M {x : U} (h : Wc' x) : M x := by
  obtain ⟨y, hy⟩ := h (su emp) (su_om zero_om)
  rw [ji_su zero_om, ji_zero] at hy; exact Emb.tr (Emb.jm y) hy
theorem W_j {x : U} (h : Wc' x) : Wc' (j x) := (W_N (i x)).mp ((ue (P := fun X _ v => Wc' (v 0)) (by ufn) fun _ => x).mp h)
/-- a uniformly defined class whose members lie in the same class of M is contained in W -/
theorem into {R : ∀ (X : Type u) [ZF X], (ℕ → X) → X → Prop} (hR : Uf fun X _ v => R X (fun n => v (n+1)) (v 0))
    (h : ∀ u x, R U u x → ∃ (u' : ℕ → Nt U) (q : M x), R (Nt U) u' ⟨x, q⟩) (u : ℕ → U) (x : U) (r : R U u x) : Wc' x := by
  have d : Uf fun X _ v => ∀ u : ℕ → X, R X (fun n => u (n+1)) (u 0) → Mn (v 0) (u 0) :=
    Uf.allv (P := fun X _ n u => R X (fun n => u (n+1)) (u 0) → Mn n (u 0))
      (Uf.imp ((hR.ren (· + 1)).congr fun _ _ _ => Iff.rfl) (Uf.s2 Uf.Mn' (Ut.var 0) (Ut.var 1)))
  have key : ∀ n, n ε (om : U) → ∀ u : ℕ → U, R U (fun n => u (n+1)) (u 0) → Mn n (u 0) := by
    refine om_ind (d.df U) (fun u _ => Mn_zero _) fun n hn ih u hu => ?_
    obtain ⟨u', q, r⟩ := h _ _ hu
    exact (Mn_N hn ⟨u 0, q⟩).mp ((ue d fun _ => n).mp ih (cons ⟨u 0, q⟩ u') r)
  exact fun n hn => key n hn (cons x u) r
end
end ZR
namespace ZR
universe u
/-! Part 6. W is a model of ZF. -/
theorem RC_U (f : Fm) : ∀ p q : ℕ → ℕ, Uf fun X _ v => RC (U := X) Wc' f (fun n => v (p n)) (fun n => v (q n)) := by
  have tm : ∀ (t : Tm) (p q : ℕ → ℕ), Ut fun X _ v => t.evp (fun n => v (p n)) (fun n => v (q n)) := by
    intro t p q; induction t with
    | v n => exact Ut.var _
    | p n => exact Ut.var _
    | a t ih => exact ih
  induction f with
  | mem s t => intro p q; exact Uf.mem (tm s p q) (tm t p q)
  | eq s t => intro p q; exact Uf.eq (tm s p q) (tm t p q)
  | neg a ih => intro p q; exact (ih p q).neg
  | and a b h k => intro p q; exact (h p q).and (k p q)
  | all a ih =>
    intro p q
    refine Uf.all (P := fun X _ x v => Wc' x → RC Wc' a (fun n => v (p n)) (cons x fun n => v (q n))) (Uf.imp (by ufn) ?_)
    refine (ih (fun n => p n + 1) (lift q)).congr fun X _ v => iff_of_eq (congrArg _ (funext fun n => by cases n <;> rfl))
open Classical in
/-- x, if x is in W, and ∅ otherwise -/
noncomputable def cut {X : Type u} [ZF X] (x : X) : X := if Wc' x then x else emp
theorem cut_W {X : Type u} [ZF X] {x : X} (h : Wc' x) : cut x = x := if_pos h
theorem Ut.cut' : Ut fun X _ v => cut (v 0) :=
  (show Uf fun X _ v => (Wc' (v 1) ∧ v 0 = v 1) ∨ (¬ Wc' (v 1) ∧ v 0 = emp) by ufn).congr fun X _ v => by
    unfold cut; by_cases h : Wc' (v 1) <;> simp [h]
macro_rules | `(tactic| ustep) => `(tactic| with_reducible apply Ut.s1 Ut.cut')
section
variable {U : Type u} [ZF U] [Emb U]
theorem W_On {x : U} (h : On x) : Wc' x :=
  into (R := fun X _ _ x => On x) (by ufn) (fun u x h => ⟨fun _ => emp, On_M h, N_On.mpr h⟩) (fun _ => emp) x h
theorem W_tr {x y : U} (h : Wc' x) (k : y ε x) : Wc' y :=
  into (R := fun X _ _ y => ∃ x, Wc' x ∧ y ε x) (by ufn) (fun u y ⟨x, h, k⟩ => ⟨fun _ => emp, Emb.tr (W_M h) k, ⟨x, W_M h⟩, (W_N _).mpr h, k⟩) (fun _ => emp) y ⟨x, h, k⟩
theorem N_eq {a b : Nt U} : a = b ↔ a.1 = b.1 := Subtype.ext_iff
theorem N_ext {a : Nt U} {b : U} (h : ∀ x : Nt U, x ε a ↔ x.1 ε b) (k : ∀ x, x ε b → M x) : a.1 = b := tc_ext (C := M (U := U)) h k
theorem W_rk {a x : U} (ha : On a) (h : ∀ z, z ε x ↔ Wc' z ∧ rk z ε a) : Wc' x := by
  refine into (R := fun X _ _ x => ∃ a, On a ∧ ∀ z, z ε x ↔ Wc' z ∧ rk z ε a) (by ufn) (fun u x ⟨a, ha, h⟩ => ?_) (fun _ => emp) x ⟨a, ha, h⟩
  let a' : Nt U := ⟨a, On_M ha⟩
  obtain ⟨b, hb⟩ := Vex a'
  have S : isS fun z : Nt U => Wc' z ∧ rk z ε a' := isS_sub b (fun z h => hb z h.2)
    ((Uf.df (P := fun X _ v => Wc' (v 0) ∧ rk (v 0) ε v 1) (by ufn) (Nt U)).sub (fun | 0 => fun v => v 0 | _ => fun _ => a') fun | 0 => Dt.var 0 | _+1 => Dt.const _)
  have e : (mk fun z : Nt U => Wc' z ∧ rk z ε a').1 = x := by
    refine N_ext (fun z => ?_) fun z hz => W_M ((h z).mp hz).1
    rw [mem_mk S, h, W_N, mem_N, N_rk]
  obtain ⟨y, hy⟩ : ∃ y : Nt U, y.1 = x := ⟨_, e⟩
  exact ⟨fun _ => emp, hy ▸ y.2, a', N_On.mpr ha, fun z => by
    rw [W_N]; show z.1 ε x ↔ Wc' z.1 ∧ (rk z).1 ε a; rw [N_rk]; exact h z.1⟩
/-- every set of members of W is covered by a member of W -/
theorem W_cov (A : U) : ∃ b, Wc' b ∧ ∀ z, z ε A → Wc' z → z ε b := by
  obtain ⟨b, hb⟩ := Vex (rk A)
  have S : isS fun z : U => Wc' z ∧ rk z ε rk A := isS_sub b (fun z h => hb z h.2)
    ((Uf.df (P := fun X _ v => Wc' (v 0) ∧ rk (v 0) ε rk (v 1)) (by ufn) U).sub (fun | 0 => fun v => v 0 | _ => fun _ => A) fun | 0 => Dt.var 0 | _+1 => Dt.const _)
  exact ⟨_, W_rk (On_rk A) (fun z => mem_mk S), fun z hz h => (mem_mk S).mpr ⟨h, rk_lt hz⟩⟩
theorem RC_N (f : Fm) (w v : ℕ → Nt U) : RC Wc' f w v ↔ RC Wc' f (fun n => (w n).1) (fun n => (v n).1) := by
  have tm : ∀ (t : Tm) (v : ℕ → Nt U), (t.evp w v).1 = t.evp (fun n => (w n).1) (fun n => (v n).1) := by
    intro t v; induction t with | v n => rfl | p n => rfl | a t ih => exact ih
  induction f generalizing v with
  | mem s t => simp only [RC]; rw [mem_N, tm, tm]
  | eq s t => simp only [RC]; rw [N_eq, tm, tm]
  | neg a ih => exact not_congr (ih v)
  | and a b h k => exact and_congr (h v) (k v)
  | all a ih =>
    have e : ∀ x : Nt U, (fun n => (cons x v n).1) = cons x.1 (fun n => (v n).1) := fun x => by funext n; cases n <;> rfl
    exact ⟨fun H x hx => (iff_of_eq (congrArg _ (e ⟨x, W_M hx⟩))).mp ((ih _).mp (H ⟨x, W_M hx⟩ ((W_N _).mpr hx))),
      fun H x hx => (ih _).mpr ((iff_of_eq (congrArg _ (e x))).mpr (H _ ((W_N _).mp hx)))⟩
theorem cut_in (x : U) : Wc' (cut x) := by
  unfold cut; split
  · assumption
  · exact W_On On.emp
/-- a set separated from a member of W by a formula about W is in W -/
theorem W_sep (f : Fm) (u : ℕ → U) (hu : ∀ n, Wc' (u n)) {x : U}
    (h : ∀ z, z ε x ↔ z ε u 0 ∧ RC Wc' f (fun n => u (2*n+2)) (cons z fun n => u (2*n+1))) : Wc' x := by
  have hc : (fun n => cut (u n)) = u := funext fun n => cut_W (hu n)
  refine into (R := fun X _ u x => ∀ z, z ε x ↔ z ε cut (u 0) ∧ RC Wc' f (fun n => cut (u (2*n+2))) (cons z fun n => cut (u (2*n+1)))) ?_ (fun u x h => ?_) u x
    (by simpa only [cut_W (hu _)] using h)
  · refine Uf.all (P := fun X _ z v => z ε v 0 ↔ z ε cut (v 1) ∧ RC Wc' f (fun n => cut (v (2*n+2+1))) (cons z fun n => cut (v (2*n+1+1)))) (Uf.iff (by ufn) (Uf.and (by ufn) ?_))
    refine ((RC_U f (fun n => 2*n+2+1) (fun | 0 => 0 | n+1 => 2*n+1+1)).sub (fun | 0 => fun X _ v => v 0 | n+1 => fun X _ v => cut (v (n+2))) fun n => ?_).congr fun X _ v => ?_
    · match n with | 0 => exact Ut.var 0 | n+1 => exact Ut.s1 Ut.cut' (Ut.var _)
    · exact iff_of_eq (congrArg₂ (RC Wc' f) (funext fun n => rfl) (funext fun | 0 => rfl | n+1 => rfl))
  · let u' : ℕ → Nt U := fun n => ⟨cut (u n), W_M (cut_in _)⟩
    have cu : ∀ n, cut (u' n) = u' n := fun n => cut_W ((W_N _).mpr (cut_in _))
    have d : D1 fun z : Nt U => RC Wc' f (fun n => u' (2*n+2)) (cons z fun n => u' (2*n+1)) := by
      refine ((RC_D (Uf.Wc'.df (Nt U)) (fun n => u' (2*n+2)) f).sub (fun | 0 => fun v => v 0 | n+1 => fun _ => u' (2*n+1)) fun n => ?_).congr fun v => ?_
      · match n with | 0 => exact Dt.var 0 | n+1 => exact Dt.const _
      · exact iff_of_eq (congrArg _ (funext fun n => by cases n <;> rfl))
    have tr : ∀ z : Nt U, RC Wc' f (fun n => u' (2*n+2)) (cons z fun n => u' (2*n+1)) ↔ RC Wc' f (fun n => cut (u (2*n+2))) (cons z.1 fun n => cut (u (2*n+1))) := fun z => by
      rw [RC_N]; exact iff_of_eq (congrArg _ (funext fun n => by cases n <;> rfl))
    have e : (mk fun z : Nt U => z ε u' 0 ∧ RC Wc' f (fun n => u' (2*n+2)) (cons z fun n => u' (2*n+1))).1 = x := by
      refine N_ext (fun z => ?_) fun z hz => Emb.tr (u' 0).2 ((h z).mp hz).1
      rw [mem_sep d, h, tr]; exact Iff.rfl
    obtain ⟨y, hy⟩ : ∃ y : Nt U, y.1 = x := ⟨_, e⟩
    refine ⟨u', hy ▸ y.2, fun z => ?_⟩
    simp only [cu]; rw [tr]; exact h z.1
end
/-- the class W as a structure; j is read as the identity -/
def Wt (U : Type u) [ZF U] : Type u := {x : U // Wc' x}
section
variable {U : Type u} [ZF U]
instance : LS (Wt U) := ⟨fun x y => x.1 ε y.1, id⟩
theorem W_eq {x y : Wt U} : x = y ↔ x.1 = y.1 := Subtype.ext_iff
theorem mem_W {x y : Wt U} : x ε y ↔ x.1 ε y.1 := Iff.rfl
theorem sat_W (w : ℕ → Wt U) : ∀ (f : Fm) (v : ℕ → Wt U), Sat w f v ↔ RC Wc' f (fun n => (w n).1) (fun n => (v n).1) := by
  have tm : ∀ (t : Tm) (v : ℕ → Wt U), (t.ev w v).1 = t.evp (fun n => (w n).1) (fun n => (v n).1) := by
    intro t v; induction t with | v n => rfl | p n => rfl | a t ih => exact ih
  intro f; induction f with
  | mem s t => intro v; simp only [Sat, RC]; rw [mem_W, tm, tm]
  | eq s t => intro v; simp only [Sat, RC]; rw [W_eq, tm, tm]
  | neg a ih => intro v; exact not_congr (ih v)
  | and a b h k => intro v; exact and_congr (h v) (k v)
  | all a ih =>
    intro v
    have e : ∀ x : Wt U, (fun n => (cons x v n).1) = cons x.1 (fun n => (v n).1) := fun x => by funext n; cases n <;> rfl
    exact ⟨fun H x hx => (iff_of_eq (congrArg _ (e ⟨x, hx⟩))).mp ((ih _).mp (H ⟨x, hx⟩)), fun H x => (ih _).mpr ((iff_of_eq (congrArg _ (e x))).mpr (H _ x.2))⟩
variable [Emb U]
/-- **W is a model of ZF.** -/
noncomputable instance : ZF (Wt U) where
  ne := ⟨⟨emp, W_On On.emp⟩⟩
  ext a b h := by
    refine Subtype.ext (ext fun x => ⟨fun q => ?_, fun q => ?_⟩)
    · exact (h ⟨x, W_tr a.2 q⟩).mp q
    · exact (h ⟨x, W_tr b.2 q⟩).mpr q
  found a x h := by
    obtain ⟨y, hy, k⟩ := ZF.found a.1 x.1 h
    exact ⟨⟨y, W_tr a.2 hy⟩, hy, fun z hz => k z.1 hz⟩
  pair a b := by
    obtain ⟨c, hc, h⟩ := W_cov (pr a.1 b.1)
    exact ⟨⟨c, hc⟩, h _ (by simp) a.2, h _ (by simp) b.2⟩
  union a := by
    obtain ⟨c, hc, h⟩ := W_cov (un a.1)
    exact ⟨⟨c, hc⟩, fun x y p q => h _ (mem_un.mpr ⟨y.1, q, p⟩) x.2⟩
  power a := by
    obtain ⟨c, hc, h⟩ := W_cov (pw a.1)
    exact ⟨⟨c, hc⟩, fun x p => h _ (mem_pw.mpr fun y hy => p ⟨y, W_tr x.2 hy⟩ hy) x.2⟩
  inf := ⟨⟨om, W_On On_om⟩, ⟨⟨emp, W_On On.emp⟩, zero_om, fun x h => nmem_emp _ h⟩, fun x h =>
    ⟨⟨su x.1, W_On (om_On (su_om h))⟩, su_om h, fun z => by rw [mem_W]; exact mem_su.trans (or_congr Iff.rfl Subtype.ext_iff.symm)⟩⟩
  sep f w v a := by
    have d := RC_D (Uf.Wc'.df U) (fun n => (w n).1) f
    have d1 : D1 fun z : U => RC Wc' f (fun n => (w n).1) (cons z fun n => (v n).1) := by
      refine (d.sub (fun | 0 => fun v => v 0 | n+1 => fun _ => (v n).1) fun n => ?_).congr fun v => iff_of_eq (congrArg _ (funext fun n => by cases n <;> rfl))
      match n with | 0 => exact Dt.var 0 | n+1 => exact Dt.const _
    have hx := W_sep f (fun n => (mg a w v n).1) (fun n => (mg a w v n).2) (x := mk fun z => z ε a.1 ∧ RC Wc' f (fun n => (w n).1) (cons z fun n => (v n).1))
      (fun z => by rw [mem_sep d1]; simp only [mg0, mgv, mgw])
    refine ⟨⟨_, hx⟩, fun x => ?_⟩
    rw [mem_W, sat_W]; refine (mem_sep d1).trans (and_congr Iff.rfl (iff_of_eq (congrArg _ (funext fun n => by cases n <;> rfl))))
  repl f w v a h := by
    have d := RC_D (Uf.Wc'.df U) (fun n => (w n).1) f
    have d2 : D2 fun y x : U => (Wc' x → Wc' y ∧ RC Wc' f (fun n => (w n).1) (cons y (cons x fun n => (v n).1))) ∧ (¬ Wc' x → y = emp) := by
      refine Df.and (Df.imp ((Uf.Wc'.df U).ren fun _ => 1) (Df.and ((Uf.Wc'.df U).ren fun _ => 0) ?_)) (Df.imp ((Uf.Wc'.df U).ren fun _ => 1).neg (by dfn))
      refine (d.sub (fun | 0 => fun v => v 0 | 1 => fun v => v 1 | n+2 => fun _ => (v n).1) fun n => ?_).congr fun v => iff_of_eq (congrArg _ (funext fun | 0 => rfl | 1 => rfl | n+2 => rfl))
      match n with | 0 => exact Dt.var 0 | 1 => exact Dt.var 1 | n+2 => exact Dt.const _
    have e : ∀ x y : Wt U, Sat w f (cons y (cons x v)) ↔ RC Wc' f (fun n => (w n).1) (cons y.1 (cons x.1 fun n => (v n).1)) := fun x y => by
      rw [sat_W]; exact iff_of_eq (congrArg _ (funext fun | 0 => rfl | 1 => rfl | n+2 => rfl))
    have S := isS_rep a.1 d2 fun x hx => by
      have hW := W_tr a.2 hx
      obtain ⟨y, hy, uq⟩ := h ⟨x, hW⟩ hx
      exact ⟨y.1, ⟨fun _ => ⟨y.2, (e _ _).mp hy⟩, fun q => absurd hW q⟩, fun z hz => congrArg Subtype.val (uq ⟨z, (hz.1 hW).1⟩ ((e _ _).mpr (hz.1 hW).2))⟩
    obtain ⟨B, hB⟩ := S
    obtain ⟨c, hc, k⟩ := W_cov B
    refine ⟨⟨c, hc⟩, fun x hx => ?_⟩
    obtain ⟨y, hy, _⟩ := h x hx
    exact ⟨y, k _ ((hB _).mpr ⟨x.1, hx, fun _ => ⟨y.2, (e _ _).mp hy⟩, fun q => absurd x.2 q⟩) y.2, hy⟩
/-- j restricted to W -/
def eW (x : Wt U) : Wt U := ⟨j x.1, W_j x.2⟩
/-- **j maps W elementarily into itself.** -/
theorem eW_el (f : Fm) (hf : f.pure) (w v : ℕ → Wt U) : Sat w f v ↔ Sat w f fun n => eW (v n) := by
  rw [sat_pure w (fun n => eW (w n)) f hf fun n => eW (v n), sat_W, sat_W]
  have h := ue (RC_U f (fun n => 2*n) (fun n => 2*n+1)) (fun n => if n % 2 = 0 then (w (n/2)).1 else (v (n/2)).1)
  have a : ∀ n, (2*n) % 2 = 0 := by omega
  have b : ∀ n, ¬ (2*n+1) % 2 = 0 := by omega
  have c : ∀ n, 2*n/2 = n := by omega
  have d : ∀ n, (2*n+1)/2 = n := by omega
  simp only [a, b, c, d, if_true, if_false] at h
  rw [h, RC_N]; rfl
end
end ZR
namespace ZR
universe u
/-! Part 7. The critical sequence is a member of W. -/
section
variable {X : Type u} [ZF X]
/-- s is the sequence n ↦ jⁿ(k) -/
def IsSeq (k s : X) : Prop := ∀ p, p ε s ↔ ∃ n, n ε om ∧ p = op n (ji n k)
/-- x is the sequence with first term k and then the terms of t -/
def Pfx (k t x : X) : Prop := ∀ p, p ε x ↔ p = op emp k ∨ ∃ m y, op m y ε t ∧ p = op (su m) y
theorem Pfx_ex (k t : X) : ∃ x, Pfx k t x := by
  have S : isS fun p : X => ∃ m y, op m y ε t ∧ p = op (su m) y := by
    obtain ⟨b, hb⟩ := isS_im t (F := fun q => op (su (fst q)) (snd q)) (by dfn)
    exact isS_sub b (fun p ⟨m, y, h, e⟩ => (hb p).mpr ⟨_, h, by simp [e]⟩) (by dfn)
  exact ⟨uni (sg (op emp k)) (mk fun p => ∃ m y, op m y ε t ∧ p = op (su m) y), fun p => by rw [mem_uni, mem_sg, mem_mk S]⟩
end
theorem mem_sh {X : Type u} [ZF X] {t p : X} : p ε sh t ↔ ∃ n, n ε om ∧ p = op n (app t (su n)) :=
  mem_mk (isS_im om (F := fun n => op n (app t (su n))) (by dfn))
theorem Uf.IsSeq' : Uf fun X _ v => IsSeq (v 0) (v 1) := by unfold IsSeq; ufn
theorem Uf.Pfx' : Uf fun X _ v => Pfx (v 0) (v 1) (v 2) := by unfold Pfx; ufn
macro_rules | `(tactic| ustep) => `(tactic| with_reducible apply Uf.s2 Uf.IsSeq')
macro_rules | `(tactic| ustep) => `(tactic| with_reducible apply Uf.s3 Uf.Pfx')
section
variable {U : Type u} [ZF U] [Emb U]
theorem Mn_M {n x : U} (hn : n ε om) (h : Mn (su n) x) : M x := by
  obtain ⟨y, hy⟩ := h; rw [ji_su hn] at hy; exact Emb.tr (Emb.jm _) hy
theorem M_op {m y t : U} (h : op m y ε t) (ht : M t) : M m ∧ M y := by
  have h1 : M (pr m y) := Emb.tr (Emb.tr ht h) (by simp [op])
  exact ⟨Emb.tr h1 (by simp), Emb.tr h1 (by simp)⟩
theorem Mn_Pfx : ∀ n, n ε (om : U) → ∀ k t x : U, On k → Mn n t → Pfx k t x → Mn n x := by
  have d : Uf fun X _ v => ∀ k t x, On k → Mn (v 0) t → Pfx k t x → Mn (v 0) x := by ufn
  refine om_ind (d.df U) (fun _ _ _ _ _ _ => Mn_zero _) fun n hn ih k t x hk ht hx => ?_
  have Mt := Mn_M hn ht
  let k' : Nt U := ⟨k, On_M hk⟩
  let t' : Nt U := ⟨t, Mt⟩
  obtain ⟨x', hx'⟩ := Pfx_ex k' t'
  have e : x'.1 = x := by
    refine N_ext (fun z => ?_) fun z hz => ?_
    · rw [hx', hx]
      constructor
      · rintro (h | ⟨m, y, h, h'⟩)
        · left; rw [h, N_op, N_emp]
        · right; refine ⟨m.1, y.1, ?_, by rw [h', N_op, N_su]⟩
          have := mem_N.mp h; rwa [N_op] at this
      · rintro (h | ⟨m, y, h, h'⟩)
        · left; refine N_eq.mpr ?_; rw [h, N_op, N_emp]
        · right; obtain ⟨hm, hy⟩ := M_op h Mt
          obtain ⟨m, rfl⟩ : ∃ m' : Nt U, m'.1 = m := ⟨⟨m, hm⟩, rfl⟩
          obtain ⟨y, rfl⟩ : ∃ y' : Nt U, y'.1 = y := ⟨⟨y, hy⟩, rfl⟩
          exact ⟨m, y, by rw [mem_N, N_op]; exact h, by refine N_eq.mpr ?_; rw [h', N_op, N_su]⟩
    · rcases (hx z).mp hz with rfl | ⟨m, y, h, rfl⟩
      · have := (op (emp : Nt U) k').2; rwa [N_op, N_emp] at this
      · obtain ⟨hm, hy⟩ := M_op h Mt
        obtain ⟨m, rfl⟩ : ∃ m' : Nt U, m'.1 = m := ⟨⟨m, hm⟩, rfl⟩
        obtain ⟨y, rfl⟩ : ∃ y' : Nt U, y'.1 = y := ⟨⟨y, hy⟩, rfl⟩
        have := (op (su m) y).2; rwa [N_op, N_su] at this
  rw [← e]
  exact (Mn_N hn x').mp ((ue d fun _ => n).mp ih k' t' x' (N_On.mpr hk) ((Mn_N hn t').mpr ht) hx')
/-- the members of j(s) -/
theorem mem_js {k s : U} (h : IsSeq k s) (p : U) : p ε j s ↔ ∃ m, m ε om ∧ p = op m (ji (su m) k) := by
  have q := (ue Uf.IsSeq' (cons k fun _ => s)).mp h
  have ev : ∀ m, m ε (om : U) → (op (i m) (ji (i m) (i k)) : Nt U).1 = op m (ji (su m) k) := fun m hm => by
    rw [← i_ji, N_op, ji_su hm]; show op (j m) _ = _; rw [jnat hm]; rfl
  constructor
  · intro hp
    obtain ⟨n, hn, e⟩ := (q ⟨p, Emb.tr (Emb.jm s) hp⟩).mp hp
    have hn' := N_nat.mp hn
    refine ⟨n.1, hn', ?_⟩
    have e' := N_eq.mp e
    rw [← ev _ hn', i_nat hn']; exact e'
  · rintro ⟨m, hm, rfl⟩
    rw [← ev m hm]
    exact (q (op (i m) (ji (i m) (i k)))).mpr ⟨i m, N_nat.mpr (by show j m ε om; rwa [jnat hm]), rfl⟩
theorem seq_W {k s : U} (hk : On k) (hs : IsSeq k s) : Wc' s := by
  have d : Uf fun X _ v => ∀ k s, On k → IsSeq k s → Mn (v 0) s := by ufn
  refine fun n hn => om_ind (P := fun n => ∀ k s : U, On k → IsSeq k s → Mn n s) (d.df U) (fun _ _ _ _ => Mn_zero _) (fun n hn ih k s hk hs => ?_) n hn k s hk hs
  have h1 := (ue d fun _ => n).mp ih (i k) (i s) (N_On.mpr (jOn.mp hk)) ((ue Uf.IsSeq' (cons k fun _ => s)).mp hs)
  refine Mn_Pfx _ (su_om hn) k (j s) s hk ((Mn_N hn (i s)).mp h1) fun p => ?_
  rw [hs]; constructor
  · rintro ⟨m, hm, rfl⟩
    rcases om_cases hm with rfl | ⟨m, hm', rfl⟩
    · left; rw [ji_zero]
    · right; exact ⟨m, _, (mem_js hs _).mpr ⟨m, hm', rfl⟩, rfl⟩
  · rintro (rfl | ⟨m, y, h, rfl⟩)
    · exact ⟨emp, zero_om, by rw [ji_zero]⟩
    · obtain ⟨m', hm, e⟩ := (mem_js hs _).mp h
      obtain ⟨rfl, rfl⟩ := op_inj.mp e; exact ⟨su m, su_om hm, rfl⟩
theorem jrk (x : U) : j (rk x) = rk (j x) := (congrArg Subtype.val (ut (t := fun X _ v => rk (v 0)) (by ufn) fun _ => x)).trans (N_rk _)
theorem jfixed (h : ∀ a : U, On a → j a = a) (x : U) : j x = x := by
  have key : ∀ a : U, ∀ x, rk x = a → j x = x := by
    refine ep_ind (P := fun a => ∀ x, rk x = a → j x = x) (by dfn) fun a ih x e => ?_
    subst e
    have r : rk (j x) = rk x := by rw [← jrk]; exact h _ (On_rk x)
    refine ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩
    · have := ih _ (r ▸ rk_lt hy) y rfl
      rw [← this] at hy; exact jmem.mpr hy
    · rw [← ih _ (rk_lt hy) y rfl]; exact jmem.mp hy
  exact key _ x rfl
theorem jcrit : ∃ k : U, On k ∧ k ε j k := by
  by_contra H
  obtain ⟨x, hx⟩ := Emb.nontriv (U := U)
  refine hx (jfixed (fun a ha => ?_) x)
  rcases ha.tri (jOn.mp ha) with h | h | h
  · exact absurd ⟨a, ha, h⟩ H
  · exact h.symm
  · exact absurd h (jge ha)
theorem ji_inc {k : U} (hk : On k) (hj : k ε j k) : ∀ n, n ε om → On (ji n k) ∧ ji n k ε ji (su n) k := by
  refine om_ind (P := fun n => On (ji n k) ∧ ji n k ε ji (su n) k) ?_ ?_ fun n hn h => ?_
  · exact ((show Uf fun X _ v => On (ji (v 0) (v 1)) ∧ ji (v 0) (v 1) ε ji (su (v 0)) (v 1) by ufn).df U).sub
      (fun | 0 => fun v => v 0 | _ => fun _ => k) fun | 0 => Dt.var 0 | _+1 => Dt.const _
  · rw [ji_su zero_om, ji_zero]; exact ⟨hk, hj⟩
  · have a := ji_su hn k
    refine ⟨a ▸ jOn.mp h.1, ?_⟩
    rw [ji_su (su_om hn), a, ← a]; have := jmem.mp h.2; rwa [← a] at this
end

/-! Part 8. From an elementary shift to NF, in any model of ZF.  The map e may be external to X. -/
section
variable {X : Type u} [ZF X] {e : X → X} (el : ∀ f : Fm, f.pure → ∀ w v : ℕ → X, Sat w f v ↔ Sat w f fun n => e (v n))
include el
theorem eel {P : (ℕ → X) → Prop} (h : Df false P) (v : ℕ → X) : P v ↔ P fun n => e (v n) := by
  obtain ⟨a, w, p, q⟩ := h; rw [q, q]; exact el a (p rfl) w v
theorem ejt {t : (ℕ → X) → X} (h : Dt false t) (v : ℕ → X) : e (t v) = t fun n => e (v n) := (eel el h (cons (t v) v)).mp rfl
theorem nf_of_shift {L s : X} (oL : On L) (ss : Sq L s) (hL : e L = L) (hs : e s = sh s) : ∃ (N : Type u) (E : N → N → Prop), NFdef.NF E := by
  have e_sh : ∀ u, e (sh u) = sh (e u) := fun u => ejt el (t := fun v => sh (v 0)) (by dfn) (fun _ => u)
  have e_D : ∀ u, e (D L u) = D (e L) (e u) := fun u => ejt el (t := fun v => D (v 0) (v 1)) (by dfn) (cons L fun _ => u)
  have e_se : ∀ n, e (se s n) = se s (n+1) := fun n => by
    induction n with
    | zero => exact hs
    | succ n ih => rw [se_succ, e_sh, ih, ← se_succ]
  have sq : ∀ n, Sq L (se s n) := fun n => by induction n with | zero => exact ss | succ n ih => rw [se_succ]; exact ih.sh
  let J : Lev L s → Lev L s := fun x => ⟨(x.1.1 + 1, e x.1.2), by
    have := (eel el (P := fun v => v 0 ε v 1) (by dfn) (cons x.1.2 fun _ => D L (se s x.1.1))).mp x.2
    have : e x.1.2 ε e (D L (se s x.1.1)) := this
    rw [e_D, hL, e_se] at this; exact this⟩
  have h : RNF.Elem LIn lev J := by
    refine ⟨fun _ => rfl, fun a ty h k v hv => ?_⟩
    rw [lv_trans ty k a h v hv, lv_trans ty (k+1) a h _ fun i => by show lev (v i) + 1 = _; rw [hv]; omega]
    refine (eel el (LS_D a) _).trans (iff_of_eq (congrArg (LS' a) (funext fun n => ?_)))
    unfold lmx
    by_cases h0 : n = 0
    · rw [if_pos h0, if_pos h0, hL]
    · rw [if_neg h0, if_neg h0]
      by_cases q : n % 2 = 1
      · rw [if_pos q, if_pos q]
      · rw [if_neg q, if_neg q, e_se]; congr 1; omega
  obtain ⟨x, _⟩ := lv_ne (L := L) (s := s) 0
  have nf := RNF.nf_of_elem _ _ _ h lv_ne (lv_ext oL sq) (lv_comp oL sq)
  exact ⟨_, RNF.LE h, ⟨Quotient.mk (RNF.lim h) x⟩, nf.1, fun a ty hs v i => (nf.2 a ty hs v i).imp fun y hy x => (hy x).trans (sat_same _ a _)⟩
end
section
variable {U : Type u} [ZF U] [Emb U]
noncomputable instance : ZF {x : U // Wc' x} := inferInstanceAs (ZF (Wt U))
instance : TC (Wc' (X := U)) inferInstance := ⟨W_tr, fun _ _ => Iff.rfl⟩
theorem W_op (a b : Wt U) : (op a b).1 = op a.1 b.1 := op_v (C := Wc' (X := U)) a b
theorem W_oe {p a b : Wt U} : p = op a b ↔ p.1 = op a.1 b.1 := by rw [W_eq, W_op]
theorem W_su (a : Wt U) : (su a).1 = su a.1 := su_v (C := Wc' (X := U)) a
theorem W_om : (om : Wt U).1 = om := om_v (C := Wc' (X := U))
theorem W_On' {a : Wt U} : On a ↔ On a.1 := On_v (C := Wc' (X := U))
/-- W contains an ordinal L and an increasing sequence s : ω → L with j(L) = L and j(s) = s⁻ -/
theorem W_step : ∃ L s : Wt U, On L ∧ Sq L s ∧ eW L = L ∧ eW s = sh s := by
  obtain ⟨k, hk, hj⟩ := jcrit (U := U)
  have inc := ji_inc hk hj
  have dk : Dt true fun v : ℕ → U => ji (v 0) k := ((Ut.ji'.df U).sub (fun | 0 => fun v => v 0 | 1 => fun v => v 1 | _ => fun _ => k) fun | 0 => Dt.var 0 | 1 => Dt.var 1 | _+2 => Dt.const _)
  obtain ⟨L, hL⟩ : ∃ L : U, ∀ z, z ε L ↔ ∃ n, n ε om ∧ z ε ji n k := ⟨_, fun z => mem_im (F := fun n => ji n k) dk⟩
  have oL : On L := ⟨fun x hx y hy => by
      obtain ⟨n, hn, h⟩ := (hL x).mp hx; exact (hL y).mpr ⟨n, hn, (inc n hn).1.1 x h y hy⟩, fun y hy => by
      obtain ⟨n, hn, h⟩ := (hL y).mp hy; exact (inc n hn).1.2 y h⟩
  obtain ⟨s, hs⟩ : ∃ s : U, IsSeq k s := isS_im om (F := fun n => op n (ji n k)) (Dt.s2 Dt.op' (Dt.var 0) dk)
  have jL : j L = L := by
    have a := (ue (P := fun X _ v => ∀ z : X, z ε v 0 ↔ ∃ n : X, n ε (om : X) ∧ z ε ji n (v 1)) (by ufn) (cons L fun _ => k)).mp hL
    refine ext fun z => ?_
    rw [hL]; constructor
    · intro hz
      obtain ⟨n, hn, h⟩ := (a ⟨z, Emb.tr (Emb.jm L) hz⟩).mp hz
      have hn' := N_nat.mp hn
      have h' : (⟨z, _⟩ : Nt U) ε ji n (i k) := h
      rw [show n = i n.1 from (i_nat hn').symm] at h'
      have h2 : z ε j (ji n.1 k) := (iff_of_eq (congrArg (fun t : Nt U => z ε t.1) (i_ji n.1 k))).mpr h'
      rw [← ji_su hn'] at h2; exact ⟨su n.1, su_om hn', h2⟩
    · rintro ⟨n, hn, h⟩
      have h2 : z ε j (ji n k) := by
        rw [← ji_su hn]; exact (inc _ (su_om hn)).1.1 _ (inc n hn).2 z h
      have h3 : (⟨z, Emb.tr (Emb.jm _) h2⟩ : Nt U) ε i (ji n k) := h2
      rw [i_ji] at h3
      exact (a ⟨z, Emb.tr (Emb.jm _) h2⟩).mpr ⟨i n, N_nat.mpr (by show j n ε om; rwa [jnat hn]), h3⟩
  let L' : Wt U := ⟨L, W_On oL⟩
  let s' : Wt U := ⟨s, seq_W hk hs⟩
  have hom : ∀ {n : Wt U}, n ε om ↔ n.1 ε om := fun {n} => by rw [mem_W, W_om]
  let r : (n : Wt U) → n ε om → Wt U := fun n hn => ⟨ji n.1 k, W_On (inc n.1 (hom.mp hn)).1⟩
  have ms : ∀ p : Wt U, p ε s' ↔ ∃ n, ∃ hn : n ε om, p = op n (r n hn) := fun p => by
    refine (hs p.1).trans ⟨?_, ?_⟩
    · rintro ⟨n, hn, e⟩
      have hn' : (⟨n, W_On (om_On hn)⟩ : Wt U) ε om := hom.mpr hn
      exact ⟨_, hn', W_oe.mpr e⟩
    · rintro ⟨n, hn, e⟩; exact ⟨n.1, hom.mp hn, (W_oe (U := U)).mp e⟩
  have fn : Fn om L' s' := by
    refine ⟨fun p hp => ?_, fun x hx => ⟨r x hx, (ms _).mpr ⟨x, hx, rfl⟩⟩, fun x y y' h h' => ?_⟩
    · obtain ⟨n, hn, rfl⟩ := (ms p).mp hp
      exact ⟨n, _, hn, (hL _).mpr ⟨su n.1, su_om (hom.mp hn), (inc _ (hom.mp hn)).2⟩, rfl⟩
    · obtain ⟨n, hn, e⟩ := (ms _).mp h; obtain ⟨n', hn', e'⟩ := (ms _).mp h'
      obtain ⟨rfl, rfl⟩ := op_inj.mp e; obtain ⟨rfl, rfl⟩ := op_inj.mp e'; rfl
  have ap : ∀ n (hn : n ε om), app s' n = r n hn := fun n hn => fn.ap ((ms _).mpr ⟨n, hn, rfl⟩)
  refine ⟨L', s', W_On'.mpr oL, ⟨fn, fun n hn => ?_⟩, Subtype.ext jL, ZR.ext fun p => ?_⟩
  · rw [ap n hn, ap _ (su_om hn)]; show ji n.1 k ε ji (su n).1 k; rw [W_su]; exact (inc _ (hom.mp hn)).2
  · rw [mem_sh]; refine (mem_js hs p.1).trans ⟨?_, ?_⟩
    · rintro ⟨n, hn, e⟩
      have hn' : (⟨n, W_On (om_On hn)⟩ : Wt U) ε om := hom.mpr hn
      refine ⟨_, hn', W_oe.mpr ?_⟩; rw [ap _ (su_om hn')]; show _ = op n (ji (su (⟨n, W_On (om_On hn)⟩ : Wt U)).1 k); exact e.trans (congrArg (fun t => op n (ji t k)) (W_su (⟨n, W_On (om_On hn)⟩ : Wt U)).symm)
    · rintro ⟨n, hn, e⟩
      refine ⟨n.1, hom.mp hn, (W_oe.mp e).trans ?_⟩; rw [ap _ (su_om hn)]; show op n.1 (ji (su n).1 k) = _; rw [W_su]
end
/-- An elementary embedding j of (U, ε, j) into a transitive class M gives a model of NF. -/
theorem nf_of_Emb (U : Type u) [ZF U] [Emb U] : ∃ (N : Type u) (E : N → N → Prop), NFdef.NF E :=
  let ⟨_, _, a, b, c, d⟩ := W_step (U := U); nf_of_shift eW_el a b c d
end ZR
namespace ZR
universe u
/-! Part 9. The statement for a definable embedding, without a symbol for j. -/
/-- the symbol j does not occur; parameters are allowed -/
def Tm.jf : Tm → Prop | .a _ => False | _ => True
def Fm.jf : Fm → Prop
  | .mem s t => s.jf ∧ t.jf | .eq s t => s.jf ∧ t.jf
  | .neg f => f.jf | .and f g => f.jf ∧ g.jf | .all f => f.jf
theorem Tm.jf_ren (f g) : ∀ t : Tm, t.jf → (t.ren f g).jf | .v _, _ => trivial | .p _, _ => trivial
theorem Fm.jf_ren : ∀ (a : Fm) (f g), a.jf → (a.ren f g).jf
  | .mem s t, f, g, h => ⟨s.jf_ren f g h.1, t.jf_ren f g h.2⟩ | .eq s t, f, g, h => ⟨s.jf_ren f g h.1, t.jf_ren f g h.2⟩
  | .neg a, f, g, h => Fm.jf_ren a f g h
  | .and a b, f, g, h => ⟨a.jf_ren f g h.1, b.jf_ren f g h.2⟩ | .all a, f, g, h => Fm.jf_ren a _ g h
theorem Tm.jf_q (f g) : ∀ t : Tm, t.jf → (t.q f g).pure | .v _, _ => trivial | .p _, _ => trivial
theorem Fm.jf_q : ∀ (a : Fm) (f g), a.jf → (a.q f g).pure
  | .mem s t, f, g, h => ⟨s.jf_q f g h.1, t.jf_q f g h.2⟩ | .eq s t, f, g, h => ⟨s.jf_q f g h.1, t.jf_q f g h.2⟩
  | .neg a, f, g, h => Fm.jf_q a f g h
  | .and a b, f, g, h => ⟨a.jf_q f g h.1, b.jf_q f g h.2⟩ | .all a, f, g, h => Fm.jf_q a _ _ h
/-- replace j by its definition J: "variable 0 is the value of t" -/
def Tm.tr (J : Fm) : Tm → Fm
  | .v n => .eq (.v 0) (.v (n+1)) | .p n => .eq (.v 0) (.p (2*n))
  | .a t => .ex' (.and ((t.tr J).ren (fun | 0 => 0 | n+1 => n+2) id) (J.ren (fun | 0 => 1 | _ => 0) (2 * · + 1)))
def two (J : Fm) (s t : Tm) (a : Fm) : Fm :=
  .ex' (.ex' (.and (.and ((s.tr J).ren (fun | 0 => 1 | n+1 => n+2) id) ((t.tr J).ren (fun | 0 => 0 | n+1 => n+2) id)) a))
def trF (J : Fm) : Fm → Fm
  | .mem s t => two J s t (.mem (.v 1) (.v 0)) | .eq s t => two J s t (.eq (.v 1) (.v 0))
  | .neg a => .neg (trF J a) | .and a b => .and (trF J a) (trF J b) | .all a => .all (trF J a)
theorem Tm.tr_jf {J : Fm} (h : J.jf) : ∀ t : Tm, (t.tr J).jf
  | .v n => ⟨trivial, trivial⟩ | .p n => ⟨trivial, trivial⟩ | .a t => ⟨(t.tr J).jf_ren _ _ (Tm.tr_jf h t), J.jf_ren _ _ h⟩
theorem trF_jf {J : Fm} (h : J.jf) : ∀ a : Fm, (trF J a).jf
  | .mem s t => ⟨⟨(s.tr J).jf_ren _ _ (s.tr_jf h), (t.tr J).jf_ren _ _ (t.tr_jf h)⟩, trivial, trivial⟩
  | .eq s t => ⟨⟨(s.tr J).jf_ren _ _ (s.tr_jf h), (t.tr J).jf_ren _ _ (t.tr_jf h)⟩, trivial, trivial⟩
  | .neg a => trF_jf h a | .and a b => ⟨trF_jf h a, trF_jf h b⟩ | .all a => trF_jf h a
/-- parameters of a formula together with the parameters of J -/
def pq {X : Type u} (w p : ℕ → X) : ℕ → X := fun n => if n % 2 = 0 then w (n/2) else p (n/2)
theorem pq0 {X : Type u} (w p : ℕ → X) (n : ℕ) : pq w p (2*n) = w n := by unfold pq; rw [if_pos (by omega)]; congr 1; omega
theorem pq1 {X : Type u} (w p : ℕ → X) (n : ℕ) : pq w p (2*n+1) = p n := by unfold pq; rw [if_neg (by omega)]; congr 1; omega
section
variable {X : Type u} [I : LS X] {e : X → X} {J : Fm} {p : ℕ → X} (de : ∀ x y, y = e x ↔ Sat p J (cons y fun _ => x))
include de
theorem tm_tr (w : ℕ → X) : ∀ (t : Tm) (y : X) (v : ℕ → X), Sat (pq w p) (t.tr J) (cons y v) ↔ y = @Tm.ev X ⟨I.E, e⟩ w v t
  | .v n, y, v => Iff.rfl
  | .p n, y, v => by show y = pq w p (2*n) ↔ _; rw [pq0]; rfl
  | .a t, y, v => by
    unfold Tm.tr; rw [sat_ex]
    have h : ∀ z, Sat (pq w p) (.and ((t.tr J).ren (fun | 0 => 0 | n+1 => n+2) id) (J.ren (fun | 0 => 1 | _ => 0) (2 * · + 1))) (cons z (cons y v)) ↔
        z = @Tm.ev X ⟨I.E, e⟩ w v t ∧ y = e z := fun z => by
      refine and_congr ?_ ?_
      · rw [sat_ren, ← tm_tr w t z v]; exact iff_of_eq (congrArg _ (funext fun | 0 => rfl | n+1 => rfl))
      · rw [sat_ren, de z y]; simp only [pq1]; exact iff_of_eq (congrArg _ (funext fun | 0 => rfl | n+1 => rfl))
    simp only [h, exists_eq_left]; rfl
theorem two_tr (w : ℕ → X) (s t : Tm) (a : Fm) (v : ℕ → X) : Sat (pq w p) (two J s t a) v ↔
    Sat (pq w p) a (cons (@Tm.ev X ⟨I.E, e⟩ w v t) (cons (@Tm.ev X ⟨I.E, e⟩ w v s) v)) := by
  unfold two; rw [sat_ex]; simp only [sat_ex]
  have h : ∀ x y, Sat (pq w p) (.and (.and ((s.tr J).ren (fun | 0 => 1 | n+1 => n+2) id) ((t.tr J).ren (fun | 0 => 0 | n+1 => n+2) id)) a) (cons y (cons x v)) ↔
      (x = @Tm.ev X ⟨I.E, e⟩ w v s ∧ y = @Tm.ev X ⟨I.E, e⟩ w v t) ∧ Sat (pq w p) a (cons y (cons x v)) := fun x y => by
    refine and_congr (and_congr ?_ ?_) Iff.rfl
    · rw [sat_ren, ← tm_tr de w s x v]; exact iff_of_eq (congrArg _ (funext fun | 0 => rfl | n+1 => rfl))
    · rw [sat_ren, ← tm_tr de w t y v]; exact iff_of_eq (congrArg _ (funext fun | 0 => rfl | n+1 => rfl))
  simp only [h]
  exact ⟨fun ⟨x, y, ⟨a, b⟩, c⟩ => by rwa [a, b] at c, fun c => ⟨_, _, ⟨rfl, rfl⟩, c⟩⟩
theorem fm_tr (w : ℕ → X) : ∀ (a : Fm) (v : ℕ → X), Sat (pq w p) (trF J a) v ↔ @Sat X ⟨I.E, e⟩ w a v
  | .mem s t, v => two_tr de w s t _ v
  | .eq s t, v => two_tr de w s t _ v
  | .neg a, v => not_congr (fm_tr w a v)
  | .and a b, v => and_congr (fm_tr w a v) (fm_tr w b v)
  | .all a, v => forall_congr' fun x => fm_tr w a (cons x v)
end
/-- a class M with the membership of U; the symbol j is not used and is read as the identity -/
@[reducible] def subLS {U : Type u} [LS U] (M : U → Prop) : LS {x : U // M x} := ⟨fun x y => x.1 ε y.1, id⟩
/-- "There is a definable nontrivial elementary embedding of the universe into a transitive class M."
The embedding e is defined by the formula J with parameters p. -/
structure DefinableEmbedding (U : Type u) [ZF U] where
  M : U → Prop
  e : U → U
  J : Fm
  p : ℕ → U
  jf : J.jf
  definable : ∀ x y, y = e x ↔ Sat p J (cons y fun _ => x)
  transitive : ∀ x y : U, M x → y ε x → M y
  into : ∀ x, M (e x)
  elementary : ∀ f : Fm, f.pure → ∀ v : ℕ → U, Sat v f v ↔
    @Sat {x : U // M x} (subLS M) (fun n => ⟨e (v n), into _⟩) f (fun n => ⟨e (v n), into _⟩)
  nontrivial : ∃ x, e x ≠ x
/-- **Theorem.** If a model of ZF has a definable nontrivial elementary embedding of its universe into a
transitive class, then there is a model of NF. -/
theorem nf_of_definable (U : Type u) [Z : ZF U] (H : DefinableEmbedding U) : ∃ (N : Type u) (E : N → N → Prop), NFdef.NF E := by
  obtain ⟨M, e, J, p, jf, de, tr, im, el, nt⟩ := H
  letI S : LS {x : U // M x} := subLS M
  let c : U → {x : U // M x} := fun x => ⟨e x, im x⟩
  have el' : ∀ f : Fm, f.pure → ∀ (w v : ℕ → U) (w' : ℕ → {x : U // M x}), Sat w f v ↔ Sat w' f fun n => c (v n) := fun f hf w v w' => by
    rw [sat_pure w v f hf, sat_pure w' (fun n => c (v n)) f hf]; exact el f hf v
  -- elementarity for formulas with parameters
  have elp : ∀ f : Fm, f.jf → ∀ w v : ℕ → U, Sat w f v ↔ Sat (fun n => c (w n)) f fun n => c (v n) := fun f hf w v => by
    have := el' _ (f.jf_q (2 * ·) (2 * · + 1) hf) w (pq v w) fun n => c (w n)
    rw [sat_q, sat_q] at this; simpa only [pq0, pq1] using this
  let G : Fm := .all (.ex' (.and (J.ren (fun | 0 => 0 | _ => 1) id) (.all (.im (J.ren (fun | 0 => 0 | _ => 2) id) (.eq (.v 0) (.v 1))))))
  have sG : ∀ {X : Type u} [LS X] (w v : ℕ → X), Sat w G v ↔ ∀ x, ∃ y, Sat w J (cons y fun _ => x) ∧ ∀ y', Sat w J (cons y' fun _ => x) → y' = y := by
    intro X _ w v
    refine forall_congr' fun x => ?_
    rw [sat_ex]; refine exists_congr fun y => and_congr ?_ (forall_congr' fun y' => ?_)
    · rw [sat_ren]; exact iff_of_eq (congrArg _ (funext fun | 0 => rfl | n+1 => rfl))
    · rw [sat_im, sat_ren]; exact imp_congr (iff_of_eq (congrArg _ (funext fun | 0 => rfl | n+1 => rfl))) Iff.rfl
  have hG : G.jf := ⟨J.jf_ren _ _ jf, J.jf_ren _ _ jf, trivial, trivial⟩
  have N1 := (sG _ _).mp ((elp G hG p p).mp ((sG p p).mpr fun x => ⟨e x, (de x _).mp rfl, fun y' h => (de x y').mpr h⟩))
  choose k hk using N1
  have dk : ∀ x y, y = k x ↔ Sat (fun n => c (p n)) J (cons y fun _ => x) := fun x y => ⟨fun h => h ▸ (hk x).1, (hk x).2 y⟩
  letI Z' : ZF U := { Z with
    j := e
    sep := fun f w v a => by
      obtain ⟨d, hd⟩ := Z.sep (trF J f) (pq w p) v a
      exact ⟨d, fun x => (hd x).trans (and_congr Iff.rfl (fm_tr de w f _))⟩
    repl := fun f w v a h => by
      obtain ⟨d, hd⟩ := Z.repl (trF J f) (pq w p) v a fun x hx => by
        obtain ⟨y, hy, u⟩ := h x hx
        exact ⟨y, (fm_tr de w f _).mpr hy, fun z hz => u z ((fm_tr de w f _).mp hz)⟩
      exact ⟨d, fun x hx => let ⟨y, hy, q⟩ := hd x hx; ⟨y, hy, (fm_tr de w f _).mp q⟩⟩ }
  letI : @Emb U Z' := @Emb.mk U Z' M k (fun {x y} => tr x y) im (fun a ha w v w' => by
      refine (@fm_tr U Z.toLS e J p de w a v).symm.trans ((elp _ (trF_jf jf a) (pq w p) v).trans ?_)
      have : (fun n => c (pq w p n)) = pq (fun n => c (w n)) (fun n => c (p n)) := by funext n; unfold pq; split <;> rfl
      rw [this]
      exact (fm_tr dk (fun n => c (w n)) a _).trans (@sat_np _ ⟨S.E, k⟩ _ w' a ha _)) nt
  exact @nf_of_Emb U Z' this
end ZR

/-- info: 'ZR.nf_of_Emb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZR.nf_of_Emb
/-- info: 'ZR.nf_of_definable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZR.nf_of_definable
