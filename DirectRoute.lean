import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.ByContra
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Tauto
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Quot
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Order.Monotone.Basic
import Mathlib.Order.WellFounded
import Mathlib.SetTheory.ZFC.Basic
set_option linter.all false
set_option warn.classDefReducibility false
/-!
# From a Reinhardt embedding to NF: the direct route

`ZR.nf_direct` : every model of ZFR yields a model of NF.

ZFR is ZF (no Choice) with a nontrivial elementary embedding j : V → V, where j may be used in
Separation and Replacement.  Its models are first-order structures (`ZR.ZFR`).  All sets are built
inside such a model, so Choice is not available there.

The proof builds the levels D(s), D(s⁻), D(s⁻⁻), ... as sets inside the model and takes their direct
limit along j.  There are no atoms, no permutation model and no forcing.
-/
/-! Part 1. First-order formulas, definability, and the axioms. -/
namespace ZR
universe u
/-- a structure with membership and one unary function -/
class LS (U : Type u) where
  E : U → U → Prop
  j : U → U
infix:50 " ε " => LS.E
export LS (j)
/-- terms: variables, parameters, and j(t) -/
inductive Tm | v (n : ℕ) | p (n : ℕ) | a (t : Tm)
inductive Fm | mem (s t : Tm) | eq (s t : Tm) | neg (f : Fm) | and (f g : Fm) | all (f : Fm)
def Tm.pure : Tm → Prop | .v _ => True | _ => False
/-- no j and no parameters -/
def Fm.pure : Fm → Prop
  | .mem s t => s.pure ∧ t.pure | .eq s t => s.pure ∧ t.pure
  | .neg f => f.pure | .and f g => f.pure ∧ g.pure | .all f => f.pure
def cons {U : Type u} (x : U) (v : ℕ → U) : ℕ → U | 0 => x | n+1 => v n
section
variable {U : Type u} [LS U]
def Tm.ev (w v : ℕ → U) : Tm → U | .v n => v n | .p n => w n | .a t => j (t.ev w v)
def Sat (w : ℕ → U) : Fm → (ℕ → U) → Prop
  | .mem s t, v => s.ev w v ε t.ev w v | .eq s t, v => s.ev w v = t.ev w v
  | .neg f, v => ¬ Sat w f v | .and f g, v => Sat w f v ∧ Sat w g v | .all f, v => ∀ x, Sat w f (cons x v)
end
def Tm.ren (f g : ℕ → ℕ) : Tm → Tm | .v n => .v (f n) | .p n => .p (g n) | .a t => .a (t.ren f g)
def lift (f : ℕ → ℕ) : ℕ → ℕ | 0 => 0 | n+1 => f n + 1
def Fm.ren : (ℕ → ℕ) → (ℕ → ℕ) → Fm → Fm
  | f, g, .mem s t => .mem (s.ren f g) (t.ren f g) | f, g, .eq s t => .eq (s.ren f g) (t.ren f g)
  | f, g, .neg a => .neg (a.ren f g) | f, g, .and a b => .and (a.ren f g) (b.ren f g) | f, g, .all a => .all (a.ren (lift f) g)
theorem Tm.ren_pure (f g) : ∀ t : Tm, t.pure → (t.ren f g).pure | .v _, _ => trivial
theorem Fm.ren_pure : ∀ (a : Fm) (f g), a.pure → (a.ren f g).pure
  | .mem s t, f, g, h => ⟨s.ren_pure f g h.1, t.ren_pure f g h.2⟩ | .eq s t, f, g, h => ⟨s.ren_pure f g h.1, t.ren_pure f g h.2⟩
  | .neg a, f, g, h => Fm.ren_pure a f g h
  | .and a b, f, g, h => ⟨a.ren_pure f g h.1, b.ren_pure f g h.2⟩ | .all a, f, g, h => Fm.ren_pure a _ g h
section
variable {U : Type u} [LS U]
theorem Tm.ev_ren (f g) (w v : ℕ → U) : ∀ t : Tm, (t.ren f g).ev w v = t.ev (fun n => w (g n)) (fun n => v (f n))
  | .v _ => rfl | .p _ => rfl | .a t => congrArg j (Tm.ev_ren f g w v t)
theorem sat_ren (g) (w : ℕ → U) : ∀ (a : Fm) (f) (v : ℕ → U), Sat w (a.ren f g) v ↔ Sat (fun n => w (g n)) a (fun n => v (f n))
  | .mem s t, f, v => by simp only [Fm.ren, Sat, Tm.ev_ren]
  | .eq s t, f, v => by simp only [Fm.ren, Sat, Tm.ev_ren]
  | .neg a, f, v => not_congr (sat_ren g w a f v)
  | .and a b, f, v => and_congr (sat_ren g w a f v) (sat_ren g w b f v)
  | .all a, f, v => forall_congr' fun x => by
      rw [sat_ren g w a (lift f) (cons x v)]
      have : (fun n => cons x v (lift f n)) = cons x (fun n => v (f n)) := by funext n; cases n <;> rfl
      rw [this]
theorem Tm.ev_pure (w w' v : ℕ → U) : ∀ t : Tm, t.pure → t.ev w v = t.ev w' v | .v _, _ => rfl
theorem sat_pure (w w' : ℕ → U) : ∀ (a : Fm), a.pure → ∀ v, Sat w a v ↔ Sat w' a v
  | .mem s t, h, v => by simp only [Sat]; rw [s.ev_pure w w' v h.1, t.ev_pure w w' v h.2]
  | .eq s t, h, v => by simp only [Sat]; rw [s.ev_pure w w' v h.1, t.ev_pure w w' v h.2]
  | .neg a, h, v => not_congr (sat_pure w w' a h v)
  | .and a b, h, v => and_congr (sat_pure w w' a h.1 v) (sat_pure w w' b h.2 v)
  | .all a, h, v => forall_congr' fun x => sat_pure w w' a h _

/-- definable predicates of an assignment.  `false`: without j and without parameters; `true`: with both. -/
def Df (b : Bool) (P : (ℕ → U) → Prop) : Prop := ∃ (a : Fm) (w : ℕ → U), (b = false → a.pure) ∧ ∀ v, P v ↔ Sat w a v
abbrev tl (v : ℕ → U) : ℕ → U := fun n => v (n+1)
def Dt (b : Bool) (t : (ℕ → U) → U) : Prop := Df b fun v => v 0 = t (fun n => v (n+1))
variable {b : Bool} {P Q : (ℕ → U) → Prop}
theorem Df.congr (h : Df b P) (e : ∀ v, Q v ↔ P v) : Df b Q := let ⟨a, w, p, q⟩ := h; ⟨a, w, p, fun v => (e v).trans (q v)⟩
theorem Df.ren (h : Df b P) (f : ℕ → ℕ) : Df b fun v => P fun n => v (f n) :=
  let ⟨a, w, p, q⟩ := h; ⟨a.ren f id, w, fun e => a.ren_pure _ _ (p e), fun v => by rw [sat_ren]; exact q _⟩
theorem Df.neg (h : Df b P) : Df b fun v => ¬ P v := let ⟨a, w, p, q⟩ := h; ⟨.neg a, w, p, fun v => not_congr (q v)⟩
theorem Df.and (h : Df b P) (k : Df b Q) : Df b fun v => P v ∧ Q v := by
  obtain ⟨a, w, p, q⟩ := h; obtain ⟨a', w', p', q'⟩ := k
  refine ⟨.and (a.ren id (2 * ·)) (a'.ren id (2 * · + 1)), fun n => if n % 2 = 0 then w (n/2) else w' (n/2),
    fun e => ⟨a.ren_pure _ _ (p e), a'.ren_pure _ _ (p' e)⟩, fun v => and_congr ?_ ?_⟩
  · rw [sat_ren, q]
    have : (fun n => if (2*n) % 2 = 0 then w ((2*n)/2) else w' ((2*n)/2)) = w := by funext n; rw [if_pos (by omega)]; congr 1; omega
    rw [this]; rfl
  · rw [sat_ren, q']
    have : (fun n => if (2*n+1) % 2 = 0 then w ((2*n+1)/2) else w' ((2*n+1)/2)) = w' := by funext n; rw [if_neg (by omega)]; congr 1; omega
    rw [this]; rfl
theorem Df.all {P : U → (ℕ → U) → Prop} (h : Df b fun v => P (v 0) (fun n => v (n+1))) : Df b fun v => ∀ x, P x v :=
  let ⟨a, w, p, q⟩ := h; ⟨.all a, w, p, fun v => forall_congr' fun x => q (cons x v)⟩
theorem Df.ex {P : U → (ℕ → U) → Prop} (h : Df b fun v => P (v 0) (fun n => v (n+1))) : Df b fun v => ∃ x, P x v :=
  (Df.neg (Df.all (P := fun x v => ¬ P x v) h.neg)).congr fun v => by simp
theorem Df.or (h : Df b P) (k : Df b Q) : Df b fun v => P v ∨ Q v := (h.neg.and k.neg).neg.congr fun v => by tauto
theorem Df.imp (h : Df b P) (k : Df b Q) : Df b fun v => P v → Q v := (h.and k.neg).neg.congr fun v => by tauto
theorem Df.iff (h : Df b P) (k : Df b Q) : Df b fun v => (P v ↔ Q v) := ((h.imp k).and (k.imp h)).congr fun v => by tauto
theorem Dt.var [Nonempty U] (k : ℕ) : Dt b (fun v : ℕ → U => v k) :=
  ⟨.eq (.v 0) (.v (k+1)), fun _ => Classical.arbitrary U, fun _ => ⟨trivial, trivial⟩, fun _ => Iff.rfl⟩
variable [Nonempty U]
theorem Dt.const (c : U) : Dt true (fun _ : ℕ → U => c) := ⟨.eq (.v 0) (.p 0), fun _ => c, fun e => (nomatch e), fun _ => Iff.rfl⟩
variable {s t : (ℕ → U) → U}
theorem Dt.lift1 (h : Dt b t) : Df b fun v => v 0 = t (fun n => v (n+2)) :=
  (Df.ren h (fun n => if n = 0 then 0 else n+1)).congr fun v => Iff.rfl
theorem rawmem (i k : ℕ) : Df b fun v : ℕ → U => v i ε v k :=
  ⟨.mem (.v i) (.v k), fun _ => Classical.arbitrary U, fun _ => ⟨trivial, trivial⟩, fun _ => Iff.rfl⟩
theorem raweq (i k : ℕ) : Df b fun v : ℕ → U => v i = v k :=
  ⟨.eq (.v i) (.v k), fun _ => Classical.arbitrary U, fun _ => ⟨trivial, trivial⟩, fun _ => Iff.rfl⟩
/-- a definable binary relation applied to definable terms -/
theorem Df.two {R : U → U → Prop} (hR : Df b fun v => R (v 1) (v 0)) (hs : Dt b s) (ht : Dt b t) : Df b fun v => R (s v) (t v) :=
  (Df.ex (P := fun x v => x = s v ∧ ∃ y, y = t v ∧ R x y)
    (Df.and hs (Df.ex (P := fun y v => y = t (fun n => v (n+1)) ∧ R (v 0) y) (Df.and ht.lift1 (hR.congr fun _ => Iff.rfl))))).congr
    fun v => by simp
theorem Df.mem (hs : Dt b s) (ht : Dt b t) : Df b fun v => s v ε t v := Df.two (rawmem 1 0) hs ht
theorem Df.eq (hs : Dt b s) (ht : Dt b t) : Df b fun v => s v = t v := Df.two (raweq 1 0) hs ht
theorem Dt.ap (ht : Dt true t) : Dt true fun v => j (t v) := by
  have h1 : Df true fun v : ℕ → U => v 1 = j (v 0) := ⟨.eq (.v 1) (.a (.v 0)), fun _ => Classical.arbitrary U, fun e => (nomatch e), fun _ => Iff.rfl⟩
  exact Df.two (s := fun v => v 0) (t := fun v => t fun n => v (n+1)) (R := fun x y => x = j y) h1 (Dt.var 0) (Df.ren ht fun n => if n = 0 then 0 else n+1)
theorem Dt.shift (h : Dt b t) : Dt b fun v => t fun n => v (n+1) := h.lift1
theorem Df.mono (h : Df false P) : Df b P := by cases b; exact h; exact let ⟨a, w, _, q⟩ := h; ⟨a, w, fun e => (nomatch e), q⟩
theorem Df.sub (h : Df b Q) (t : ℕ → (ℕ → U) → U) (ht : ∀ n, Dt b (t n)) : Df b fun v => Q fun n => t n v := by
  obtain ⟨a, w, p, q⟩ := h
  refine Df.congr (P := fun v => Sat w a fun n => t n v) ?_ fun v => q _
  have tm : ∀ (s : Tm), (b = false → s.pure) → ∀ t : ℕ → (ℕ → U) → U, (∀ n, Dt b (t n)) → Dt b fun v => s.ev w fun n => t n v := by
    intro s; induction s with
    | v n => intro _ t ht; exact ht n
    | p n => intro p t ht; cases b with | false => exact (p rfl).elim | true => exact Dt.const _
    | a s ih => intro p t ht; cases b with | false => exact (p rfl).elim | true => exact Dt.ap (ih (by simp) t ht)
  clear q
  induction a generalizing t with
  | mem s s' => exact Df.mem (tm s (fun e => (p e).1) t ht) (tm s' (fun e => (p e).2) t ht)
  | eq s s' => exact Df.eq (tm s (fun e => (p e).1) t ht) (tm s' (fun e => (p e).2) t ht)
  | neg a ih => exact (ih t ht p).neg
  | and a a' ih ih' => exact (ih t ht (fun e => (p e).1)).and (ih' t ht (fun e => (p e).2))
  | all a ih =>
    refine Df.all (P := fun x v => Sat w a (cons x fun n => t n v)) ?_
    refine (ih (fun n => match n with | 0 => fun v => v 0 | n+1 => fun v => t n fun n => v (n+1)) ?_ p).congr fun v => ?_
    · intro n; cases n with | zero => exact Dt.var 0 | succ n => exact (ht n).shift
    · have : (cons (v 0) fun n => t n fun n => v (n+1)) = fun n => (match n with | 0 => fun v => v 0 | n+1 => fun v => t n fun n => v (n+1) : (ℕ → U) → U) v := by
        funext n; cases n <;> rfl
      rw [this]
variable {t1 t2 t3 t4 t5 : (ℕ → U) → U}
theorem Df.s1 {R : U → Prop} (h : Df false fun v => R (v 0)) (h1 : Dt b t1) : Df b fun v => R (t1 v) := h.mono.sub (fun _ => t1) fun _ => h1
theorem Df.s2 {R : U → U → Prop} (h : Df false fun v => R (v 0) (v 1)) (h1 : Dt b t1) (h2 : Dt b t2) : Df b fun v => R (t1 v) (t2 v) :=
  h.mono.sub (fun | 0 => t1 | _ => t2) fun | 0 => h1 | _+1 => h2
theorem Df.s3 {R : U → U → U → Prop} (h : Df false fun v => R (v 0) (v 1) (v 2)) (h1 : Dt b t1) (h2 : Dt b t2) (h3 : Dt b t3) :
    Df b fun v => R (t1 v) (t2 v) (t3 v) := h.mono.sub (fun | 0 => t1 | 1 => t2 | _ => t3) fun | 0 => h1 | 1 => h2 | _+2 => h3
theorem Df.s4 {R : U → U → U → U → Prop} (h : Df false fun v => R (v 0) (v 1) (v 2) (v 3)) (h1 : Dt b t1) (h2 : Dt b t2) (h3 : Dt b t3) (h4 : Dt b t4) :
    Df b fun v => R (t1 v) (t2 v) (t3 v) (t4 v) := h.mono.sub (fun | 0 => t1 | 1 => t2 | 2 => t3 | _ => t4) fun | 0 => h1 | 1 => h2 | 2 => h3 | _+3 => h4
theorem Df.s5 {R : U → U → U → U → U → Prop} (h : Df false fun v => R (v 0) (v 1) (v 2) (v 3) (v 4)) (h1 : Dt b t1) (h2 : Dt b t2) (h3 : Dt b t3) (h4 : Dt b t4) (h5 : Dt b t5) :
    Df b fun v => R (t1 v) (t2 v) (t3 v) (t4 v) (t5 v) :=
  h.mono.sub (fun | 0 => t1 | 1 => t2 | 2 => t3 | 3 => t4 | _ => t5) fun | 0 => h1 | 1 => h2 | 2 => h3 | 3 => h4 | _+4 => h5
theorem Dt.s0 {c : U} (h : Dt false fun _ => c) : Dt b fun _ => c := Df.mono h
theorem Dt.s1 {F : U → U} (h : Dt false fun v => F (v 0)) (h1 : Dt b t1) : Dt b fun v => F (t1 v) :=
  Df.s2 (R := fun x y => x = F y) h (Dt.var 0) h1.shift
theorem Dt.s2 {F : U → U → U} (h : Dt false fun v => F (v 0) (v 1)) (h1 : Dt b t1) (h2 : Dt b t2) : Dt b fun v => F (t1 v) (t2 v) :=
  Df.s3 (R := fun x y z => x = F y z) h (Dt.var 0) h1.shift h2.shift
theorem Dt.s3 {F : U → U → U → U} (h : Dt false fun v => F (v 0) (v 1) (v 2)) (h1 : Dt b t1) (h2 : Dt b t2) (h3 : Dt b t3) : Dt b fun v => F (t1 v) (t2 v) (t3 v) :=
  Df.s4 (R := fun x y z w => x = F y z w) h (Dt.var 0) h1.shift h2.shift h3.shift
theorem Dt.s4 {F : U → U → U → U → U} (h : Dt false fun v => F (v 0) (v 1) (v 2) (v 3)) (h1 : Dt b t1) (h2 : Dt b t2) (h3 : Dt b t3) (h4 : Dt b t4) :
    Dt b fun v => F (t1 v) (t2 v) (t3 v) (t4 v) :=
  Df.s5 (R := fun x y z w q => x = F y z w q) h (Dt.var 0) h1.shift h2.shift h3.shift h4.shift
end
/-- one step of a definability proof; extended below by later definitions -/
syntax "dstep" : tactic
macro_rules | `(tactic| dstep) => `(tactic| with_reducible exact Dt.const _)
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.ap)
macro_rules | `(tactic| dstep) => `(tactic| with_reducible exact Dt.var _)
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Df.eq)
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Df.mem)
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Df.all)
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Df.ex)
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Df.imp)
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Df.iff)
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Df.or)
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Df.and)
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Df.neg)
macro "dfn" : tactic => `(tactic| (repeat' first | with_reducible assumption | dstep))

/-- ZF, with Separation and Replacement for all formulas, including those with j and parameters. -/
class ZF (U : Type u) extends LS U where
  ne : Nonempty U
  ext : ∀ a b : U, (∀ x, x ε a ↔ x ε b) → a = b
  found : ∀ a x : U, x ε a → ∃ y, y ε a ∧ ∀ z, z ε y → ¬ z ε a
  pair : ∀ a b : U, ∃ c, a ε c ∧ b ε c
  union : ∀ a : U, ∃ c, ∀ x y : U, x ε y → y ε a → x ε c
  power : ∀ a : U, ∃ c, ∀ x : U, (∀ y, y ε x → y ε a) → x ε c
  inf : ∃ a : U, (∃ e, e ε a ∧ ∀ x, ¬ x ε e) ∧ ∀ x, x ε a → ∃ y, y ε a ∧ ∀ z, z ε y ↔ z ε x ∨ z = x
  sep : ∀ (f : Fm) (w v : ℕ → U) (a : U), ∃ c, ∀ x, x ε c ↔ x ε a ∧ Sat w f (cons x v)
  repl : ∀ (f : Fm) (w v : ℕ → U) (a : U), (∀ x, x ε a → ∃! y, Sat w f (cons y (cons x v))) →
    ∃ c, ∀ x, x ε a → ∃ y, y ε c ∧ Sat w f (cons y (cons x v))
/-- ZFR: j is a nontrivial elementary embedding of the universe, usable in Separation and Replacement. -/
class ZFR (U : Type u) extends ZF U where
  elem : ∀ (f : Fm), f.pure → ∀ w v : ℕ → U, Sat w f v ↔ Sat w f (fun n => j (v n))
  nontriv : ∃ x : U, j x ≠ x
end ZR

/-! Part 2. Stratified formulas and the axioms of NF. -/
namespace NFdef
universe u
/-- formulas of the language with one binary relation; variables are numbered -/
inductive Fm
  | mem (i k : ℕ) | eq (i k : ℕ) | neg (a : Fm) | and (a b : Fm) | all (i : ℕ) (a : Fm)
/-- `ty` stratifies the formula -/
def Strat (ty : ℕ → ℕ) : Fm → Prop
  | .mem i k => ty k = ty i + 1
  | .eq i k => ty k = ty i
  | .neg a => Strat ty a
  | .and a b => Strat ty a ∧ Strat ty b
  | .all _ a => Strat ty a
def Sat {M : Type u} (E : M → M → Prop) : Fm → (ℕ → M) → Prop
  | .mem i k, v => E (v i) (v k)
  | .eq i k, v => v i = v k
  | .neg a, v => ¬ Sat E a v
  | .and a b, v => Sat E a v ∧ Sat E b v
  | .all i a, v => ∀ x, Sat E a (Function.update v i x)
/-- NF: a nonempty domain, extensionality, and comprehension for every stratified formula, with parameters. -/
def NF {M : Type u} (E : M → M → Prop) : Prop :=
  Nonempty M ∧ (∀ y z, (∀ x, E x y ↔ E x z) → y = z) ∧
  ∀ (a : Fm) (ty : ℕ → ℕ), Strat ty a → ∀ (v : ℕ → M) (i : ℕ), ∃ y, ∀ x, E x y ↔ Sat E a (Function.update v i x)
end NFdef

/-! Part 3. Levels with a level-raising elementary map give a model of NF. -/
namespace RNF
universe u
open NFdef (Fm Strat)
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
end RNF

/-! Part 4. Basic set theory inside a model of ZF. -/
namespace ZR
universe u
variable {U : Type u} [ZF U]
instance : Nonempty U := ZF.ne
abbrev D1 (P : U → Prop) : Prop := Df true fun v => P (v 0)
abbrev D2 (P : U → U → Prop) : Prop := Df true fun v => P (v 0) (v 1)
def isS (P : U → Prop) : Prop := ∃ b : U, ∀ x, x ε b ↔ P x
theorem ex_emp : ∃ e : U, ∀ x, ¬ x ε e := let ⟨_, ⟨e, _, h⟩, _⟩ := ZF.inf (U := U); ⟨e, h⟩
noncomputable def emp : U := ex_emp.choose
theorem nmem_emp (x : U) : ¬ x ε emp := ex_emp.choose_spec x
theorem ext {a b : U} (h : ∀ x, x ε a ↔ x ε b) : a = b := ZF.ext a b h
theorem eq_emp {a : U} : a = emp ↔ ∀ x, ¬ x ε a := ⟨fun e => e ▸ nmem_emp, fun h => ext fun x => iff_of_false (h x) (nmem_emp x)⟩
open Classical in
noncomputable def mk (P : U → Prop) : U := if h : isS P then h.choose else emp
theorem mem_mk {P : U → Prop} (h : isS P) {x : U} : x ε mk P ↔ P x := by rw [mk, dif_pos h]; exact h.choose_spec x
theorem Dt.emp' {b} : Dt b (fun _ : ℕ → U => emp) :=
  (show Df b fun v : ℕ → U => ∀ x, ¬ x ε v 0 by dfn).congr fun v => eq_emp
macro_rules | `(tactic| dstep) => `(tactic| with_reducible exact Dt.emp')
theorem Dt.mk {b} {P : U → (ℕ → U) → Prop} (h : Df b fun v => P (v 0) (fun n => v (n+1))) : Dt b fun v => mk fun x => P x v := by
  have h2 : Df b fun v => P (v 0) (fun n => v (n+2)) := (h.ren fun n => if n = 0 then 0 else n+1).congr fun _ => Iff.rfl
  have h3 : Df b fun v => P (v 0) (fun n => v (n+3)) := (h.ren fun n => if n = 0 then 0 else n+2).congr fun _ => Iff.rfl
  have : Df b fun v : ℕ → U => (∀ x, x ε v 0 ↔ P x (fun n => v (n+1))) ∨ (¬ ∃ b, ∀ x, x ε b ↔ P x (fun n => v (n+1))) ∧ v 0 = emp := by
    refine Df.or (Df.all (Df.iff (by dfn) h2)) (Df.and (Df.neg (Df.ex (Df.all (Df.iff (by dfn) h3)))) (by dfn))
  refine this.congr fun v => ?_
  by_cases q : isS fun x => P x (fun n => v (n+1))
  · constructor
    · intro e; left; intro x; rw [e, mem_mk q]
    · rintro (e | e)
      · exact ext fun x => by rw [e, mem_mk q]
      · exact absurd q e.1
  · have e : ZR.mk (fun x => P x (fun n => v (n+1))) = emp := dif_neg q
    show v 0 = ZR.mk (fun x => P x fun n => v (n+1)) ↔ _
    rw [e]; constructor
    · exact fun e => .inr ⟨q, e⟩
    · rintro (e | e); exacts [absurd ⟨_, e⟩ q, e.2]
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.mk)

theorem isS_sep (a : U) {P : U → Prop} (h : D1 P) : isS fun x => x ε a ∧ P x := by
  obtain ⟨f, w, _, q⟩ := h
  obtain ⟨c, hc⟩ := ZF.sep f w (fun _ => a) a
  exact ⟨c, fun x => by rw [hc, ← q]; rfl⟩
theorem isS_sub {P : U → Prop} (a : U) (k : ∀ x, P x → x ε a) (h : D1 P) : isS P :=
  let ⟨c, hc⟩ := isS_sep a h; ⟨c, fun x => (hc x).trans ⟨fun h => h.2, fun h => ⟨k x h, h⟩⟩⟩
theorem isS_rep (a : U) {R : U → U → Prop} (h : D2 R) (k : ∀ x, x ε a → ∃! y, R y x) : isS fun y => ∃ x, x ε a ∧ R y x := by
  have ⟨f, w, _, q⟩ := h
  obtain ⟨c, hc⟩ := ZF.repl f w (fun _ => a) a (fun x hx => by
    obtain ⟨y, hy, u⟩ := k x hx; exact ⟨y, (q _).mp hy, fun z hz => u z ((q (cons z (cons x fun _ => a))).mpr hz)⟩)
  refine isS_sub c ?_ (show Df true fun v : ℕ → U => ∃ x, x ε a ∧ R (v 0) x from ?_)
  · rintro y ⟨x, hx, hy⟩
    obtain ⟨z, hz, r⟩ := hc x hx
    rw [(k x hx).unique hy ((q (cons z (cons x fun _ => a))).mpr r)]; exact hz
  · refine Df.ex (Df.and (by dfn) ?_)
    exact (h.ren fun n => if n = 0 then 1 else 0).congr fun _ => Iff.rfl
theorem isS_im (a : U) {F : U → U} (h : D2 fun y x => y = F x) : isS fun y => ∃ x, x ε a ∧ y = F x :=
  isS_rep a h fun x _ => ⟨F x, rfl, fun _ e => e⟩

def sb (a b : U) : Prop := ∀ x, x ε a → x ε b
noncomputable def pr (a b : U) : U := mk fun x => x = a ∨ x = b
noncomputable def un (a : U) : U := mk fun x => ∃ y, y ε a ∧ x ε y
noncomputable def pw (a : U) : U := mk fun x => sb x a
noncomputable def sg (a : U) : U := pr a a
noncomputable def uni (a b : U) : U := un (pr a b)
noncomputable def cap (a b : U) : U := mk fun x => x ε a ∧ x ε b
noncomputable def op (a b : U) : U := pr (sg a) (pr a b)
noncomputable def su (a : U) : U := uni a (sg a)
theorem Df.sb' : Df false fun v : ℕ → U => sb (v 0) (v 1) := by unfold sb; dfn
theorem Dt.pr' : Dt false fun v : ℕ → U => pr (v 0) (v 1) := by unfold pr; dfn
theorem Dt.un' : Dt false fun v : ℕ → U => un (v 0) := by unfold un; dfn
theorem Dt.cap' : Dt false fun v : ℕ → U => cap (v 0) (v 1) := by unfold cap; dfn
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Df.s2 Df.sb')
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s2 Dt.pr')
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s1 Dt.un')
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s2 Dt.cap')
theorem Dt.pw' : Dt false fun v : ℕ → U => pw (v 0) := by unfold pw; dfn
theorem Dt.sg' : Dt false fun v : ℕ → U => sg (v 0) := by unfold sg; dfn
theorem Dt.uni' : Dt false fun v : ℕ → U => uni (v 0) (v 1) := by unfold uni; dfn
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s1 Dt.pw')
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s1 Dt.sg')
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s2 Dt.uni')
theorem Dt.op' : Dt false fun v : ℕ → U => op (v 0) (v 1) := by unfold op; dfn
theorem Dt.su' : Dt false fun v : ℕ → U => su (v 0) := by unfold su; dfn
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s2 Dt.op')
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s1 Dt.su')

@[simp] theorem mem_pr {a b x : U} : x ε pr a b ↔ x = a ∨ x = b :=
  mem_mk (let ⟨c, h, k⟩ := ZF.pair a b; isS_sub c (by rintro x (rfl | rfl) <;> assumption) (by dfn))
@[simp] theorem mem_un {a x : U} : x ε un a ↔ ∃ y, y ε a ∧ x ε y :=
  mem_mk (let ⟨c, h⟩ := ZF.union a; isS_sub c (fun x ⟨y, k, l⟩ => h x y l k) (by dfn))
@[simp] theorem mem_pw {a x : U} : x ε pw a ↔ sb x a := mem_mk (let ⟨c, h⟩ := ZF.power a; isS_sub c h (by dfn))
@[simp] theorem mem_sg {a x : U} : x ε sg a ↔ x = a := by simp [sg]
@[simp] theorem mem_uni {a b x : U} : x ε uni a b ↔ x ε a ∨ x ε b := by simp [uni]
@[simp] theorem mem_cap {a b x : U} : x ε cap a b ↔ x ε a ∧ x ε b := mem_mk (isS_sep a (by dfn))
@[simp] theorem mem_su {a x : U} : x ε su a ↔ x ε a ∨ x = a := by simp [su]
theorem sg_inj {a b : U} (h : sg a = sg b) : a = b := by have : a ε sg b := h ▸ mem_sg.mpr rfl; simpa using this
theorem pr_inj {a b c : U} (h : pr a b = pr a c) : b = c := by
  have h1 : b ε pr a c := h ▸ mem_pr.mpr (.inr rfl)
  have h2 : c ε pr a b := h ▸ mem_pr.mpr (.inr rfl)
  rw [mem_pr] at h1 h2
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · rw [h1, h2]
    · exact h2.symm
  · exact h1
@[simp] theorem op_inj {a b c d : U} : op a b = op c d ↔ a = c ∧ b = d := by
  refine ⟨fun h => ?_, fun ⟨h, k⟩ => by rw [h, k]⟩
  have ac : a = c := by
    have h1 : sg a ε op c d := h ▸ mem_pr.mpr (.inl rfl)
    rcases mem_pr.mp h1 with h1 | h1
    · exact sg_inj h1
    · have : c ε sg a := h1 ▸ mem_pr.mpr (.inl rfl)
      exact (mem_sg.mp this).symm
  subst ac
  refine ⟨rfl, ?_⟩
  have := pr_inj h
  exact pr_inj this
theorem sb_ext {a b : U} (h : sb a b) (k : sb b a) : a = b := ext fun x => ⟨h x, k x⟩
/-- the separated part of a set -/
theorem mem_sep {a : U} {P : U → Prop} (h : D1 P) {x : U} : x ε mk (fun x => x ε a ∧ P x) ↔ x ε a ∧ P x := mem_mk (isS_sep a h)
/-- product of two sets -/
noncomputable def prod (a b : U) : U := mk fun p => ∃ x y, x ε a ∧ y ε b ∧ p = op x y
theorem op_pw {a x y : U} (hx : x ε a) (hy : y ε a) : op x y ε pw (pw a) := by
  simp only [mem_pw]; intro z hz; rw [mem_pw]; intro t ht
  rcases mem_pr.mp hz with rfl | rfl
  · rw [mem_sg.mp ht]; exact hx
  · rcases mem_pr.mp ht with rfl | rfl <;> assumption
theorem mem_prod {a b p : U} : p ε prod a b ↔ ∃ x y, x ε a ∧ y ε b ∧ p = op x y :=
  mem_mk (isS_sub (pw (pw (uni a b))) (by rintro p ⟨x, y, hx, hy, rfl⟩; exact op_pw (by simp [hx]) (by simp [hy])) (by dfn))
@[simp] theorem op_prod {a b x y : U} : op x y ε prod a b ↔ x ε a ∧ y ε b := by
  rw [mem_prod]; constructor
  · rintro ⟨x', y', h, k, e⟩; obtain ⟨rfl, rfl⟩ := op_inj.mp e; exact ⟨h, k⟩
  · exact fun h => ⟨x, y, h.1, h.2, rfl⟩
theorem Dt.prod' : Dt false fun v : ℕ → U => prod (v 0) (v 1) := by unfold prod; dfn
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s2 Dt.prod')

/-! ### ω -/
theorem no_self (a : U) : ¬ a ε a := fun h => by
  obtain ⟨y, hy, k⟩ := ZF.found (sg a) a (by simp)
  rw [mem_sg] at hy; subst hy; exact k y h (by simp)
theorem no_two {a b : U} (h : a ε b) : ¬ b ε a := fun h' => by
  obtain ⟨y, hy, k⟩ := ZF.found (pr a b) a (by simp)
  rcases mem_pr.mp hy with rfl | rfl
  · exact k b h' (by simp)
  · exact k a h (by simp)
theorem su_inj {a b : U} (h : su a = su b) : a = b := by
  have h1 : a ε su b := h ▸ (by simp); have h2 : b ε su a := h ▸ (by simp)
  rw [mem_su] at h1 h2
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · exact absurd h2 (no_two h1)
    · exact h2.symm
  · exact h1
theorem su_ne (a : U) : su a ≠ emp := fun h => nmem_emp a (h ▸ by simp)
def ind (I : U) : Prop := emp ε I ∧ ∀ x, x ε I → su x ε I
noncomputable def om : U := mk fun n => ∀ I, ind I → n ε I
theorem Df.ind' : Df false fun v : ℕ → U => ind (v 0) := by unfold ind; dfn
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Df.s1 Df.ind')
theorem Dt.om {b} : Dt b fun _ : ℕ → U => om := Dt.s0 (by unfold ZR.om; dfn)
macro_rules | `(tactic| dstep) => `(tactic| with_reducible exact Dt.om)
theorem ex_ind : ∃ I : U, ind I := by
  obtain ⟨a, ⟨e, he, h⟩, k⟩ := ZF.inf (U := U)
  refine ⟨a, eq_emp.mpr h ▸ he, fun x hx => ?_⟩
  obtain ⟨y, hy, l⟩ := k x hx
  have : su x = y := ext fun z => by rw [l, mem_su]
  exact this ▸ hy
theorem mem_om {n : U} : n ε om ↔ ∀ I, ind I → n ε I :=
  mem_mk (let ⟨I, h⟩ := ex_ind (U := U); isS_sub I (fun _ k => k I h) (by dfn))
@[simp] theorem zero_om : (emp : U) ε om := mem_om.mpr fun _ h => h.1
theorem su_om {n : U} (h : n ε om) : su n ε om := mem_om.mpr fun I k => k.2 _ (mem_om.mp h I k)
theorem om_ind {P : U → Prop} (d : D1 P) (z : P emp) (s : ∀ n, n ε om → P n → P (su n)) : ∀ n, n ε om → P n := by
  intro n hn
  have := mem_om.mp hn (mk fun x => x ε om ∧ P x) ⟨(mem_sep d).mpr ⟨zero_om, z⟩, fun x hx => by
    rw [mem_sep d] at hx ⊢; exact ⟨su_om hx.1, s x hx.1 hx.2⟩⟩
  exact ((mem_sep d).mp this).2
theorem om_cases {n : U} (h : n ε om) : n = emp ∨ ∃ m, m ε om ∧ n = su m :=
  om_ind (P := fun n => n = emp ∨ ∃ m, m ε om ∧ n = su m) (by dfn) (.inl rfl) (fun n h _ => .inr ⟨n, h, rfl⟩) n h

/-! ### Transitive closure and ∈-induction -/
def trn (t : U) : Prop := ∀ x, x ε t → sb x t
theorem Df.trn' : Df false fun v : ℕ → U => trn (v 0) := by unfold trn; dfn
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Df.s1 Df.trn')
def It (x n y : U) : Prop := ∃ f, op n y ε f ∧ ∀ m z, op m z ε f → (m = emp ∧ z = x) ∨ ∃ m' z', m = su m' ∧ z = un z' ∧ op m' z' ε f
theorem ex_trn (x : U) : ∃ t : U, trn t ∧ sb x t := by
  have dI : Df true fun v : ℕ → U => It x (v 0) (v 1) := by unfold It; dfn
  have dJ : Df true fun v : ℕ → U => It x (v 1) (v 0) := (dI.ren fun n => if n = 0 then 1 else 0).congr fun _ => Iff.rfl
  have key : ∀ n, n ε om → ∃ y, It x n y ∧ ∀ y', It x n y' → y' = y := by
    refine om_ind (P := fun n => ∃ y, It x n y ∧ ∀ y', It x n y' → y' = y) ?_ ?_ ?_
    · refine Df.ex (Df.and dJ (Df.all (Df.imp ?_ (by dfn))))
      exact (dI.ren fun n => if n = 0 then 2 else 0).congr fun _ => Iff.rfl
    · refine ⟨x, ⟨sg (op emp x), by simp, fun m z h => ?_⟩, ?_⟩
      · left; exact op_inj.mp (mem_sg.mp h)
      · rintro y ⟨f, h, k⟩
        rcases k _ _ h with h | ⟨m, z, e, _⟩
        · exact h.2
        · exact absurd e.symm (su_ne m)
    · rintro n hn ⟨y, ⟨f, h, k⟩, u⟩
      refine ⟨un y, ⟨uni f (sg (op (su n) (un y))), by simp, fun m z hz => ?_⟩, ?_⟩
      · rw [mem_uni, mem_sg] at hz
        rcases hz with hz | hz
        · rcases k _ _ hz with q | ⟨m', z', a, b, c⟩
          · exact .inl q
          · exact .inr ⟨m', z', a, b, by simp [c]⟩
        · obtain ⟨rfl, rfl⟩ := op_inj.mp hz
          exact .inr ⟨n, y, rfl, rfl, by simp [h]⟩
      · rintro y' ⟨f', h', k'⟩
        rcases k' _ _ h' with q | ⟨m', z', a, b, c⟩
        · exact absurd q.1 (su_ne n)
        · rw [b, u z' ⟨f', su_inj a ▸ c, k'⟩]
  have S := isS_rep om dJ fun n hn => let ⟨y, a, b⟩ := key n hn; ⟨y, a, b⟩
  refine ⟨un (mk fun y => ∃ n, n ε om ∧ It x n y), ?_, ?_⟩
  · intro z hz w hw
    rw [mem_un] at hz ⊢
    obtain ⟨y, hy, zy⟩ := hz
    obtain ⟨n, hn, f, h, k⟩ := (mem_mk S).mp hy
    refine ⟨un y, (mem_mk S).mpr ⟨su n, su_om hn, uni f (sg (op (su n) (un y))), by simp, fun m z hz => ?_⟩, mem_un.mpr ⟨z, zy, hw⟩⟩
    rw [mem_uni, mem_sg] at hz
    rcases hz with hz | hz
    · rcases k _ _ hz with q | ⟨m', z', a, b, c⟩
      · exact .inl q
      · exact .inr ⟨m', z', a, b, by simp [c]⟩
    · obtain ⟨rfl, rfl⟩ := op_inj.mp hz
      exact .inr ⟨n, y, rfl, rfl, by simp [h]⟩
  · intro z hz
    rw [mem_un]
    exact ⟨x, (mem_mk S).mpr ⟨emp, zero_om, sg (op emp x), by simp, fun m z h => .inl (op_inj.mp (mem_sg.mp h))⟩, hz⟩
theorem ep_ind {P : U → Prop} (d : D1 P) (h : ∀ x, (∀ y, y ε x → P y) → P x) (x : U) : P x := by
  by_contra q
  obtain ⟨t, ht, k⟩ := ex_trn (sg x)
  have d' : D1 fun x => ¬ P x := d.neg
  obtain ⟨y, hy, m⟩ := ZF.found (mk fun z => z ε t ∧ ¬ P z) x ((mem_sep d').mpr ⟨k x (by simp), q⟩)
  rw [mem_sep d'] at hy
  refine hy.2 (h y fun z hz => ?_)
  by_contra r
  exact m z hz ((mem_sep d').mpr ⟨ht y hy.1 z hz, r⟩)

/-! ### Recursion on membership: F x = G x {F y : y ∈ x} -/
variable (G : U → U → U)
/-- f is an attempt -/
def Att (f : U) : Prop := ∀ x y, op x y ε f → ∃ s, y = G x s ∧ (∀ z, z ε s ↔ ∃ t, t ε x ∧ op t z ε f) ∧ ∀ t, t ε x → ∃ z, op t z ε f
def Rc (x y : U) : Prop := ∃ f, Att G f ∧ op x y ε f
noncomputable def rc (x : U) : U := un (mk fun y => Rc G x y)
theorem Df.rcR {b} {G : (ℕ → U) → U → U → U} (h : Dt b fun v => G (fun n => v (n+2)) (v 0) (v 1)) :
    Df b fun v => Rc (G fun n => v (n+2)) (v 0) (v 1) := by
  have h' : Dt b fun v => G (fun n => v (n+6)) (v 2) (v 0) := (h.ren fun | 0 => 0 | 1 => 3 | 2 => 1 | n+3 => n+7).congr fun _ => Iff.rfl
  unfold Rc Att; dfn
theorem Dt.rc {b} {G : (ℕ → U) → U → U → U} {t : (ℕ → U) → U} (h : Dt b fun v => G (fun n => v (n+2)) (v 0) (v 1)) (ht : Dt b t) :
    Dt b fun v => rc (G v) (t v) := by
  have k : Dt b fun v => ZR.rc (G fun n => v (n+1)) (v 0) := by
    unfold ZR.rc
    refine Dt.s1 Dt.un' (Dt.mk (((Df.rcR h).ren (fun | 0 => 1 | 1 => 0 | n+2 => n+2)).congr fun _ => Iff.rfl))
  have := k.sub (fun | 0 => fun v => v 0 | 1 => fun v => t fun n => v (n+1) | n+2 => fun v => v (n+1))
    (by intro n; match n with | 0 => exact Dt.var _ | 1 => exact ht.shift | n+2 => exact Dt.var _)
  exact this.congr fun _ => Iff.rfl
variable {G} (hG : Df true fun v : ℕ → U => v 0 = G (v 1) (v 2))
include hG
theorem Rc_D : D2 fun y x => Rc G x y := (Df.rcR (G := fun _ => G) hG).ren (fun | 0 => 1 | _ => 0) |>.congr fun _ => Iff.rfl
theorem att_un {f g : U} (hf : Att G f) (hg : Att G g) : ∀ x y y', op x y ε f → op x y' ε g → y = y' := by
  refine ep_ind (P := fun x => ∀ y y', op x y ε f → op x y' ε g → y = y') (by dfn) ?_
  intro x ih y y' h h'
  obtain ⟨s, e, a, b⟩ := hf _ _ h; obtain ⟨s', e', a', b'⟩ := hg _ _ h'
  have : s = s' := ext fun z => by
    rw [a, a']; constructor
    · rintro ⟨t, ht, k⟩; obtain ⟨z', k'⟩ := b' t ht; rw [ih t ht _ _ k k']; exact ⟨t, ht, k'⟩
    · rintro ⟨t, ht, k⟩; obtain ⟨z', k'⟩ := b t ht; rw [← ih t ht _ _ k' k]; exact ⟨t, ht, k'⟩
  rw [e, e', this]
theorem Rc_un {x y y'} (h : Rc G x y) (h' : Rc G x y') : y = y' := let ⟨_, a, b⟩ := h; let ⟨_, a', b'⟩ := h'; att_un hG a a' x y y' b b'
theorem Rc_ex : ∀ x, ∃ y, Rc G x y := by
  have dR := Rc_D hG
  have dA : D1 (Att G) := by unfold Att; exact (show Df true fun v : ℕ → U => _ by
    have h' : Dt true fun v : ℕ → U => G (v 2) (v 0) := (hG.ren fun | 0 => 0 | 1 => 3 | _ => 1).congr fun _ => Iff.rfl
    dfn)
  refine ep_ind (P := fun x => ∃ y, Rc G x y) (Df.ex (dR.ren fun | 0 => 0 | _ => 1)) ?_
  intro x ih
  -- the least attempt that contains t
  have dM : D2 fun g t => (∃ z, op t z ε g) ∧ Att G g ∧ ∀ f, Att G f → (∃ z, op t z ε f) → sb g f := by
    refine Df.and (by dfn) (Df.and (dA.ren fun _ => 0) (Df.all (Df.imp (dA.ren fun _ => 0) (by dfn))))
  have least : ∀ t, t ε x → ∃! g, (∃ z, op t z ε g) ∧ Att G g ∧ ∀ f, Att G f → (∃ z, op t z ε f) → sb g f := by
    intro t ht
    obtain ⟨y, f, hf, hy⟩ := ih t ht
    have dQ : D1 fun p => ∀ g, Att G g → (∃ z, op t z ε g) → p ε g := Df.all (Df.imp (dA.ren fun _ => 0) (by dfn))
    let g := mk fun p => p ε f ∧ ∀ g, Att G g → (∃ z, op t z ε g) → p ε g
    have mg : ∀ p, p ε g ↔ p ε f ∧ ∀ g, Att G g → (∃ z, op t z ε g) → p ε g := fun p => mem_sep dQ
    have h1 : op t y ε g := (mg _).mpr ⟨hy, fun g hg ⟨z, hz⟩ => by rw [att_un hG hf hg t y z hy hz]; exact hz⟩
    have h2 : Att G g := by
      intro a c hc
      have hc' := (mg _).mp hc
      obtain ⟨s, e, k, l⟩ := hf _ _ hc'.1
      have in_g : ∀ b z, b ε a → op b z ε f → op b z ε g := fun b z hb hz => (mg _).mpr ⟨hz, fun g' hg' q => by
        obtain ⟨_, _, _, l'⟩ := hg' _ _ (hc'.2 g' hg' q)
        obtain ⟨z', hz'⟩ := l' b hb
        rw [att_un hG hf hg' b z z' hz hz']; exact hz'⟩
      refine ⟨s, e, fun z => ?_, fun b hb => ?_⟩
      · rw [k]; exact ⟨fun ⟨b, hb, hz⟩ => ⟨b, hb, in_g b z hb hz⟩, fun ⟨b, hb, hz⟩ => ⟨b, hb, ((mg _).mp hz).1⟩⟩
      · obtain ⟨z, hz⟩ := l b hb; exact ⟨z, in_g b z hb hz⟩
    have h3 : ∀ f, Att G f → (∃ z, op t z ε f) → sb g f := fun f' hf' q p hp => ((mg p).mp hp).2 f' hf' q
    exact ⟨g, ⟨⟨y, h1⟩, h2, h3⟩, fun g' ⟨a, b, c⟩ => sb_ext (c g h2 ⟨y, h1⟩) (h3 g' b a)⟩
  have S := isS_rep x dM least
  let W := un (mk fun g => ∃ t, t ε x ∧ (∃ z, op t z ε g) ∧ Att G g ∧ ∀ f, Att G f → (∃ z, op t z ε f) → sb g f)
  have mW : ∀ p, p ε W ↔ ∃ g, (∃ t, t ε x ∧ (∃ z, op t z ε g) ∧ Att G g ∧ ∀ f, Att G f → (∃ z, op t z ε f) → sb g f) ∧ p ε g := by
    intro p; rw [mem_un]; exact exists_congr fun g => and_congr_left fun _ => mem_mk S
  have covW : ∀ t, t ε x → ∃ z, op t z ε W := fun t ht => by
    obtain ⟨g, ⟨⟨z, hz⟩, b, c⟩, _⟩ := least t ht
    exact ⟨z, (mW _).mpr ⟨g, ⟨t, ht, ⟨z, hz⟩, b, c⟩, hz⟩⟩
  have aW : Att G W := by
    intro a c hc
    obtain ⟨g, ⟨t, ht, q, hg, m⟩, hc⟩ := (mW _).mp hc
    obtain ⟨s, e, k, l⟩ := hg _ _ hc
    have inW : ∀ p, p ε g → p ε W := fun p hp => (mW _).mpr ⟨g, ⟨t, ht, q, hg, m⟩, hp⟩
    refine ⟨s, e, fun z => ?_, fun b hb => let ⟨z, hz⟩ := l b hb; ⟨z, inW _ hz⟩⟩
    rw [k]; refine ⟨fun ⟨b, hb, hz⟩ => ⟨b, hb, inW _ hz⟩, fun ⟨b, hb, hz⟩ => ⟨b, hb, ?_⟩⟩
    obtain ⟨g', ⟨_, _, _, hg', _⟩, hz⟩ := (mW _).mp hz
    obtain ⟨z', hz'⟩ := l b hb
    rw [att_un hG hg' hg b z z' hz hz']; exact hz'
  clear_value W
  have SI : isS fun z => ∃ t, t ε x ∧ op t z ε W := by
    refine isS_sub (un (un W)) ?_ (by dfn)
    rintro z ⟨t, _, h⟩
    exact mem_un.mpr ⟨pr t z, mem_un.mpr ⟨_, h, by simp [op]⟩, by simp⟩
  by_cases already : ∃ y, op x y ε W
  · obtain ⟨y, hy⟩ := already; exact ⟨y, W, aW, hy⟩
  refine ⟨G x (mk fun z => ∃ t, t ε x ∧ op t z ε W), uni W (sg (op x (G x (mk fun z => ∃ t, t ε x ∧ op t z ε W)))), ?_, by simp⟩
  intro a c hc
  rw [mem_uni, mem_sg] at hc
  rcases hc with hc | hc
  · obtain ⟨s, e, k, l⟩ := aW _ _ hc
    refine ⟨s, e, fun z => ?_, fun b hb => let ⟨z, hz⟩ := l b hb; ⟨z, by simp [hz]⟩⟩
    rw [k]; refine ⟨fun ⟨b, hb, hz⟩ => ⟨b, hb, by simp [hz]⟩, fun ⟨b, hb, hz⟩ => ⟨b, hb, ?_⟩⟩
    rw [mem_uni, mem_sg] at hz
    rcases hz with hz | hz
    · exact hz
    · obtain ⟨rfl, _⟩ := op_inj.mp hz
      obtain ⟨z', hz'⟩ := l b hb; exact absurd ⟨z', hz'⟩ already
  · obtain ⟨rfl, rfl⟩ := op_inj.mp hc
    refine ⟨_, rfl, fun z => ?_, fun b hb => let ⟨z, hz⟩ := covW b hb; ⟨z, by simp [hz]⟩⟩
    rw [mem_mk SI]; refine ⟨fun ⟨b, hb, hz⟩ => ⟨b, hb, by simp [hz]⟩, fun ⟨b, hb, hz⟩ => ⟨b, hb, ?_⟩⟩
    rw [mem_uni, mem_sg] at hz
    rcases hz with hz | hz
    · exact hz
    · obtain ⟨rfl, _⟩ := op_inj.mp hz; exact absurd hb (no_self _)
theorem rc_iff {x y} : Rc G x y ↔ y = rc G x := by
  have key : ∀ y, Rc G x y → rc G x = y := fun y h => by
    have S : isS fun y => Rc G x y := ⟨sg y, fun z => by rw [mem_sg]; exact ⟨fun e => e ▸ h, fun k => Rc_un hG k h⟩⟩
    refine ext fun z => ?_
    rw [rc, mem_un]
    exact ⟨fun ⟨y', a, b⟩ => Rc_un hG ((mem_mk S).mp a) h ▸ b, fun b => ⟨y, (mem_mk S).mpr h, b⟩⟩
  refine ⟨fun h => (key y h).symm, fun e => ?_⟩
  obtain ⟨y', h⟩ := Rc_ex hG x
  rw [e, key y' h]; exact h
theorem rc_D : D2 fun y x => y = rc G x := (Rc_D hG).congr fun v => (rc_iff hG).symm
theorem rc_eq (x : U) : rc G x = G x (mk fun z => ∃ t, t ε x ∧ z = rc G t) := by
  obtain ⟨f, hf, h⟩ := (rc_iff hG (x := x)).mpr rfl
  obtain ⟨s, e, k, l⟩ := hf _ _ h
  have : s = mk fun z => ∃ t, t ε x ∧ z = rc G t := ext fun z => by
    rw [mem_mk (isS_im x (rc_D hG)), k]
    constructor
    · rintro ⟨t, ht, hz⟩; exact ⟨t, ht, (rc_iff hG).mp ⟨f, hf, hz⟩⟩
    · rintro ⟨t, ht, rfl⟩; obtain ⟨z, hz⟩ := l t ht
      rw [(rc_iff hG).mp ⟨f, hf, hz⟩] at hz; exact ⟨t, ht, hz⟩
  rw [← this]; exact e
end ZR

/-! Part 5. Ordinals, sequences, colours and vertices. -/
namespace ZR
universe u
variable {U : Type u} [ZF U]
/-! ### Ordinals -/
def On (x : U) : Prop := trn x ∧ ∀ y, y ε x → trn y
theorem Df.On' : Df false fun v : ℕ → U => On (v 0) := by unfold On; dfn
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Df.s1 Df.On')
theorem On.mem {x y : U} (h : On x) (k : y ε x) : On y := ⟨h.2 y k, fun z hz => h.2 z (h.1 y k z hz)⟩
theorem On.tri {a b : U} (ha : On a) (hb : On b) : a ε b ∨ a = b ∨ b ε a := by
  revert ha hb; revert b
  suffices ∀ b, On b → On a → a ε b ∨ a = b ∨ b ε a from fun {b} ha hb => this b hb ha
  refine ep_ind (P := fun a => ∀ b, On b → On a → a ε b ∨ a = b ∨ b ε a) (by dfn) (fun a iha b hb ha => ?_) a
  revert hb
  refine ep_ind (P := fun b => On b → a ε b ∨ a = b ∨ b ε a) (by dfn) (fun b ihb hb => ?_) b
  by_cases h1 : a ε b; · exact .inl h1
  by_cases h2 : b ε a; · exact .inr (.inr h2)
  refine .inr (.inl (ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩))
  · rcases iha x hx b hb (ha.mem hx) with h | h | h
    · exact h
    · exact absurd (h ▸ hx) h2
    · exact absurd (ha.1 x hx b h) h2
  · rcases ihb x hx (hb.mem hx) with h | h | h
    · exact absurd (hb.1 x hx a h) h1
    · exact absurd (h ▸ hx) h1
    · exact h
theorem On.le {a b : U} (ha : On a) (hb : On b) : sb a b ∨ b ε a := by
  rcases ha.tri hb with h | h | h
  · exact .inl (hb.1 a h)
  · exact .inl (h ▸ fun _ h => h)
  · exact .inr h
theorem On.lt {a b c : U} (ha : On a) (hc : On c) (h : sb a b) (k : b ε c) : a ε c := by
  rcases ha.le hc with q | q
  · rcases ha.tri hc with r | r | r
    · exact r
    · exact absurd (h b (r ▸ k)) (no_self b)
    · exact absurd (q c r) (no_self c)
  · exact absurd (h c q) (no_two k)
theorem On.cap_eq {a b : U} (ha : On a) (hb : On b) : cap a b = a ∨ cap a b = b := by
  rcases ha.le hb with h | h
  · exact .inl (ext fun x => by simpa using h x)
  · exact .inr (ext fun x => by simpa using ha.1 b h x)
theorem On.cap_lt {a b a' b' : U} (ha : On a') (hb : On b') (h : a ε a') (k : b ε b') : cap a b ε cap a' b' := by
  have hc : On (cap a b) := by rcases (ha.mem h).cap_eq (hb.mem k) with e | e <;> rw [e]; exacts [ha.mem h, hb.mem k]
  rw [mem_cap]
  exact ⟨hc.lt ha (fun x hx => (mem_cap.mp hx).1) h, hc.lt hb (fun x hx => (mem_cap.mp hx).2) k⟩
theorem On.un {a : U} (h : ∀ x, x ε a → On x) : On (un a) := by
  have h1 : ∀ x, x ε ZR.un a → On x := fun x hx => let ⟨y, hy, k⟩ := mem_un.mp hx; (h y hy).mem k
  exact ⟨fun x hx z hz => let ⟨y, hy, k⟩ := mem_un.mp hx; mem_un.mpr ⟨y, hy, (h y hy).1 x k z hz⟩, fun x hx => (h1 x hx).1⟩
theorem On.su {a : U} (h : On a) : On (su a) := by
  refine ⟨fun x hx z hz => ?_, fun x hx => ?_⟩ <;> rw [mem_su] at *
  · rcases hx with hx | rfl; exacts [.inl (h.1 x hx z hz), .inl hz]
  · rcases hx with hx | rfl; exacts [h.2 x hx, h.1]
theorem On.emp : On (emp : U) := ⟨fun x h => absurd h (nmem_emp x), fun x h => absurd h (nmem_emp x)⟩
theorem om_On {n : U} (h : n ε om) : On n := om_ind (P := On) (by dfn) On.emp (fun _ _ h => h.su) n h
theorem om_trn : trn (om : U) := by
  refine fun n hn => om_ind (P := fun n => sb n om) (by dfn) (fun x h => absurd h (nmem_emp x)) (fun n hn h x hx => ?_) n hn
  rcases mem_su.mp hx with hx | rfl; exacts [h x hx, hn]
theorem On_om : On (om : U) := ⟨om_trn, fun _ h => (om_On h).1⟩
theorem zero_su {n : U} (h : n ε om) : emp ε su n := by
  refine om_ind (P := fun n => emp ε su n) (by dfn) (by simp) (fun n _ h => ?_) n h
  rw [mem_su]; exact .inl h
theorem om_strong {P : U → Prop} (d : D1 P) (h : ∀ n, n ε om → (∀ m, m ε n → P m) → P n) (n : U) (hn : n ε om) : P n :=
  ep_ind (P := fun n => n ε om → P n) (Df.imp (by dfn) d) (fun n ih hn => h n hn fun m hm => ih m hm (om_trn n hn m hm)) n hn
theorem su_sb {m n : U} (hn : On n) (h : m ε n) : sb (su m) n := fun x hx => by
  rcases mem_su.mp hx with hx | rfl; exacts [hn.1 m h x hx, h]
theorem om_max {m n : U} (hm : m ε om) (hn : n ε om) : uni m n ε om := by
  rcases (om_On hm).le (om_On hn) with h | h
  · rwa [show uni m n = n from ext fun x => by simpa using h x]
  · rwa [show uni m n = m from ext fun x => by simpa using (om_On hm).1 n h x]

/-! ### Pairs and functions -/
noncomputable def fst (p : U) : U := un (mk fun a => ∃ b, p = op a b)
noncomputable def snd (p : U) : U := un (mk fun b => ∃ a, p = op a b)
noncomputable def app (f x : U) : U := un (mk fun y => op x y ε f)
theorem Dt.fst' : Dt false fun v : ℕ → U => fst (v 0) := by unfold fst; dfn
theorem Dt.snd' : Dt false fun v : ℕ → U => snd (v 0) := by unfold snd; dfn
theorem Dt.app' : Dt false fun v : ℕ → U => app (v 0) (v 1) := by unfold app; dfn
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s1 Dt.fst')
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s1 Dt.snd')
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s2 Dt.app')
theorem un_the {P : U → Prop} {y : U} (h : P y) (u : ∀ z, P z → z = y) : un (mk P) = y := by
  have S : isS P := ⟨sg y, fun z => by rw [mem_sg]; exact ⟨fun e => e ▸ h, u z⟩⟩
  refine ext fun x => ?_
  rw [mem_un]
  exact ⟨fun ⟨z, a, b⟩ => u z ((mem_mk S).mp a) ▸ b, fun b => ⟨y, (mem_mk S).mpr h, b⟩⟩
@[simp] theorem fst_op (a b : U) : fst (op a b) = a := un_the ⟨b, rfl⟩ fun z ⟨c, e⟩ => (op_inj.mp e).1.symm
@[simp] theorem snd_op (a b : U) : snd (op a b) = b := un_the ⟨a, rfl⟩ fun z ⟨c, e⟩ => (op_inj.mp e).2.symm
/-- f is a function from a to c -/
def Fn (a c f : U) : Prop := (∀ p, p ε f → ∃ x y, x ε a ∧ y ε c ∧ p = op x y) ∧ (∀ x, x ε a → ∃ y, op x y ε f) ∧ ∀ x y y', op x y ε f → op x y' ε f → y = y'
theorem Df.Fn' : Df false fun v : ℕ → U => Fn (v 0) (v 1) (v 2) := by unfold Fn; dfn
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Df.s3 Df.Fn')
theorem Fn.ap {a c f x y : U} (h : Fn a c f) (k : op x y ε f) : app f x = y := un_the k fun z hz => h.2.2 x z y hz k
theorem Fn.dom {a c f x y : U} (h : Fn a c f) (k : op x y ε f) : x ε a ∧ y ε c := by
  obtain ⟨x', y', hx, hy, e⟩ := h.1 _ k; obtain ⟨rfl, rfl⟩ := op_inj.mp e; exact ⟨hx, hy⟩
theorem Fn.op {a c f x : U} (h : Fn a c f) (k : x ε a) : op x (app f x) ε f := by obtain ⟨y, hy⟩ := h.2.1 x k; rw [h.ap hy]; exact hy
theorem Fn.mem {a c f x : U} (h : Fn a c f) (k : x ε a) : app f x ε c := (h.dom (h.op k)).2
theorem Fn.ext {a c f g : U} (h : Fn a c f) (k : Fn a c g) (e : ∀ x, x ε a → app f x = app g x) : f = g := by
  have one : ∀ {f g : U}, Fn a c f → Fn a c g → (∀ x, x ε a → app f x = app g x) → sb f g := by
    intro f g h k e p hp; obtain ⟨x, y, hx, hy, rfl⟩ := h.1 p hp
    rw [← h.ap hp, e x hx]; exact k.op hx
  exact sb_ext (one h k e) (one k h fun x hx => (e x hx).symm)
theorem lam {F : U → U} (d : Df true fun v : ℕ → U => v 0 = F (v 1)) {a c : U} (h : ∀ x, x ε a → F x ε c) :
    Fn a c (mk fun p => ∃ x, x ε a ∧ p = ZR.op x (F x)) ∧ ∀ x, x ε a → app (mk fun p => ∃ x, x ε a ∧ p = ZR.op x (F x)) x = F x := by
  have d1 : Dt true fun v : ℕ → U => F (v 0) := d
  have S : isS fun p => ∃ x, x ε a ∧ p = ZR.op x (F x) := isS_im a (Dt.s2 Dt.op' (Dt.var 0) d1)
  have m : ∀ x y, ZR.op x y ε mk (fun p => ∃ x, x ε a ∧ p = ZR.op x (F x)) ↔ x ε a ∧ y = F x := fun x y => by
    rw [mem_mk S]; constructor
    · rintro ⟨x', hx, e⟩; obtain ⟨rfl, rfl⟩ := op_inj.mp e; exact ⟨hx, rfl⟩
    · rintro ⟨hx, rfl⟩; exact ⟨x, hx, rfl⟩
  have f : Fn a c (mk fun p => ∃ x, x ε a ∧ p = ZR.op x (F x)) := by
    refine ⟨fun p hp => ?_, fun x hx => ⟨F x, (m _ _).mpr ⟨hx, rfl⟩⟩, fun x y y' h k => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := (mem_mk S).mp hp; exact ⟨x, _, hx, h x hx, rfl⟩
    · rw [((m _ _).mp h).2, ((m _ _).mp k).2]
  exact ⟨f, fun x hx => f.ap ((m _ _).mpr ⟨hx, rfl⟩)⟩

/-! ### Strictly increasing sequences -/
variable (L : U)
def Sq (v : U) : Prop := Fn om L v ∧ ∀ n, n ε om → app v n ε app v (su n)
def Le (v w : U) : Prop := ∀ n, n ε om → sb (app v n) (app w n)
noncomputable def sh (v : U) : U := mk fun p => ∃ n, n ε om ∧ p = op n (app v (su n))
def Cp (v w : U) : Prop := Le v (sh w) ∧ Le w (sh v)
theorem Df.Sq' : Df false fun v : ℕ → U => Sq (v 0) (v 1) := by unfold Sq; dfn
theorem Df.Le' : Df false fun v : ℕ → U => Le (v 0) (v 1) := by unfold Le; dfn
theorem Dt.sh' : Dt false fun v : ℕ → U => sh (v 0) := by unfold sh; dfn
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Df.s2 Df.Sq')
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Df.s2 Df.Le')
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s1 Dt.sh')
theorem Df.Cp' : Df false fun v : ℕ → U => Cp (v 0) (v 1) := by unfold Cp; dfn
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Df.s2 Df.Cp')
variable {L}
theorem Le.refl (v : U) : Le v v := fun _ _ _ h => h
theorem Le.trans {u v w : U} (h : Le u v) (k : Le v w) : Le u w := fun n hn x hx => k n hn x (h n hn x hx)
theorem Cp.symm {v w : U} (h : Cp v w) : Cp w v := ⟨h.2, h.1⟩
section
variable (hL : On L) {u v w x : U}
theorem sh_ap (h : Sq L v) {n : U} (hn : n ε om) : app (sh v) n = app v (su n) :=
  (lam (F := fun n => app v (su n)) (by dfn) fun n hn => h.1.mem (su_om hn)).2 n hn
theorem Sq.sh (h : Sq L v) : Sq L (sh v) :=
  ⟨(lam (F := fun n => app v (su n)) (by dfn) fun n hn => h.1.mem (su_om hn)).1, fun n hn => by
    rw [sh_ap h hn, sh_ap h (su_om hn)]; exact h.2 _ (su_om hn)⟩
include hL
theorem Sq.on (h : Sq L v) {n : U} (hn : n ε om) : On (app v n) := hL.mem (h.1.mem hn)
theorem Sq.le (h : Sq L v) : Le v (ZR.sh v) := fun n hn => by rw [sh_ap h hn]; exact (h.on hL (su_om hn)).1 _ (h.2 n hn)
theorem Le.sh (hv : Sq L v) (hw : Sq L w) (h : Le v w) : Le (ZR.sh v) (ZR.sh w) := fun n hn => by
  rw [sh_ap hv hn, sh_ap hw hn]; exact h _ (su_om hn)
theorem Le.hd (hx : Sq L x) (hu : Sq L u) (h : Le x u) : app x emp ε app (ZR.sh u) emp := by
  rw [sh_ap hu zero_om]
  exact (hx.on hL zero_om).lt (hu.on hL (su_om zero_om)) (h _ zero_om) (hu.2 _ zero_om)
theorem Sq.meet (hu : Sq L u) (hv : Sq L v) (h : Le v (ZR.sh u)) : ∃ w, Sq L w ∧ Le w u ∧ Cp v w := by
  have d : Df true fun q : ℕ → U => q 0 = cap (app u (q 1)) (app v (q 1)) := by dfn
  have mL : ∀ n, n ε om → cap (app u n) (app v n) ε L := fun n hn => by
    rcases (hu.on hL hn).cap_eq (hv.on hL hn) with e | e <;> rw [e]; exacts [hu.1.mem hn, hv.1.mem hn]
  obtain ⟨w, f, e⟩ : ∃ w, Fn om L w ∧ ∀ n, n ε om → app w n = cap (app u n) (app v n) := ⟨_, lam d mL⟩
  have hw : Sq L w := ⟨f, fun n hn => by
    rw [e n hn, e _ (su_om hn)]; exact (hu.on hL (su_om hn)).cap_lt (hv.on hL (su_om hn)) (hu.2 n hn) (hv.2 n hn)⟩
  have wv : Le w v := fun n hn x hx => by rw [e n hn, mem_cap] at hx; exact hx.2
  refine ⟨w, hw, fun n hn x hx => by rw [e n hn, mem_cap] at hx; exact hx.1, fun n hn x hx => ?_, wv.trans (hv.le hL)⟩
  rw [sh_ap hw hn, e _ (su_om hn), mem_cap]
  have a := h n hn x hx; have b := hv.le hL n hn x hx
  rw [sh_ap hu hn] at a; rw [sh_ap hv hn] at b; exact ⟨a, b⟩
end

/-! ### Colours -/
/-- all possible records with colours in W -/
noncomputable def RB (W : U) : U :=
  prod (pw (prod om W)) (prod (pw (prod om om)) (prod (pw (prod om om)) (prod (pw (prod om om)) (pw (prod om om)))))
theorem Dt.RB' : Dt false fun v : ℕ → U => RB (v 0) := by unfold RB; dfn
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s1 Dt.RB')
variable (L)
noncomputable def Gc (a s : U) : U := mk fun c => ∃ v d, c = op v d ∧ Sq L v ∧ app v emp = a ∧ sb d (RB (un s))
theorem Dt.Gc' : Dt false fun v : ℕ → U => Gc (v 0) (v 1) (v 2) := by unfold Gc; dfn
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s3 Dt.Gc')
noncomputable def Cl (a : U) : U := rc (Gc L) a
theorem Dt.Cl' : Dt false fun v : ℕ → U => Cl (v 0) (v 1) :=
  Dt.rc (G := fun v => Gc (v 0)) (t := fun v => v 1) (by dfn) (by dfn)
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s2 Dt.Cl')
/-- colours whose sequence starts below a -/
noncomputable def Wc (a : U) : U := un (mk fun z => ∃ t, t ε a ∧ z = Cl L t)
theorem Dt.Wc' : Dt false fun v : ℕ → U => Wc (v 0) (v 1) := by unfold Wc; dfn
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s2 Dt.Wc')
theorem mem_Wc {a c : U} : c ε Wc L a ↔ ∃ t, t ε a ∧ c ε Cl L t := by
  rw [Wc, mem_un]
  have S : isS fun z => ∃ t, t ε a ∧ z = Cl L t := isS_im a (by dfn)
  constructor
  · rintro ⟨y, hy, k⟩; obtain ⟨t, ht, rfl⟩ := (mem_mk S).mp hy; exact ⟨t, ht, k⟩
  · rintro ⟨t, ht, k⟩; exact ⟨_, (mem_mk S).mpr ⟨t, ht, rfl⟩, k⟩
theorem mem_Cl {a c : U} : c ε Cl L a ↔ ∃ v d, c = op v d ∧ Sq L v ∧ app v emp = a ∧ sb d (RB (Wc L a)) := by
  rw [Cl, rc_eq (by dfn)]
  have S : isS fun c => ∃ v d, c = op v d ∧ Sq L v ∧ app v emp = a ∧ sb d (RB (Wc L a)) := ?_
  · exact mem_mk S
  refine isS_sub (prod (pw (prod om L)) (pw (RB (Wc L a)))) ?_ (by dfn)
  rintro c ⟨v, d, rfl, h, _, k⟩
  rw [op_prod, mem_pw, mem_pw]
  refine ⟨fun p hp => ?_, k⟩
  obtain ⟨x, y, hx, hy, rfl⟩ := h.1.1 p hp; simp [hx, hy]
noncomputable def Co : U := Wc L L
theorem Dt.Co' : Dt false fun v : ℕ → U => Co (v 0) := by unfold Co; dfn
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s1 Dt.Co')
theorem mem_Co {c : U} : c ε Co L ↔ ∃ v d, c = op v d ∧ Sq L v ∧ sb d (RB (Wc L (app v emp))) := by
  rw [Co, mem_Wc]; constructor
  · rintro ⟨t, ht, k⟩; obtain ⟨v, d, rfl, h, e, q⟩ := (mem_Cl L).mp k; exact ⟨v, d, rfl, h, e ▸ q⟩
  · rintro ⟨v, d, rfl, h, q⟩; exact ⟨_, h.1.mem zero_om, (mem_Cl L).mpr ⟨v, d, rfl, h, rfl, q⟩⟩
theorem Co_low {c a : U} (h : c ε Co L) (k : app (fst c) emp ε a) : c ε Wc L a := by
  obtain ⟨v, d, rfl, h, q⟩ := (mem_Co L).mp h
  rw [fst_op] at k; exact (mem_Wc L).mpr ⟨_, k, (mem_Cl L).mpr ⟨v, d, rfl, h, rfl, q⟩⟩

/-! ### Vertices -/
noncomputable def st (x : U) : U := fst x
noncomputable def co (x : U) : U := fst (snd x)
noncomputable def nb (x : U) : U := snd (snd x)
noncomputable def sq (x : U) : U := fst (co x)
theorem Dt.st' : Dt false fun v : ℕ → U => st (v 0) := by unfold st; dfn
theorem Dt.co' : Dt false fun v : ℕ → U => co (v 0) := by unfold co; dfn
theorem Dt.nb' : Dt false fun v : ℕ → U => nb (v 0) := by unfold nb; dfn
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s1 Dt.st')
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s1 Dt.co')
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s1 Dt.nb')
theorem Dt.sq' : Dt false fun v : ℕ → U => sq (v 0) := by unfold sq; dfn
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s1 Dt.sq')
noncomputable def Gv (n s : U) : U := mk fun x => ∃ c N, x = op n (op c N) ∧ c ε Co L ∧ sb N (un s) ∧ ∀ y, y ε N → Cp (sq y) (fst c)
theorem Dt.Gv' : Dt false fun v : ℕ → U => Gv (v 0) (v 1) (v 2) := by unfold Gv; dfn
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s3 Dt.Gv')
noncomputable def Vt (n : U) : U := rc (Gv L) n
theorem Dt.Vt' : Dt false fun v : ℕ → U => Vt (v 0) (v 1) :=
  Dt.rc (G := fun v => Gv (v 0)) (t := fun v => v 1) (by dfn) (by dfn)
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s2 Dt.Vt')
noncomputable def V : U := un (mk fun z => ∃ n, n ε om ∧ z = Vt L n)
theorem Dt.V' : Dt false fun v : ℕ → U => V (v 0) := by unfold V; dfn
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s1 Dt.V')
theorem mem_im {a x : U} {F : U → U} (d : D2 fun y x => y = F x) : x ε un (mk fun z => ∃ n, n ε a ∧ z = F n) ↔ ∃ n, n ε a ∧ x ε F n := by
  rw [mem_un]; constructor
  · rintro ⟨y, hy, k⟩; obtain ⟨t, ht, rfl⟩ := (mem_mk (isS_im a d)).mp hy; exact ⟨t, ht, k⟩
  · rintro ⟨t, ht, k⟩; exact ⟨_, (mem_mk (isS_im a d)).mpr ⟨t, ht, rfl⟩, k⟩
theorem mem_V' {x : U} : x ε V L ↔ ∃ n, n ε om ∧ x ε Vt L n := mem_im (by dfn)
theorem mem_Vt {n x : U} : x ε Vt L n ↔ ∃ c N, x = op n (op c N) ∧ c ε Co L ∧ (∀ y, y ε N → ∃ m, m ε n ∧ y ε Vt L m) ∧ ∀ y, y ε N → Cp (sq y) (fst c) := by
  rw [Vt, rc_eq (by dfn)]
  have e : ∀ N, sb N (un (mk fun z => ∃ t, t ε n ∧ z = rc (Gv L) t)) ↔ ∀ y, y ε N → ∃ m, m ε n ∧ y ε Vt L m :=
    fun N => forall_congr' fun y => imp_congr_right fun _ => mem_im (F := Vt L) (by dfn)
  have S : isS fun x => ∃ c N, x = op n (op c N) ∧ c ε Co L ∧ sb N (un (mk fun z => ∃ t, t ε n ∧ z = Vt L t)) ∧ ∀ y, y ε N → Cp (sq y) (fst c) := by
    refine isS_sub (prod (sg n) (prod (Co L) (pw (un (mk fun z => ∃ t, t ε n ∧ z = Vt L t))))) ?_ (by dfn)
    rintro x ⟨c, N, rfl, h, k, _⟩; simp [h, k]
  refine (mem_mk S).trans (exists_congr fun c => exists_congr fun N => and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ => e N)
theorem st_Vt {n x : U} (h : x ε Vt L n) : st x = n := by obtain ⟨c, N, rfl, _⟩ := (mem_Vt L).mp h; simp [st]
theorem mem_V {n c N : U} : op n (op c N) ε V L ↔ n ε om ∧ c ε Co L ∧ ∀ y, y ε N → y ε V L ∧ st y ε n ∧ Cp (sq y) (fst c) := by
  rw [mem_V']; constructor
  · rintro ⟨m, hm, h⟩
    obtain ⟨c', N', e, a, b, d⟩ := (mem_Vt L).mp h
    simp only [op_inj] at e; obtain ⟨rfl, rfl, rfl⟩ := e
    refine ⟨hm, a, fun y hy => ?_⟩
    obtain ⟨k, hk, q⟩ := b y hy
    exact ⟨(mem_V' L).mpr ⟨k, om_trn _ hm k hk, q⟩, by rw [st_Vt L q]; exact hk, d y hy⟩
  · rintro ⟨hn, hc, h⟩
    refine ⟨n, hn, (mem_Vt L).mpr ⟨c, N, rfl, hc, fun y hy => ?_, fun y hy => (h y hy).2.2⟩⟩
    obtain ⟨k, hk, q⟩ := (mem_V' L).mp (h y hy).1
    exact ⟨k, by have := (h y hy).2.1; rwa [st_Vt L q] at this, q⟩
variable {L} {x y : U}
theorem V_eta (h : x ε V L) : x = op (st x) (op (co x) (nb x)) := by
  obtain ⟨n, _, k⟩ := (mem_V' L).mp h; obtain ⟨c, N, rfl, _⟩ := (mem_Vt L).mp k; simp [st, co, nb]
theorem V_st (h : x ε V L) : st x ε om := by rw [V_eta h] at h; exact ((mem_V L).mp h).1
theorem V_co (h : x ε V L) : co x ε Co L := by rw [V_eta h] at h; exact ((mem_V L).mp h).2.1
theorem V_nb (h : x ε V L) (k : y ε nb x) : y ε V L ∧ st y ε st x ∧ Cp (sq y) (sq x) := by rw [V_eta h] at h; exact ((mem_V L).mp h).2.2 y k
theorem V_sq (h : x ε V L) : Sq L (sq x) := by obtain ⟨v, d, e, k, _⟩ := (mem_Co L).mp (V_co h); rw [sq, e, fst_op]; exact k
theorem V_ext (h : x ε V L) (k : y ε V L) (a : st x = st y) (b : co x = co y) (c : nb x = nb y) : x = y := by rw [V_eta h, V_eta k, a, b, c]
@[simp] theorem st_op (n c N : U) : st (op n (op c N)) = n := by simp [st]
@[simp] theorem co_op (n c N : U) : co (op n (op c N)) = c := by simp [co]
@[simp] theorem nb_op (n c N : U) : nb (op n (op c N)) = N := by simp [nb]
/-- a vertex does not contain ∅, and ∅ is not a vertex -/
theorem V_mark (h : x ε V L) : ¬ emp ε x := by
  rw [V_eta h]; intro k
  rcases mem_pr.mp k with e | e
  · exact nmem_emp _ (e ▸ mem_sg.mpr rfl)
  · exact nmem_emp _ (e ▸ mem_pr.mpr (.inl rfl))
theorem emp_V : ¬ (emp : U) ε V L := fun h => by
  have := V_eta h; exact eq_emp.mp this.symm (sg (st emp)) (mem_pr.mpr (.inl rfl))
def adj (x y : U) : Prop := y ε nb x ∨ x ε nb y
theorem Df.adj' : Df false fun v : ℕ → U => adj (v 0) (v 1) := by unfold adj; dfn
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Df.s2 Df.adj')
theorem adj_cp (hx : x ε V L) (hy : y ε V L) (h : adj x y) : Cp (sq x) (sq y) :=
  h.elim (fun h => (V_nb hx h).2.2.symm) fun h => (V_nb hy h).2.2
end ZR

/-! Part 6. Homogeneity of the graph, inside the model. -/
namespace ZR
universe u
variable {U : Type u} [ZF U]
theorem op_un {R x y : U} (h : op x y ε R) : x ε un (un R) ∧ y ε un (un R) := by
  simp only [mem_un]
  exact ⟨⟨pr x y, ⟨_, h, by simp [op]⟩, by simp⟩, ⟨pr x y, ⟨_, h, by simp [op]⟩, by simp⟩⟩
theorem isS_im' (a : U) {P : U → Prop} {F : U → U} (hP : D1 P) (h : D2 fun y x => y = F x) : isS fun y => ∃ x, x ε a ∧ P x ∧ y = F x := by
  refine isS_sub (mk fun y => ∃ x, x ε a ∧ y = F x) (fun y ⟨x, a, _, c⟩ => (mem_mk (isS_im _ h)).mpr ⟨x, a, c⟩) ?_
  refine Df.ex (Df.and (by dfn) (Df.and (hP.ren fun _ => 0) ?_))
  exact (h.ren fun | 0 => 1 | _ => 0).congr fun _ => Iff.rfl
noncomputable def iv (R : U) : U := mk fun p => ∃ x y, p = op y x ∧ op x y ε R
theorem Dt.iv' : Dt false fun v : ℕ → U => iv (v 0) := by unfold iv; dfn
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s1 Dt.iv')
theorem mem_iv {R p : U} : p ε iv R ↔ ∃ x y, p = op y x ∧ op x y ε R :=
  mem_mk (isS_sub (prod (un (un R)) (un (un R))) (by rintro p ⟨x, y, rfl, h⟩; exact op_prod.mpr ⟨(op_un h).2, (op_un h).1⟩) (by dfn))
@[simp] theorem op_iv {R x y : U} : op y x ε iv R ↔ op x y ε R := by
  rw [mem_iv]; exact ⟨fun ⟨x', y', e, h⟩ => by obtain ⟨rfl, rfl⟩ := op_inj.mp e; exact h, fun h => ⟨x, y, rfl, h⟩⟩
variable (L : U)
/-- a partial isomorphism of the coloured graph -/
def PIs (R : U) : Prop := (∀ p, p ε R → ∃ x y, x ε V L ∧ y ε V L ∧ p = op x y) ∧
  ∀ x y x' y', op x y ε R → op x' y' ε R → co x = co y ∧ (x = x' ↔ y = y') ∧ (adj x x' ↔ adj y y')
theorem Df.PIs' : Df false fun v : ℕ → U => PIs (v 0) (v 1) := by unfold PIs; dfn
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Df.s2 Df.PIs')
def Good (O R : U) : Prop := PIs L R ∧ sb O R ∧ (∃ m, m ε om ∧ ∀ x y, op x y ε R → st x ε m) ∧ (∃ m, m ε om ∧ ∀ x y, op x y ε R → st y ε m) ∧
  (∀ x y, op x y ε R → ¬ op x y ε O → ∀ z, z ε nb x → ∃ w, op z w ε R) ∧ (∀ x y, op x y ε R → ¬ op x y ε O → ∀ z, z ε nb y → ∃ w, op w z ε R)
theorem Df.Good' : Df false fun v : ℕ → U => Good (v 0) (v 1) (v 2) := by unfold Good; dfn
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Df.s3 Df.Good')
noncomputable def mb (R : U) : U := un (mk fun k => ∃ p, p ε R ∧ k = su (st (snd p)))
noncomputable def Nn (O R x : U) : U := mk fun y => (∃ z, z ε nb x ∧ op z y ε R) ∨ ∃ q, op q y ε O ∧ x ε nb q
theorem Dt.mb' : Dt false fun v : ℕ → U => mb (v 0) := by unfold mb; dfn
theorem Dt.Nn' : Dt false fun v : ℕ → U => Nn (v 0) (v 1) (v 2) := by unfold Nn; dfn
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s1 Dt.mb')
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s3 Dt.Nn')
noncomputable def Fo (O n R : U) : U := uni R (mk fun p => ∃ x, x ε V L ∧ (st x = n ∧ ¬ ∃ y, op x y ε R) ∧ p = op x (op (mb R) (op (co x) (Nn O R x))))
theorem Dt.Fo' : Dt false fun v : ℕ → U => Fo (v 0) (v 1) (v 2) (v 3) := by unfold Fo; dfn
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s4 Dt.Fo')
variable {L}
theorem PIs.dom {R x y : U} (h : PIs L R) (k : op x y ε R) : x ε V L ∧ y ε V L := by
  obtain ⟨x', y', a, b, e⟩ := h.1 _ k; obtain ⟨rfl, rfl⟩ := op_inj.mp e; exact ⟨a, b⟩
theorem mem_Nn {O R x y : U} : y ε Nn O R x ↔ (∃ z, z ε nb x ∧ op z y ε R) ∨ ∃ q, op q y ε O ∧ x ε nb q := by
  refine mem_mk (isS_sub (uni (un (un R)) (un (un O))) ?_ (by dfn))
  rintro y (⟨z, _, h⟩ | ⟨q, h, _⟩) <;> simp [op_un h]
theorem op_Fo {O n R x y : U} : op x y ε Fo L O n R ↔ op x y ε R ∨ x ε V L ∧ (st x = n ∧ ¬ ∃ y, op x y ε R) ∧ y = op (mb R) (op (co x) (Nn O R x)) := by
  rw [Fo, mem_uni, mem_mk (isS_im' _ (by dfn) (by dfn))]
  refine or_congr_right ⟨?_, fun ⟨a, b, c⟩ => ⟨x, a, b, by rw [c]⟩⟩
  rintro ⟨x', a, b, e⟩; obtain ⟨rfl, rfl⟩ := op_inj.mp e; exact ⟨a, b, rfl⟩
theorem mem_mb {R k : U} : k ε mb R ↔ ∃ p, p ε R ∧ k ε su (st (snd p)) := mem_im (F := fun p => su (st (snd p))) (by dfn)
theorem mb_lt {R x y : U} (h : op x y ε R) : st y ε mb R := mem_mb.mpr ⟨_, h, by simp⟩
theorem mb_om {R : U} (hp : PIs L R) (h : ∃ m, m ε om ∧ ∀ x y, op x y ε R → st y ε m) : mb R ε om := by
  obtain ⟨m, hm, h⟩ := h
  have o : On (mb R) := On.un fun k hk => by
    obtain ⟨p, hp', rfl⟩ := (mem_mk (isS_im R (by dfn))).mp hk
    obtain ⟨x, y, _, hy, rfl⟩ := hp.1 p hp'
    rw [snd_op]; exact om_On (su_om (V_st hy))
  refine o.lt On_om (b := m) (fun k hk => ?_) hm
  obtain ⟨p, hp', hk⟩ := mem_mb.mp hk
  obtain ⟨x, y, _, hy, rfl⟩ := hp.1 p hp'
  rw [snd_op] at hk; exact su_sb (om_On hm) (h x y hp') k hk
theorem Good.iv {O R : U} (h : Good L O R) : Good L (iv O) (iv R) := by
  obtain ⟨⟨a1, a2⟩, b, c, d, e, f⟩ := h
  refine ⟨⟨fun p hp => ?_, fun x y x' y' h h' => ?_⟩, fun p hp => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨x, y, rfl, h⟩ := mem_iv.mp hp; obtain ⟨x', y', q, r, e⟩ := a1 _ h; obtain ⟨rfl, rfl⟩ := op_inj.mp e; exact ⟨_, _, r, q, rfl⟩
  · obtain ⟨p, q, r⟩ := a2 _ _ _ _ (op_iv.mp h) (op_iv.mp h'); exact ⟨p.symm, q.symm, r.symm⟩
  · obtain ⟨x, y, rfl, h⟩ := mem_iv.mp hp; exact op_iv.mpr (b _ h)
  · obtain ⟨m, hm, h⟩ := d; exact ⟨m, hm, fun x y k => h _ _ (op_iv.mp k)⟩
  · obtain ⟨m, hm, h⟩ := c; exact ⟨m, hm, fun x y k => h _ _ (op_iv.mp k)⟩
  · simpa only [op_iv] using fun x y h k => f y x h k
  · simpa only [op_iv] using fun x y h k => e y x h k
theorem ivv {R : U} (h : PIs L R) : ZR.iv (ZR.iv R) = R := ext fun p => by
  rw [mem_iv]; constructor
  · rintro ⟨x, y, rfl, k⟩; exact op_iv.mp k
  · intro k; obtain ⟨x, y, _, _, rfl⟩ := h.1 p k; exact ⟨y, x, rfl, op_iv.mpr k⟩
theorem not_adj {x y : U} (hx : x ε V L) (hy : y ε V L) (e : st x = st y) : ¬ adj x y := by
  rintro (h | h)
  · have := (V_nb hx h).2.1; rw [e] at this; exact no_self _ this
  · have := (V_nb hy h).2.1; rw [e] at this; exact no_self _ this

/-- add stage n to the domain -/
theorem forth {O R n : U} (h : Good L O R) (hn : n ε om) (cov : ∀ x, x ε V L → st x ε n → ∃ y, op x y ε R) :
    Good L O (Fo L O n R) ∧ ∀ x, x ε V L → st x ε su n → ∃ y, op x y ε Fo L O n R := by
  obtain ⟨hR, hO, bd, br, cd, cr⟩ := h
  have hm := mb_om hR br
  have iso := hR.2
  let N := fun x y => x ε V L ∧ (st x = n ∧ ¬ ∃ y, op x y ε R) ∧ y = op (mb R) (op (co x) (Nn O R x))
  have opF : ∀ x y, op x y ε Fo L O n R ↔ op x y ε R ∨ N x y := fun x y => op_Fo
  have Nst : ∀ {x y}, N x y → st y = mb R ∧ co y = co x ∧ nb y = Nn O R x := fun h => by rw [h.2.2]; simp
  have nbR : ∀ {x y}, N x y → ∀ z, z ε nb x → ∃ w, op z w ε R := fun h z hz =>
    cov z (V_nb h.1 hz).1 (by rw [← h.2.1.1]; exact (V_nb h.1 hz).2.1)
  have NV : ∀ {x y}, N x y → y ε V L := by
    intro x y h
    rw [h.2.2, mem_V]
    refine ⟨hm, V_co h.1, fun y hy => ?_⟩
    rcases mem_Nn.mp hy with ⟨z, hz, k⟩ | ⟨q, k, hx⟩
    · refine ⟨(hR.dom k).2, mb_lt k, ?_⟩
      have : sq y = sq z := by rw [sq, ← (iso _ _ _ _ k k).1]; rfl
      rw [this]; exact (V_nb h.1 hz).2.2
    · have k := hO _ k
      refine ⟨(hR.dom k).2, mb_lt k, ?_⟩
      have : sq y = sq q := by rw [sq, ← (iso _ _ _ _ k k).1]; rfl
      rw [this]; exact (V_nb (hR.dom k).1 hx).2.2.symm
  have Nsub : ∀ {x y x' y'}, N x y → N x' y' → y = y' → sb (nb x) (nb x') := by
    intro x y x' y' h k e z hz
    obtain ⟨w, hw⟩ := nbR h z hz
    have : w ε Nn O R x' := by rw [← (Nst k).2.2, ← e, (Nst h).2.2]; exact mem_Nn.mpr (.inl ⟨z, hz, hw⟩)
    rcases mem_Nn.mp this with ⟨z', hz', k'⟩ | ⟨q, k', hx⟩
    · rw [(iso _ _ _ _ hw k').2.1.mpr rfl]; exact hz'
    · have e' : z = q := (iso _ _ _ _ hw (hO _ k')).2.1.mpr rfl
      subst e'
      have a := (V_nb h.1 hz).2.1; have b := (V_nb (V_nb h.1 hz).1 hx).2.1
      rw [h.2.1.1] at a; rw [k.2.1.1] at b; exact absurd a (no_two b)
  have Ninj : ∀ {x y x' y'}, N x y → N x' y' → (x = x' ↔ y = y') := by
    intro x y x' y' h k
    refine ⟨fun e => by subst e; rw [h.2.2, k.2.2], fun e => V_ext h.1 k.1 (h.2.1.1.trans k.2.1.1.symm) ?_ (sb_ext (Nsub h k e) (Nsub k h e.symm))⟩
    rw [← (Nst h).2.1, ← (Nst k).2.1, e]
  have adjN : ∀ {x y x' y'}, op x y ε R → N x' y' → (adj x x' ↔ adj y y') := by
    intro x y x' y' a b
    have no : ¬ y' ε nb y := fun q => by
      have h1 := (V_nb (hR.dom a).2 q).2.1; rw [(Nst b).1] at h1; exact no_two h1 (mb_lt a)
    have key : y ε nb y' ↔ (x ε nb x' ∨ x' ε nb x) := by
      rw [(Nst b).2.2, mem_Nn]
      constructor
      · rintro (⟨z, hz, k⟩ | ⟨q, k, hx⟩)
        · left; rw [(iso _ _ _ _ a k).2.1.mpr rfl]; exact hz
        · right; rw [(iso _ _ _ _ a (hO _ k)).2.1.mpr rfl]; exact hx
      · rintro (q | q)
        · exact .inl ⟨x, q, a⟩
        · by_cases o : op x y ε O
          · exact .inr ⟨x, o, q⟩
          · exact absurd (cd x y a o x' q) b.2.1.2
    unfold adj; rw [key]; tauto
  have asym : ∀ {x y : U}, adj x y ↔ adj y x := Or.comm
  refine ⟨⟨⟨fun p hp => ?_, fun x y x' y' h k => ?_⟩, fun p hp => ?_, ?_, ?_, fun x y h o z hz => ?_, fun x y h o z hz => ?_⟩, fun x hx k => ?_⟩
  · rw [Fo, mem_uni] at hp
    rcases hp with hp | hp
    · exact hR.1 p hp
    · obtain ⟨x, a, b, rfl⟩ := (mem_mk (isS_im' _ (by dfn) (by dfn))).mp hp
      exact ⟨x, _, a, NV (x := x) ⟨a, b, rfl⟩, rfl⟩
  · rw [opF] at h k
    rcases h with h | h <;> rcases k with k | k
    · exact iso _ _ _ _ h k
    · refine ⟨(iso _ _ _ _ h h).1, ⟨fun e => absurd ⟨y, e ▸ h⟩ k.2.1.2, fun e => ?_⟩, adjN h k⟩
      have := mb_lt h; rw [e, (Nst k).1] at this; exact absurd this (no_self _)
    · refine ⟨(Nst h).2.1.symm, ⟨fun e => absurd ⟨y', e ▸ k⟩ h.2.1.2, fun e => ?_⟩, by rw [asym, adjN k h, asym]⟩
      have := mb_lt k; rw [← e, (Nst h).1] at this; exact absurd this (no_self _)
    · exact ⟨(Nst h).2.1.symm, Ninj h k, iff_of_false (not_adj h.1 k.1 (h.2.1.1.trans k.2.1.1.symm)) (not_adj (NV h) (NV k) ((Nst h).1.trans (Nst k).1.symm))⟩
  · rw [Fo, mem_uni]; exact .inl (hO p hp)
  · obtain ⟨m, hm', q⟩ := bd
    refine ⟨uni m (su n), om_max hm' (su_om hn), fun x y h => ?_⟩
    rw [mem_uni]
    rcases (opF x y).mp h with h | h
    · exact .inl (q x y h)
    · right; rw [h.2.1.1]; simp
  · refine ⟨su (mb R), su_om hm, fun x y h => ?_⟩
    rw [mem_su]
    rcases (opF x y).mp h with h | h
    · exact .inl (mb_lt h)
    · exact .inr (Nst h).1
  · rcases (opF x y).mp h with h | h
    · obtain ⟨w, hw⟩ := cd x y h o z hz; exact ⟨w, (opF _ _).mpr (.inl hw)⟩
    · obtain ⟨w, hw⟩ := nbR h z hz; exact ⟨w, (opF _ _).mpr (.inl hw)⟩
  · rcases (opF x y).mp h with h | h
    · obtain ⟨w, hw⟩ := cr x y h o z hz; exact ⟨w, (opF _ _).mpr (.inl hw)⟩
    · rw [(Nst h).2.2] at hz
      rcases mem_Nn.mp hz with ⟨w, _, k⟩ | ⟨q, k, _⟩
      · exact ⟨w, (opF _ _).mpr (.inl k)⟩
      · exact ⟨q, (opF _ _).mpr (.inl (hO _ k))⟩
  · by_cases q : ∃ y, op x y ε R
    · obtain ⟨y, hy⟩ := q; exact ⟨y, (opF _ _).mpr (.inl hy)⟩
    · rcases mem_su.mp k with k | k
      · exact absurd (cov x hx k) q
      · exact ⟨_, (opF _ _).mpr (.inr ⟨hx, ⟨k, q⟩, rfl⟩)⟩

variable (L)
noncomputable def Stp (O n R : U) : U := iv (Fo L (iv O) n (iv (Fo L O n R)))
theorem Dt.Stp' : Dt false fun v : ℕ → U => Stp (v 0) (v 1) (v 2) (v 3) := by unfold Stp; dfn
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s4 Dt.Stp')
noncomputable def Ch (O n : U) : U := rc (fun n s => Stp L O n (uni O (un s))) n
theorem Dt.Ch' : Dt false fun v : ℕ → U => Ch (v 0) (v 1) (v 2) :=
  Dt.rc (G := fun v n s => Stp (v 0) (v 1) n (uni (v 1) (un s))) (t := fun v => v 2) (by dfn) (by dfn)
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s3 Dt.Ch')
def Cov (n R : U) : Prop := (∀ x, x ε V L → st x ε n → ∃ y, op x y ε R) ∧ ∀ y, y ε V L → st y ε n → ∃ x, op x y ε R
theorem Df.Cov' : Df false fun v : ℕ → U => Cov (v 0) (v 1) (v 2) := by unfold Cov; dfn
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Df.s3 Df.Cov')
variable {L}
theorem stp {O R n : U} (h : Good L O R) (hn : n ε om) (c : Cov L n R) :
    Good L O (Stp L O n R) ∧ Cov L (su n) (Stp L O n R) ∧ sb R (Stp L O n R) := by
  obtain ⟨a, b⟩ := forth h hn c.1
  have mono : ∀ {O n R : U}, sb R (Fo L O n R) := fun p hp => by rw [Fo, mem_uni]; exact .inl hp
  obtain ⟨a', b'⟩ := forth a.iv hn fun y hy k => let ⟨x, hx⟩ := c.2 y hy k; ⟨x, op_iv.mpr (mono _ hx)⟩
  have a2 := a'.iv
  have hOO : iv (iv O) = O := by
    refine ivv (L := L) ⟨fun p hp => h.1.1 p (h.2.1 p hp), fun x y x' y' p q => h.1.2 _ _ _ _ (h.2.1 _ p) (h.2.1 _ q)⟩
  rw [hOO] at a2
  have sub : ∀ x y, op x y ε Fo L O n R → op x y ε Stp L O n R := fun x y k => op_iv.mpr (mono _ (op_iv.mpr k))
  refine ⟨a2, ⟨fun x hx k => let ⟨y, hy⟩ := b x hx k; ⟨y, sub _ _ hy⟩, fun y hy k => let ⟨x, hx⟩ := b' y hy k; ⟨x, op_iv.mpr hx⟩⟩, fun p hp => ?_⟩
  obtain ⟨x, y, _, _, rfl⟩ := h.1.1 p hp; exact sub _ _ (mono _ hp)

/-- colour-preserving automorphisms of the graph -/
def Au (L g : U) : Prop := PIs L g ∧ (∀ x, x ε V L → ∃ y, op x y ε g) ∧ ∀ y, y ε V L → ∃ x, op x y ε g
theorem Df.Au' : Df false fun v : ℕ → U => Au (v 0) (v 1) := by unfold Au; dfn
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Df.s2 Df.Au')

/-- homogeneity -/
theorem homog {O : U} (hO : PIs L O) (b1 : ∃ m, m ε om ∧ ∀ x y, op x y ε O → st x ε m) (b2 : ∃ m, m ε om ∧ ∀ x y, op x y ε O → st y ε m) :
    ∃ g, Au L g ∧ sb O g := by
  have g0 : Good L O O := ⟨hO, fun _ h => h, b1, b2, fun x y h k => absurd h k, fun x y h k => absurd h k⟩
  have ce : ∀ n, Ch L O n = Stp L O n (uni O (un (mk fun z => ∃ t, t ε n ∧ z = Ch L O t))) := fun n => rc_eq (by dfn) n
  have mu : ∀ n p, p ε un (mk fun z => ∃ t, t ε n ∧ z = Ch L O t) ↔ ∃ t, t ε n ∧ p ε Ch L O t := fun n p => mem_im (by dfn)
  have key : ∀ n, n ε om → Good L O (Ch L O n) ∧ Cov L (su n) (Ch L O n) ∧ ∀ m, m ε n → sb (Ch L O m) (Ch L O n) := by
    refine om_ind (by dfn) ?_ ?_
    · have e : uni O (un (mk fun z => ∃ t, t ε emp ∧ z = Ch L O t)) = O := ext fun p => by
        rw [mem_uni, mu]; exact ⟨fun h => h.elim id fun ⟨t, ht, _⟩ => absurd ht (nmem_emp t), .inl⟩
      have := stp g0 zero_om ⟨fun x _ h => absurd h (nmem_emp _), fun x _ h => absurd h (nmem_emp _)⟩
      rw [ce, e]; exact ⟨this.1, this.2.1, fun m h => absurd h (nmem_emp _)⟩
    · intro n hn ⟨a, b, c⟩
      have e : uni O (un (mk fun z => ∃ t, t ε su n ∧ z = Ch L O t)) = Ch L O n := ext fun p => by
        rw [mem_uni, mu]; constructor
        · rintro (h | ⟨t, ht, h⟩)
          · exact a.2.1 p h
          · rcases mem_su.mp ht with ht | rfl; exacts [c t ht p h, h]
        · exact fun h => .inr ⟨n, by simp, h⟩
      have := stp a (su_om hn) b
      rw [ce (su n), e]
      refine ⟨this.1, this.2.1, fun m hm p hp => this.2.2 p ?_⟩
      rcases mem_su.mp hm with hm | rfl; exacts [c m hm p hp, hp]
  have mono : ∀ m n, m ε om → n ε om → ∃ k, k ε om ∧ sb (Ch L O m) (Ch L O k) ∧ sb (Ch L O n) (Ch L O k) := by
    intro m n hm hn
    rcases (om_On hm).tri (om_On hn) with h | h | h
    · exact ⟨n, hn, (key n hn).2.2 m h, fun _ h => h⟩
    · exact ⟨n, hn, h ▸ fun _ h => h, fun _ h => h⟩
    · exact ⟨m, hm, fun _ h => h, (key m hm).2.2 n h⟩
  refine ⟨un (mk fun z => ∃ t, t ε om ∧ z = Ch L O t), ⟨⟨fun p hp => ?_, fun x y x' y' h k => ?_⟩, fun x hx => ?_, fun x hx => ?_⟩, fun p hp => ?_⟩
  · obtain ⟨n, hn, h⟩ := (mu _ _).mp hp; exact (key n hn).1.1.1 p h
  · obtain ⟨n, hn, h⟩ := (mu _ _).mp h; obtain ⟨m, hm, k⟩ := (mu _ _).mp k
    obtain ⟨r, hr, a, b⟩ := mono n m hn hm
    exact (key r hr).1.1.2 _ _ _ _ (a _ h) (b _ k)
  · obtain ⟨y, hy⟩ := (key _ (V_st hx)).2.1.1 x hx (by simp); exact ⟨y, (mu _ _).mpr ⟨_, V_st hx, hy⟩⟩
  · obtain ⟨y, hy⟩ := (key _ (V_st hx)).2.1.2 x hx (by simp); exact ⟨y, (mu _ _).mpr ⟨_, V_st hx, hy⟩⟩
  · exact (mu _ _).mpr ⟨emp, zero_om, (key _ zero_om).1.2.1 p hp⟩
end ZR

/-! Part 7. The action of the graph automorphisms, and finite supports.
Every set used below, other than a vertex, has the extra member ∅.  It serves only to tell such a set from a vertex. -/
namespace ZR
universe u
variable {U : Type u} [ZF U] {L : U}
/-! ### Automorphisms as a group -/
theorem Au.fn {g : U} (h : Au L g) : Fn (V L) (V L) g :=
  ⟨fun p hp => h.1.1 p hp, h.2.1, fun x y y' a b => (h.1.2 _ _ _ _ a b).2.1.mp rfl⟩
theorem Au.V {g x : U} (h : Au L g) (hx : x ε V L) : app g x ε ZR.V L := h.fn.mem hx
theorem Au.co {g x : U} (h : Au L g) (hx : x ε ZR.V L) : ZR.co (app g x) = ZR.co x := (h.1.2 _ _ _ _ (h.fn.op hx) (h.fn.op hx)).1.symm
theorem Au.adj {g x y : U} (h : Au L g) (hx : x ε ZR.V L) (hy : y ε ZR.V L) : ZR.adj (app g x) (app g y) ↔ ZR.adj x y :=
  (h.1.2 _ _ _ _ (h.fn.op hx) (h.fn.op hy)).2.2.symm
theorem Au.iv {g : U} (h : Au L g) : Au L (iv g) := by
  refine ⟨⟨fun p hp => ?_, fun x y x' y' a b => ?_⟩, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨x, y, rfl, k⟩ := mem_iv.mp hp; exact ⟨y, x, (h.1.dom k).2, (h.1.dom k).1, rfl⟩
  · obtain ⟨p, q, r⟩ := h.1.2 _ _ _ _ (op_iv.mp a) (op_iv.mp b); exact ⟨p.symm, q.symm, r.symm⟩
  · obtain ⟨y, hy⟩ := h.2.2 x hx; exact ⟨y, op_iv.mpr hy⟩
  · obtain ⟨y, hy⟩ := h.2.1 x hx; exact ⟨y, op_iv.mpr hy⟩
theorem Au.li {g x : U} (h : Au L g) (hx : x ε ZR.V L) : app (ZR.iv g) (app g x) = x := h.iv.fn.ap (op_iv.mpr (h.fn.op hx))
theorem Au.ri {g x : U} (h : Au L g) (hx : x ε ZR.V L) : app g (app (ZR.iv g) x) = x := h.fn.ap (op_iv.mp (h.iv.fn.op hx))
theorem Au.comp {g h : U} (a : Au L g) (b : Au L h) : ∃ k, Au L k ∧ ∀ x, x ε ZR.V L → app k x = app g (app h x) := by
  obtain ⟨k, f, e⟩ : ∃ k, Fn (ZR.V L) (ZR.V L) k ∧ ∀ x, x ε ZR.V L → app k x = app g (app h x) := ⟨_, lam (F := fun x => app g (app h x)) (by dfn) fun x hx => a.V (b.V hx)⟩
  have m : ∀ x y, op x y ε k → x ε ZR.V L ∧ y = app g (app h x) := fun x y q => ⟨(f.dom q).1, by rw [← e x (f.dom q).1]; exact (f.ap q).symm⟩
  refine ⟨k, ⟨⟨f.1, fun x y x' y' q q' => ?_⟩, f.2.1, fun y hy => ?_⟩, e⟩
  · obtain ⟨hx, rfl⟩ := m _ _ q; obtain ⟨hx', rfl⟩ := m _ _ q'
    refine ⟨by rw [a.co (b.V hx), b.co hx], ⟨fun e => by rw [e], fun e => ?_⟩, by rw [a.adj (b.V hx) (b.V hx'), b.adj hx hx']⟩
    rw [← b.li hx, ← b.li hx', ← a.li (b.V hx), ← a.li (b.V hx'), e]
  · have h1 := a.iv.V hy; have h2 := b.iv.V h1
    refine ⟨app (ZR.iv h) (app (ZR.iv g) y), ?_⟩
    have := f.op h2; rwa [e _ h2, b.ri h1, a.ri hy] at this

/-! ### The action -/
variable (L)
noncomputable def Ga (g x s : U) : U := mk fun z => (x ε V L ∧ z ε app g x) ∨ (¬ x ε V L ∧ emp ε x ∧ z ε s) ∨ (¬ x ε V L ∧ ¬ emp ε x ∧ z ε x)
theorem Dt.Ga' : Dt false fun v : ℕ → U => Ga (v 0) (v 1) (v 2) (v 3) := by unfold Ga; dfn
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s4 Dt.Ga')
noncomputable def act (g x : U) : U := rc (Ga L g) x
theorem Dt.act' : Dt false fun v : ℕ → U => act (v 0) (v 1) (v 2) :=
  Dt.rc (G := fun v => Ga (v 0) (v 1)) (t := fun v => v 2) (by dfn) (by dfn)
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s3 Dt.act')
theorem mem_Ga {g x s z : U} : z ε Ga L g x s ↔ (x ε V L ∧ z ε app g x) ∨ (¬ x ε V L ∧ emp ε x ∧ z ε s) ∨ (¬ x ε V L ∧ ¬ emp ε x ∧ z ε x) :=
  mem_mk (isS_sub (uni (app g x) (uni s x)) (by simp only [mem_uni]; tauto) (by dfn))
variable {L}
theorem act_eq (g x : U) : act L g x = Ga L g x (mk fun z => ∃ t, t ε x ∧ z = act L g t) := rc_eq (by dfn) x
theorem act_V {g x : U} (h : x ε V L) : act L g x = app g x := by rw [act_eq]; exact ext fun z => by rw [mem_Ga]; simp [h]
theorem act_un {g x : U} (h : ¬ x ε V L) (k : ¬ emp ε x) : act L g x = x := by rw [act_eq]; exact ext fun z => by rw [mem_Ga]; simp [h, k]
theorem act_set {g x z : U} (k : emp ε x) : z ε act L g x ↔ ∃ t, t ε x ∧ z = act L g t := by
  have h : ¬ x ε V L := fun h => V_mark h k
  rw [act_eq, mem_Ga, mem_mk (isS_im x (by dfn))]; simp [h, k]
@[simp] theorem act_emp (g : U) : act L g emp = emp := act_un emp_V (nmem_emp _)
theorem act_mark {g x : U} (k : emp ε x) : emp ε act L g x := (act_set k).mpr ⟨emp, k, (act_emp g).symm⟩
theorem act_comp {g h k : U} (a : Au L g) (b : Au L h) (e : ∀ x, x ε V L → app k x = app g (app h x)) (x : U) : act L k x = act L g (act L h x) := by
  refine ep_ind (P := fun x => act L k x = act L g (act L h x)) (by dfn) (fun x ih => ?_) x
  by_cases h1 : x ε V L
  · rw [act_V h1, act_V h1, act_V (b.V h1), e x h1]
  by_cases h2 : emp ε x
  · refine ext fun z => ?_
    rw [act_set h2, act_set (act_mark h2)]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨_, (act_set h2).mpr ⟨t, ht, rfl⟩, ih t ht⟩
    · rintro ⟨w, hw, rfl⟩; obtain ⟨t, ht, rfl⟩ := (act_set h2).mp hw; exact ⟨t, ht, (ih t ht).symm⟩
  · rw [act_un h1 h2, act_un h1 h2, act_un h1 h2]
theorem act_id {k : U} (e : ∀ x, x ε V L → app k x = x) (x : U) : act L k x = x := by
  refine ep_ind (P := fun x => act L k x = x) (by dfn) (fun x ih => ?_) x
  by_cases h1 : x ε V L
  · rw [act_V h1, e x h1]
  by_cases h2 : emp ε x
  · refine ext fun z => ?_
    rw [act_set h2]
    exact ⟨fun ⟨t, ht, e⟩ => by rw [e, ih t ht]; exact ht, fun hz => ⟨z, hz, (ih z hz).symm⟩⟩
  · exact act_un h1 h2
theorem act_li {g : U} (h : Au L g) (x : U) : act L (iv g) (act L g x) = x := by
  obtain ⟨k, _, e⟩ := h.iv.comp h
  rw [← act_comp h.iv h e]; exact act_id (fun x hx => by rw [e x hx, h.li hx]) x
theorem act_ri {g : U} (h : Au L g) (x : U) : act L g (act L (iv g) x) = x := by
  obtain ⟨k, _, e⟩ := h.comp h.iv
  rw [← act_comp h h.iv e]; exact act_id (fun x hx => by rw [e x hx, h.ri hx]) x
theorem act_inj {g x y : U} (h : Au L g) : act L g x = act L g y ↔ x = y := ⟨fun e => by rw [← act_li h x, e, act_li h], fun e => by rw [e]⟩
theorem act_mem {g x y : U} (h : Au L g) (k : emp ε y) : act L g x ε act L g y ↔ x ε y := by
  rw [act_set k]; exact ⟨fun ⟨t, ht, e⟩ => by rw [(act_inj h).mp e]; exact ht, fun q => ⟨x, q, rfl⟩⟩

/-! ### Finite sets of vertices -/
variable (L)
/-- a finite tuple of vertices, avoiding the two reserved indices 0 and 1 -/
def Tp (n l : U) : Prop := (∀ p, p ε l → ∃ i x, i ε n ∧ x ε V L ∧ p = op i x ∧ i ≠ emp ∧ i ≠ su emp) ∧ ∀ i x y, op i x ε l → op i y ε l → x = y
def Fs (c : U) : Prop := ∃ n l, n ε om ∧ Tp L n l ∧ ∀ x, x ε c ↔ ∃ i, op i x ε l
theorem Df.Tp' : Df false fun v : ℕ → U => Tp (v 0) (v 1) (v 2) := by unfold Tp; dfn
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Df.s3 Df.Tp')
theorem Df.Fs' : Df false fun v : ℕ → U => Fs (v 0) (v 1) := by unfold Fs; dfn
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Df.s2 Df.Fs')
variable {L}
theorem Tp.dom {n l i x : U} (h : Tp L n l) (k : op i x ε l) : i ε n ∧ x ε V L ∧ i ≠ emp ∧ i ≠ su emp := by
  obtain ⟨i', x', a, b, e, c, d⟩ := h.1 _ k; obtain ⟨rfl, rfl⟩ := op_inj.mp e; exact ⟨a, b, c, d⟩
theorem Fs.sub {c x : U} (h : Fs L c) (k : x ε c) : x ε V L := let ⟨_, _, _, t, e⟩ := h; let ⟨_, hi⟩ := (e x).mp k; (t.dom hi).2.1
theorem Fs.emp : Fs L (emp : U) :=
  ⟨ZR.emp, ZR.emp, zero_om, ⟨fun p h => absurd h (nmem_emp p), fun _ _ _ h => absurd h (nmem_emp _)⟩, fun x => ⟨fun h => absurd h (nmem_emp x), fun ⟨_, h⟩ => absurd h (nmem_emp _)⟩⟩
theorem Fs.add {c x : U} (h : Fs L c) (hx : x ε V L) : Fs L (uni c (sg x)) := by
  obtain ⟨n, l, hn, t, e⟩ := h
  have no : ∀ y, ¬ op (su (su n)) y ε l := fun y k => by
    have := (t.dom k).1
    exact no_self n ((om_On hn).1 _ this n (by simp))
  have m : ∀ i y, op i y ε uni l (sg (op (su (su n)) x)) ↔ op i y ε l ∨ i = su (su n) ∧ y = x := by simp
  refine ⟨su (su (su n)), uni l (sg (op (su (su n)) x)), su_om (su_om (su_om hn)), ⟨fun p hp => ?_, fun i y z a b => ?_⟩, fun y => ?_⟩
  · rw [mem_uni, mem_sg] at hp
    rcases hp with hp | rfl
    · obtain ⟨i, y, a, b, c, d, e⟩ := t.1 p hp; exact ⟨i, y, by simp [a], b, c, d, e⟩
    · exact ⟨_, x, by simp, hx, rfl, su_ne _, fun e => su_ne n (su_inj e)⟩
  · rw [m] at a b
    rcases a with a | ⟨rfl, rfl⟩ <;> rcases b with b | ⟨b1, rfl⟩
    · exact t.2 i y z a b
    · exact absurd (b1 ▸ a) (no y)
    · exact absurd b (no z)
    · rfl
  · simp only [mem_uni, mem_sg, e, m]
    constructor
    · rintro (⟨i, h⟩ | rfl); exacts [⟨i, .inl h⟩, ⟨_, .inr ⟨rfl, rfl⟩⟩]
    · rintro ⟨i, h | ⟨_, rfl⟩⟩; exacts [.inl ⟨i, h⟩, .inr rfl]
theorem Fs.congr {c d : U} (h : Fs L c) (e : ∀ x, x ε d ↔ x ε c) : Fs L d := ext e ▸ h
theorem Tp.ind {P : U → Prop} (d : D1 P) (z : P emp) (s : ∀ c x, P c → x ε V L → P (uni c (sg x))) {c : U} (h : Fs L c) : P c := by
  obtain ⟨n, l, hn, t, e⟩ := h
  have d1 : ∀ k, Df true fun v : ℕ → U => P (v k) := fun k => d.ren fun _ => k
  revert l c
  refine om_ind (P := fun n => ∀ c l, Tp L n l → (∀ x, x ε c ↔ ∃ i, op i x ε l) → P c) ?_ (fun c l t e => ?_) (fun n hn ih c l t e => ?_) n hn |> fun h => fun {c} l t e => h c l t e
  · refine Df.all (Df.all (Df.imp (by dfn) (Df.imp (by dfn) (d1 _))))
  · have : c = emp := eq_emp.mpr fun x hx => let ⟨i, hi⟩ := (e x).mp hx; nmem_emp _ (t.dom hi).1
    rw [this]; exact z
  · let l' := mk fun p => p ε l ∧ fst p ε n
    have ml : ∀ i x, op i x ε l' ↔ op i x ε l ∧ i ε n := fun i x => (mem_sep (P := fun p => fst p ε n) (by dfn)).trans (by simp)
    have t' : Tp L n l' := ⟨fun p hp => by
      have hp' := (mem_sep (P := fun p => fst p ε n) (by dfn)).mp hp
      obtain ⟨i, x, _, b, rfl, c⟩ := t.1 p hp'.1; exact ⟨i, x, by simpa using hp'.2, b, rfl, c⟩, fun i x y a b => t.2 i x y ((ml _ _).mp a).1 ((ml _ _).mp b).1⟩
    let c' := mk fun x => x ε c ∧ ∃ i, op i x ε l'
    have mc : ∀ x, x ε c' ↔ ∃ i, op i x ε l' := fun x => by
      clear_value l'
      refine (mem_sep (P := fun x => ∃ i, op i x ε l') (by dfn)).trans ⟨fun h => h.2, fun h => ⟨(e x).mpr ?_, h⟩⟩
      obtain ⟨i, hi⟩ := h; exact ⟨i, ((ml _ _).mp hi).1⟩
    have hc := ih c' l' t' mc
    by_cases q : ∃ x, op n x ε l
    · obtain ⟨x, hx⟩ := q
      have : c = uni c' (sg x) := ext fun y => by
        rw [mem_uni, mem_sg, mc, e]
        constructor
        · rintro ⟨i, hi⟩
          rcases mem_su.mp (t.dom hi).1 with k | rfl
          · exact .inl ⟨i, (ml _ _).mpr ⟨hi, k⟩⟩
          · exact .inr (t.2 _ _ _ hi hx)
        · rintro (⟨i, hi⟩ | rfl); exacts [⟨i, ((ml _ _).mp hi).1⟩, ⟨n, hx⟩]
      rw [this]; exact s c' x hc (t.dom hx).2.1
    · have : c = c' := ext fun y => by
        rw [mc, e]
        refine ⟨fun ⟨i, hi⟩ => ?_, fun ⟨i, hi⟩ => ⟨i, ((ml _ _).mp hi).1⟩⟩
        rcases mem_su.mp (t.dom hi).1 with k | rfl
        · exact ⟨i, (ml _ _).mpr ⟨hi, k⟩⟩
        · exact absurd ⟨y, hi⟩ q
      rw [this]; exact hc
theorem Fs.uni {c d : U} (h : Fs L c) (k : Fs L d) : Fs L (uni c d) := by
  refine Tp.ind (P := fun d => Fs L (ZR.uni c d)) (by dfn) (h.congr fun x => by simp [nmem_emp]) (fun d x a b => (a.add b).congr fun y => by simp; tauto) k
theorem Fs.bd {c : U} (h : Fs L c) : ∃ m, m ε om ∧ ∀ x, x ε c → st x ε m := by
  refine Tp.ind (P := fun c => ∃ m, m ε om ∧ ∀ x, x ε c → st x ε m) (by dfn) ⟨ZR.emp, zero_om, fun x h => absurd h (nmem_emp x)⟩ ?_ h
  rintro c x ⟨m, hm, a⟩ hx
  refine ⟨ZR.uni m (su (st x)), om_max hm (su_om (V_st hx)), fun y hy => ?_⟩
  rw [mem_uni, ZR.mem_sg] at hy; rw [mem_uni]
  rcases hy with hy | rfl; exacts [.inl (a y hy), .inr (by simp)]
theorem Fs.im {c g : U} (h : Fs L c) (hg : Au L g) : ∃ d, Fs L d ∧ ∀ x, x ε c → app g x ε d := by
  refine Tp.ind (P := fun c => ∃ d, Fs L d ∧ ∀ x, x ε c → app g x ε d) (by dfn) ⟨ZR.emp, Fs.emp, fun x h => absurd h (nmem_emp x)⟩ ?_ h
  rintro c x ⟨d, hd, a⟩ hx
  refine ⟨_, hd.add (hg.V hx), fun y hy => ?_⟩
  rw [mem_uni, ZR.mem_sg] at hy ⊢
  rcases hy with hy | rfl; exacts [.inl (a y hy), .inr rfl]

/-! ### Symmetric sets -/
def Fx (g c : U) : Prop := ∀ y, y ε c → app g y = y
theorem Df.Fx' : Df false fun v : ℕ → U => Fx (v 0) (v 1) := by unfold Fx; dfn
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Df.s2 Df.Fx')
variable (L)
def Sym (x : U) : Prop := ∃ c, Fs L c ∧ ∀ g, Au L g → Fx g c → act L g x = x
theorem Df.Sym' : Df false fun v : ℕ → U => Sym (v 0) (v 1) := by unfold Sym; dfn
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Df.s2 Df.Sym')
variable {L}
theorem Sym.act {x g : U} (h : Sym L x) (hg : Au L g) : Sym L (act L g x) := by
  obtain ⟨c, hc, k⟩ := h
  obtain ⟨d, hd, e⟩ := hc.im hg
  refine ⟨d, hd, fun f hf hx => ?_⟩
  obtain ⟨a, ha, ea⟩ := hf.comp hg
  obtain ⟨b, hb, eb⟩ := hg.iv.comp ha
  have : ZR.act L b x = x := k b hb fun y hy => by
    have hy' := hc.sub hy
    rw [eb y hy', ea y hy', hx _ (e y hy), hg.li hy']
  rw [act_comp hg.iv ha eb, act_comp hf hg ea] at this
  have := congrArg (ZR.act L g) this
  rwa [act_ri hg] at this
theorem act_nat {g n : U} (hn : n ε om) : act L g n = n := by
  refine om_ind (P := fun n => act L g n = n) (by dfn) (act_emp g) (fun n hn ih => ?_) n hn
  refine om_strong (P := fun n => act L g (su n) = su n) (by dfn) (fun n hn ih => ext fun z => ?_) n hn
  rw [act_set (zero_su hn)]
  have : ∀ t, t ε su n → act L g t = t := fun t ht => by
    rcases om_cases (om_trn _ (su_om hn) t ht) with rfl | ⟨m, hm, rfl⟩
    · exact act_emp g
    · refine ih m ?_
      rcases mem_su.mp ht with h | h
      · exact (om_On hn).1 _ h m (by simp)
      · rw [← h]; simp
  exact ⟨fun ⟨t, ht, e⟩ => by rw [e, this t ht]; exact ht, fun hz => ⟨z, hz, (this z hz).symm⟩⟩
end ZR

/-! Part 8. Tuples of vertices. -/
namespace ZR
universe u
variable {U : Type u} [ZF U]
/-! ### Ordered pairs with the extra member ∅ -/
noncomputable def tri (a b : U) : U := uni (sg emp) (pr a b)
noncomputable def oq (a b : U) : U := uni (sg emp) (pr (tri a a) (tri a b))
theorem Dt.tri' : Dt false fun v : ℕ → U => tri (v 0) (v 1) := by unfold tri; dfn
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s2 Dt.tri')
theorem Dt.oq' : Dt false fun v : ℕ → U => oq (v 0) (v 1) := by unfold oq; dfn
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s2 Dt.oq')
theorem mem_tri {a b x : U} : x ε tri a b ↔ x = emp ∨ x = a ∨ x = b := by simp [tri]
theorem mem_oq {a b x : U} : x ε oq a b ↔ x = emp ∨ x = tri a a ∨ x = tri a b := by simp [oq]
theorem tri_ne (a b : U) : tri a b ≠ emp := fun e => nmem_emp emp (show emp ε emp from e ▸ mem_tri.mpr (.inl rfl))
theorem oq_ne (a b : U) : oq a b ≠ emp := fun e => nmem_emp emp (show emp ε emp from e ▸ mem_oq.mpr (.inl rfl))
theorem tri_r {a b c : U} (hb : b ≠ emp) (hc : c ≠ emp) (h : tri a b = tri a c) : b = c := by
  have h1 : b ε tri a c := h ▸ mem_tri.mpr (.inr (.inr rfl)); have h2 : c ε tri a b := h ▸ mem_tri.mpr (.inr (.inr rfl))
  rw [mem_tri] at h1 h2
  rcases h1 with h1 | h1 | h1
  · exact absurd h1 hb
  · rcases h2 with h2 | h2 | h2; exacts [absurd h2 hc, h1.trans h2.symm, h2.symm]
  · exact h1
theorem oq_inj {a b c d : U} (ha : a ≠ emp) (hb : b ≠ emp) (hc : c ≠ emp) (hd : d ≠ emp) (h : oq a b = oq c d) : a = c ∧ b = d := by
  have ac : a = c := by
    have h1 : tri a a ε oq c d := h ▸ mem_oq.mpr (.inr (.inl rfl))
    have : c ε tri a a := by
      rcases mem_oq.mp h1 with e | e | e
      · exact absurd e (tri_ne _ _)
      · rw [e]; exact mem_tri.mpr (.inr (.inl rfl))
      · rw [e]; exact mem_tri.mpr (.inr (.inl rfl))
    rcases mem_tri.mp this with e | e | e; exacts [absurd e hc, e.symm, e.symm]
  subst ac
  refine ⟨rfl, ?_⟩
  have h1 : tri a b ε oq a d := h ▸ mem_oq.mpr (.inr (.inr rfl)); have h2 : tri a d ε oq a b := h ▸ mem_oq.mpr (.inr (.inr rfl))
  rcases mem_oq.mp h1 with e | e | e
  · exact absurd e (tri_ne _ _)
  · have e1 := tri_r hb ha e
    rcases mem_oq.mp h2 with e | e | e
    · exact absurd e (tri_ne _ _)
    · exact e1.trans (tri_r hd ha e).symm
    · exact (tri_r hd hb e).symm
  · exact tri_r hb hd e
variable {L : U}
theorem act_tri (g a b : U) : act L g (tri a b) = tri (act L g a) (act L g b) := ext fun z => by
  rw [act_set (mem_tri.mpr (.inl rfl)), mem_tri]; simp only [mem_tri]
  constructor
  · rintro ⟨t, rfl | rfl | rfl, e⟩; exacts [.inl (e.trans (act_emp g)), .inr (.inl e), .inr (.inr e)]
  · rintro (e | e | e); exacts [⟨emp, .inl rfl, e.trans (act_emp g).symm⟩, ⟨a, .inr (.inl rfl), e⟩, ⟨b, .inr (.inr rfl), e⟩]
theorem act_oq (g a b : U) : act L g (oq a b) = oq (act L g a) (act L g b) := ext fun z => by
  rw [act_set (mem_oq.mpr (.inl rfl)), mem_oq, ← act_tri, ← act_tri]; simp only [mem_oq]
  constructor
  · rintro ⟨t, rfl | rfl | rfl, e⟩; exacts [.inl (e.trans (act_emp g)), .inr (.inl e), .inr (.inr e)]
  · rintro (e | e | e); exacts [⟨emp, .inl rfl, e.trans (act_emp g).symm⟩, ⟨_, .inr (.inl rfl), e⟩, ⟨_, .inr (.inr rfl), e⟩]

/-! ### Tuples -/
theorem V_ne {x : U} (h : x ε V L) : x ≠ emp := fun e => emp_V (e ▸ h)
variable (L)
def TT (l : U) : Prop := emp ε l ∧ (∃ n, n ε om ∧ ∀ p, p ε l → p = emp ∨ ∃ i x, i ε n ∧ i ≠ emp ∧ x ε V L ∧ p = oq i x) ∧
  ∀ i x y, i ≠ emp → x ε V L → y ε V L → oq i x ε l → oq i y ε l → x = y
theorem Df.TT' : Df false fun v : ℕ → U => TT (v 0) (v 1) := by unfold TT Ne; dfn
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Df.s2 Df.TT')
noncomputable def OV : U := uni (sg emp) (mk fun p => ∃ q, q ε prod om (V L) ∧ p = oq (fst q) (snd q))
theorem Dt.OV' : Dt false fun v : ℕ → U => OV (v 0) := by unfold OV; dfn
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s1 Dt.OV')
variable {L}
theorem TT.cases {l p : U} (h : TT L l) (k : p ε l) : p = emp ∨ ∃ i x, i ε om ∧ i ≠ emp ∧ x ε V L ∧ p = oq i x := by
  obtain ⟨n, hn, q⟩ := h.2.1
  exact (q p k).imp id fun ⟨i, x, a, b, c, e⟩ => ⟨i, x, om_trn n hn _ a, b, c, e⟩
theorem TT.sub {l : U} (h : TT L l) : sb l (OV L) := fun p hp => by
  rw [OV, mem_uni, mem_sg, mem_mk (isS_im _ (by dfn))]
  refine (h.cases hp).imp id fun ⟨i, x, a, _, c, e⟩ => ⟨op i x, by simp [a, c], by simpa using e⟩
theorem TT.ext {l m : U} (h : TT L l) (k : TT L m) (e : ∀ i x, i ε om → i ≠ emp → x ε V L → (oq i x ε l ↔ oq i x ε m)) : l = m := by
  refine ZR.ext fun p => ⟨fun hp => ?_, fun hp => ?_⟩
  · rcases h.cases hp with rfl | ⟨i, x, a, b, c, rfl⟩; exacts [k.1, (e i x a b c).mp hp]
  · rcases k.cases hp with rfl | ⟨i, x, a, b, c, rfl⟩; exacts [h.1, (e i x a b c).mpr hp]
theorem act_tup {g l i x : U} (hg : Au L g) (hl : emp ε l) (hi : i ε om) (hx : x ε V L) : oq i (app g x) ε act L g l ↔ oq i x ε l := by
  rw [← act_mem hg hl, act_oq, act_nat hi, act_V hx]
theorem act_oqV {g i x : U} (hi : i ε om) (hx : x ε V L) : act L g (oq i x) = oq i (app g x) := by rw [act_oq, act_nat hi, act_V hx]
theorem TT.act {g l : U} (hg : Au L g) (h : TT L l) : TT L (act L g l) := by
  obtain ⟨n, hn, q⟩ := h.2.1
  have key : ∀ p, p ε ZR.act L g l → p = emp ∨ ∃ i x, i ε n ∧ i ≠ emp ∧ x ε V L ∧ p = oq i (app g x) ∧ oq i x ε l := fun p hp => by
    obtain ⟨t, ht, rfl⟩ := (act_set h.1).mp hp
    rcases q t ht with rfl | ⟨i, x, a, b, c, rfl⟩
    · exact .inl (act_emp g)
    · exact .inr ⟨i, x, a, b, c, act_oqV (om_trn n hn i a) c, ht⟩
  refine ⟨act_mark h.1, ⟨n, hn, fun p hp => (key p hp).imp id fun ⟨i, x, a, b, c, e, _⟩ => ⟨i, _, a, b, hg.V c, e⟩⟩, fun i x y hi hx hy a b => ?_⟩
  have hio := (key _ a).resolve_left (oq_ne _ _)
  obtain ⟨i', x', a1, b1, c1, e1, _⟩ := hio
  have hi' : i ε om := by rw [(oq_inj hi (V_ne hx) b1 (V_ne (hg.V c1)) e1).1]; exact om_trn n hn _ a1
  rw [← hg.ri hx, act_tup hg h.1 hi' (hg.iv.V hx)] at a
  rw [← hg.ri hy, act_tup hg h.1 hi' (hg.iv.V hy)] at b
  rw [← hg.ri hx, ← hg.ri hy, h.2.2 i _ _ hi (hg.iv.V hx) (hg.iv.V hy) a b]
/-- the vertices of a tuple lie in a finite set -/
theorem TT.fin {l : U} (h : TT L l) : ∃ c, Fs L c ∧ ∀ i x, i ε om → i ≠ emp → x ε V L → oq i x ε l → x ε c := by
  obtain ⟨n, hn, q⟩ := h.2.1
  obtain ⟨l', hl'⟩ : ∃ l' : U, l' = mk fun p => p ε prod om (V L) ∧ ∃ i x, i ε om ∧ i ≠ emp ∧ x ε V L ∧ oq i x ε l ∧ p = op (su i) x := ⟨_, rfl⟩
  have d : D1 fun p : U => ∃ i x, i ε om ∧ i ≠ emp ∧ x ε V L ∧ oq i x ε l ∧ p = op (su i) x := by unfold Ne; dfn
  have m : ∀ k x, op k x ε l' ↔ ∃ i, i ε om ∧ i ≠ emp ∧ x ε V L ∧ oq i x ε l ∧ k = su i := fun k x => by
    rw [hl']; refine (mem_sep d).trans ⟨?_, fun ⟨i, a, b, c, e, f⟩ => ⟨by rw [f]; simp [su_om a, c], i, x, a, b, c, e, by rw [f]⟩⟩
    rintro ⟨_, i, x', a, b, c, e, f⟩; obtain ⟨rfl, rfl⟩ := op_inj.mp f; exact ⟨i, a, b, c, e, rfl⟩
  have din : ∀ i x, i ε om → i ≠ emp → x ε V L → oq i x ε l → i ε n := fun i x a b c e => by
    obtain ⟨i', x', a1, b1, c1, e1⟩ := (q _ e).resolve_left (oq_ne _ _)
    rw [(oq_inj b (V_ne c) b1 (V_ne c1) e1).1]; exact a1
  have d2 : D1 fun x : U => ∃ k, op k x ε l' := by dfn
  refine ⟨mk fun x => x ε V L ∧ ∃ k, op k x ε l', ⟨su n, l', su_om hn, ⟨fun p hp => ?_, fun k x y a b => ?_⟩, fun x => ?_⟩, fun i x a b c e => (mem_sep d2).mpr ⟨c, _, (m _ _).mpr ⟨i, a, b, c, e, rfl⟩⟩⟩
  · rw [hl', mem_sep d] at hp
    obtain ⟨_, i, x, a, b, c, e, rfl⟩ := hp
    refine ⟨su i, x, ?_, c, rfl, su_ne _, fun f => b (su_inj f)⟩
    have hi := din i x a b c e
    rcases (om_On (su_om a)).tri (om_On (su_om hn)) with k | k | k
    · exact k
    · rw [su_inj k] at hi; exact absurd hi (no_self _)
    · rcases mem_su.mp k with k | k
      · exact absurd (om_trn _ a _ k) (fun _ => no_two hi ((om_On a).1 _ k n (by simp)))
      · rw [← k] at hi; exact absurd hi (no_two (by simp))
  · obtain ⟨i, a1, b1, c1, e1, rfl⟩ := (m _ _).mp a; obtain ⟨i', _, _, c2, e2, f⟩ := (m _ _).mp b
    rw [← su_inj f] at e2; exact h.2.2 i x y b1 c1 c2 e1 e2
  · rw [mem_sep d2]; exact ⟨fun h => h.2, fun ⟨k, hk⟩ => ⟨((m _ _).mp hk).choose_spec.2.2.1, k, hk⟩⟩
end ZR

/-! Part 9. The set X(u) of tuples, records, and the two codes. -/
namespace ZR
universe u
variable {U : Type u} [ZF U] (L : U)
/-- tuples of vertices whose sequences are ≤ u -/
noncomputable def X (u : U) : U := mk fun l => l ε pw (OV L) ∧ TT L l ∧ ∀ i x, i ε om → i ≠ emp → x ε V L → oq i x ε l → Le (sq x) u
theorem Dt.X' : Dt false fun v : ℕ → U => X (v 0) (v 1) := by unfold X Ne; dfn
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s2 Dt.X')
theorem mem_X {u l : U} : l ε X L u ↔ TT L l ∧ ∀ i x, i ε om → i ≠ emp → x ε V L → oq i x ε l → Le (sq x) u :=
  (mem_sep (by unfold Ne; dfn)).trans ⟨fun h => h.2, fun h => ⟨mem_pw.mpr h.1.sub, h⟩⟩
noncomputable abbrev u1 : U := su emp
theorem u1_om : (u1 : U) ε om := su_om zero_om
theorem u1_ne : (u1 : U) ≠ emp := su_ne _
/-- drop index 1 -/
noncomputable def rm (b : U) : U := mk fun p => p ε b ∧ ∀ z, z ε V L → p ≠ oq u1 z
noncomputable def Kr (l : U) : U := mk fun q => q ε prod om (Co L) ∧ ∃ i x, i ε om ∧ i ≠ emp ∧ x ε V L ∧ oq i x ε l ∧ q = op i (co x)
noncomputable def Pr (l b : U) : U := mk fun q => q ε prod om om ∧ ∃ i k x, i ≠ emp ∧ k ≠ emp ∧ x ε V L ∧ oq i x ε l ∧ oq k x ε b ∧ q = op i k
noncomputable def Qr (l b : U) : U := mk fun q => q ε prod om om ∧ ∃ i k x y, i ≠ emp ∧ k ≠ emp ∧ x ε V L ∧ y ε V L ∧ oq i x ε l ∧ oq k y ε b ∧ adj x y ∧ q = op i k
theorem Dt.rm' : Dt false fun v : ℕ → U => rm (v 0) (v 1) := by unfold rm Ne u1; dfn
theorem Dt.Kr' : Dt false fun v : ℕ → U => Kr (v 0) (v 1) := by unfold Kr Ne; dfn
theorem Dt.Pr' : Dt false fun v : ℕ → U => Pr (v 0) (v 1) (v 2) := by unfold Pr Ne; dfn
theorem Dt.Qr' : Dt false fun v : ℕ → U => Qr (v 0) (v 1) (v 2) := by unfold Qr Ne; dfn
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s2 Dt.rm')
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s2 Dt.Kr')
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s3 Dt.Pr')
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s3 Dt.Qr')
/-- the record of l over b -/
noncomputable def rcd (l b : U) : U := op (Kr L l) (op (Pr L l l) (op (Qr L l l) (op (Pr L l b) (Qr L l b))))
theorem Dt.rcd' : Dt false fun v : ℕ → U => rcd (v 0) (v 1) (v 2) := by unfold rcd; dfn
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s3 Dt.rcd')
variable {L}
theorem mem_Kr {l i c : U} : op i c ε Kr L l ↔ i ε om ∧ i ≠ emp ∧ ∃ x, x ε V L ∧ oq i x ε l ∧ c = co x := by
  refine (mem_sep (by unfold Ne; dfn)).trans ⟨?_, fun ⟨a, b, x, c, d, e⟩ => ⟨by simp [a, e, V_co c], i, x, a, b, c, d, by rw [e]⟩⟩
  rintro ⟨_, i', x, a, b, c, d, e⟩; obtain ⟨rfl, rfl⟩ := op_inj.mp e; exact ⟨a, b, x, c, d, rfl⟩
theorem mem_Pr {l b i k : U} : op i k ε Pr L l b ↔ i ε om ∧ k ε om ∧ i ≠ emp ∧ k ≠ emp ∧ ∃ x, x ε V L ∧ oq i x ε l ∧ oq k x ε b := by
  refine (mem_sep (by unfold Ne; dfn)).trans ⟨?_, fun ⟨a, b, c, d, x, e, f, g⟩ => ⟨by simp [a, b], i, k, x, c, d, e, f, g, rfl⟩⟩
  rintro ⟨h, i', k', x, a, b, c, d, e, f⟩; rw [op_prod] at h; obtain ⟨rfl, rfl⟩ := op_inj.mp f; exact ⟨h.1, h.2, a, b, x, c, d, e⟩
theorem mem_Qr {l b i k : U} : op i k ε Qr L l b ↔ i ε om ∧ k ε om ∧ i ≠ emp ∧ k ≠ emp ∧ ∃ x y, x ε V L ∧ y ε V L ∧ oq i x ε l ∧ oq k y ε b ∧ adj x y := by
  refine (mem_sep (by unfold Ne; dfn)).trans ⟨?_, fun ⟨a, b, c, d, x, y, e, f, g, h, j⟩ => ⟨by simp [a, b], i, k, x, y, c, d, e, f, g, h, j, rfl⟩⟩
  rintro ⟨h, i', k', x, y, a, b, c, d, e, f, g, j⟩; rw [op_prod] at h; obtain ⟨rfl, rfl⟩ := op_inj.mp j; exact ⟨h.1, h.2, a, b, x, y, c, d, e, f, g⟩
theorem Kr_pair {l p : U} (h : p ε Kr L l) : ∃ i c, p = op i c := by obtain ⟨_, i, x, _, _, _, _, e⟩ := (mem_sep (by unfold Ne; dfn)).mp h; exact ⟨_, _, e⟩
theorem Pr_pair {l b p : U} (h : p ε Pr L l b) : ∃ i c, p = op i c := by obtain ⟨_, i, k, x, _, _, _, _, _, e⟩ := (mem_sep (by unfold Ne; dfn)).mp h; exact ⟨_, _, e⟩
theorem Qr_pair {l b p : U} (h : p ε Qr L l b) : ∃ i c, p = op i c := by obtain ⟨_, i, k, x, y, _, _, _, _, _, _, _, e⟩ := (mem_sep (by unfold Ne; dfn)).mp h; exact ⟨_, _, e⟩
theorem pair_ext {a b : U} (ha : ∀ p, p ε a → ∃ i c, p = op i c) (hb : ∀ p, p ε b → ∃ i c, p = op i c) (h : ∀ i c, op i c ε a ↔ op i c ε b) : a = b :=
  ZR.ext fun p => ⟨fun k => by obtain ⟨i, c, rfl⟩ := ha p k; exact (h _ _).mp k, fun k => by obtain ⟨i, c, rfl⟩ := hb p k; exact (h _ _).mpr k⟩
section
variable {g : U} (hg : Au L g)
include hg
theorem ex_act {l i : U} {P : U → Prop} (hl : emp ε l) (hi : i ε om) : (∃ x, x ε V L ∧ oq i x ε act L g l ∧ P x) ↔ ∃ x, x ε V L ∧ oq i x ε l ∧ P (app g x) := by
  constructor
  · rintro ⟨x, a, b, c⟩
    refine ⟨app (iv g) x, hg.iv.V a, ?_, by rw [hg.ri a]; exact c⟩
    rw [← act_tup hg hl hi (hg.iv.V a), hg.ri a]; exact b
  · rintro ⟨x, a, b, c⟩; exact ⟨app g x, hg.V a, (act_tup hg hl hi a).mpr b, c⟩
theorem rcd_act {l b : U} (hl : emp ε l) (hb : emp ε b) : rcd L (act L g l) (act L g b) = rcd L l b := by
  have K : Kr L (act L g l) = Kr L l := pair_ext (fun _ => Kr_pair) (fun _ => Kr_pair) fun i c => by
    rw [mem_Kr, mem_Kr]; refine and_congr_right fun hi => and_congr_right fun _ => ?_
    rw [ex_act hg hl hi]; exact exists_congr fun x => and_congr_right fun hx => by rw [hg.co hx]
  have P : ∀ b, emp ε b → Pr L (act L g l) (act L g b) = Pr L l b := fun b hb => pair_ext (fun _ => Pr_pair) (fun _ => Pr_pair) fun i k => by
    rw [mem_Pr, mem_Pr]; refine and_congr_right fun hi => and_congr_right fun hk => and_congr_right fun _ => and_congr_right fun _ => ?_
    rw [ex_act hg hl hi]; exact exists_congr fun x => and_congr_right fun hx => by rw [act_tup hg hb hk hx]
  have Q : ∀ b, emp ε b → Qr L (act L g l) (act L g b) = Qr L l b := fun b hb => pair_ext (fun _ => Qr_pair) (fun _ => Qr_pair) fun i k => by
    rw [mem_Qr, mem_Qr]; refine and_congr_right fun hi => and_congr_right fun hk => and_congr_right fun _ => and_congr_right fun _ => ?_
    have re : ∀ l b, (∃ x y, x ε V L ∧ y ε V L ∧ oq i x ε l ∧ oq k y ε b ∧ adj x y) ↔ ∃ x, x ε V L ∧ oq i x ε l ∧ ∃ y, y ε V L ∧ oq k y ε b ∧ adj x y := by
      intro l b; constructor
      · rintro ⟨x, y, a, b, c, d, e⟩; exact ⟨x, a, c, y, b, d, e⟩
      · rintro ⟨x, a, c, y, b, d, e⟩; exact ⟨x, y, a, b, c, d, e⟩
    rw [re, re, ex_act hg hl hi]
    refine exists_congr fun x => and_congr_right fun hx => and_congr_right fun _ => ?_
    rw [ex_act hg hb hk]; exact exists_congr fun y => and_congr_right fun hy => by rw [hg.adj hx hy]
  rw [rcd, rcd, K, P l hl, Q l hl, P b hb, Q b hb]
theorem rm_act {b : U} (hb : TT L b) : act L g (rm L b) = rm L (act L g b) := by
  have m : ∀ b p, p ε rm L b ↔ p ε b ∧ ∀ z, z ε V L → p ≠ oq u1 z := fun b p => mem_sep (by unfold Ne u1; dfn)
  have he : ∀ b, emp ε b → emp ε rm L b := fun b h => (m _ _).mpr ⟨h, fun z _ e => oq_ne _ _ e.symm⟩
  refine ZR.ext fun p => ?_
  rw [act_set (he b hb.1), m, act_set hb.1]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht := (m _ _).mp ht
    refine ⟨⟨t, ht.1, rfl⟩, fun z hz e => ht.2 (app (iv g) z) (hg.iv.V hz) ?_⟩
    have := congrArg (act L (iv g)) e
    rwa [act_li hg, act_oqV u1_om hz] at this
  · rintro ⟨⟨t, ht, rfl⟩, k⟩
    refine ⟨t, (m _ _).mpr ⟨ht, fun z hz e => k (app g z) (hg.V hz) ?_⟩, rfl⟩
    rw [e, act_oqV u1_om hz]
theorem X_act {u l : U} (h : l ε X L u) : act L g l ε X L u := by
  rw [mem_X] at h ⊢
  refine ⟨h.1.act hg, fun i x a b c d => ?_⟩
  rw [← hg.ri c, act_tup hg h.1.1 a (hg.iv.V c)] at d
  have := h.2 i _ a b (hg.iv.V c) d
  rwa [sq, ← hg.co (hg.iv.V c), hg.ri c] at this
end
variable (L)
/-- a one-entry tuple -/
noncomputable def tu (i x : U) : U := pr emp (oq i x)
noncomputable def E1 (u b : U) : U := uni (sg emp) (mk fun l => l ε X L u ∧ ∃ i x y, i ε om ∧ i ≠ emp ∧ x ε V L ∧ y ε V L ∧ oq i y ε b ∧ adj x y ∧ l = tu i x)
noncomputable def E2 (u b : U) : U := uni (sg emp) (mk fun l => l ε X L u ∧ ∃ z, z ε V L ∧ oq u1 z ε b ∧
  (∀ i x, i ε om → i ≠ emp → x ε V L → oq i x ε l → app (sq x) emp ε app (sq z) emp) ∧ rcd L l (rm L b) ε snd (co z))
theorem Dt.tu' : Dt false fun v : ℕ → U => tu (v 0) (v 1) := by unfold tu; dfn
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s2 Dt.tu')
theorem Dt.E1' : Dt false fun v : ℕ → U => E1 (v 0) (v 1) (v 2) := by unfold E1 Ne; dfn
theorem Dt.E2' : Dt false fun v : ℕ → U => E2 (v 0) (v 1) (v 2) := by unfold E2 Ne u1; dfn
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s3 Dt.E1')
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s3 Dt.E2')
variable {L}
theorem tu_TT {i x : U} (hi : i ε om) (h : i ≠ emp) (hx : x ε V L) : TT L (tu i x) := by
  have m : ∀ p, p ε tu i x ↔ p = emp ∨ p = oq i x := fun p => mem_pr
  refine ⟨(m _).mpr (.inl rfl), ⟨su i, su_om hi, fun p hp => ((m p).mp hp).imp id fun e => ⟨i, x, by simp, h, hx, e⟩⟩, fun k y z a b c d e => ?_⟩
  have d := ((m _).mp d).resolve_left (oq_ne _ _); have e := ((m _).mp e).resolve_left (oq_ne _ _)
  rw [(oq_inj a (V_ne b) h (V_ne hx) d).2, (oq_inj a (V_ne c) h (V_ne hx) e).2]
theorem tu_mem {i x k y : U} (h : i ≠ emp) (hx : x ε V L) (hk : k ≠ emp) (hy : y ε V L) : oq k y ε tu i x ↔ k = i ∧ y = x := by
  rw [tu, mem_pr]
  exact ⟨fun d => oq_inj hk (V_ne hy) h (V_ne hx) (d.resolve_left (oq_ne _ _)), fun ⟨a, b⟩ => .inr (by rw [a, b])⟩
theorem mem_E1 {u b l : U} : l ε E1 L u b ↔ l = emp ∨ ∃ i x y, i ε om ∧ i ≠ emp ∧ x ε V L ∧ y ε V L ∧ Le (sq x) u ∧ oq i y ε b ∧ adj x y ∧ l = tu i x := by
  rw [E1, mem_uni, mem_sg, mem_sep (by unfold Ne; dfn)]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨h, i, x, y, a, b, c, d, e, f, rfl⟩
    exact ⟨i, x, y, a, b, c, d, ((mem_X L).mp h).2 i x a b c ((tu_mem b c b c).mpr ⟨rfl, rfl⟩), e, f, rfl⟩
  · rintro ⟨i, x, y, a, b, c, d, q, e, f, rfl⟩
    refine ⟨(mem_X L).mpr ⟨tu_TT a b c, fun k z a' b' c' h => ?_⟩, i, x, y, a, b, c, d, e, f, rfl⟩
    rw [((tu_mem b c b' c').mp h).2]; exact q
theorem mem_E2 {u b l : U} : l ε E2 L u b ↔ l = emp ∨ l ε X L u ∧ ∃ z, z ε V L ∧ oq u1 z ε b ∧
    (∀ i x, i ε om → i ≠ emp → x ε V L → oq i x ε l → app (sq x) emp ε app (sq z) emp) ∧ rcd L l (rm L b) ε snd (co z) := by
  rw [E2, mem_uni, mem_sg, mem_sep (by unfold Ne u1; dfn)]
theorem X_ne {u l : U} (h : l ε X L u) : l ≠ emp := fun e => nmem_emp emp (e ▸ ((mem_X L).mp h).1.1)
theorem E1_mk (u b : U) : emp ε E1 L u b := mem_E1.mpr (.inl rfl)
theorem E2_mk (u b : U) : emp ε E2 L u b := mem_E2.mpr (.inl rfl)
theorem E1_X {u b l : U} (h : l ε E1 L u b) : l = emp ∨ l ε X L u := by
  rw [E1, mem_uni, mem_sg, mem_sep (by unfold Ne; dfn)] at h; exact h.imp id fun h => h.1
theorem tu_act {g i x : U} (hi : i ε om) (hx : x ε V L) : act L g (tu i x) = tu i (app g x) := ZR.ext fun z => by
  have e2 : tu i (app g x) = pr emp (act L g (oq i x)) := by rw [act_oqV hi hx]; rfl
  rw [act_set (x := tu i x) (mem_pr.mpr (.inl rfl)), e2, tu]; simp only [mem_pr]
  constructor
  · rintro ⟨t, rfl | rfl, e⟩; exacts [.inl (e.trans (act_emp g)), .inr e]
  · rintro (e | e); exacts [⟨emp, .inl rfl, e.trans (act_emp g).symm⟩, ⟨_, .inr rfl, e⟩]
/-- it suffices to prove one inclusion of an equivariance statement -/
theorem eqv {F : U → U} {T : U → Prop} (mk : ∀ b, emp ε F b) (hT : ∀ g b, Au L g → T b → T (act L g b))
    (h : ∀ g b l, Au L g → T b → l ε F b → act L g l ε F (act L g b)) {g b : U} (hg : Au L g) (hb : T b) : act L g (F b) = F (act L g b) := by
  refine sb_ext (fun z hz => ?_) (fun z hz => ?_)
  · obtain ⟨t, ht, rfl⟩ := (act_set (mk b)).mp hz; exact h g b t hg hb ht
  · have := h _ _ _ hg.iv (hT g b hg hb) hz
    rw [act_li hg] at this
    exact (act_set (mk b)).mpr ⟨_, this, (act_ri hg z).symm⟩
theorem E1_act {u g b : U} (hg : Au L g) (hb : TT L b) : act L g (E1 L u b) = E1 L u (act L g b) := by
  refine eqv (F := E1 L u) (E1_mk u) (fun g b hg hb => hb.act hg) (fun g b l hg hb hl => ?_) hg hb
  rcases mem_E1.mp hl with rfl | ⟨i, x, y, a, b', c, d, q, e, f, rfl⟩
  · rw [act_emp]; exact E1_mk _ _
  · refine mem_E1.mpr (.inr ⟨i, app g x, app g y, a, b', hg.V c, hg.V d, ?_, (act_tup hg hb.1 a d).mpr e, (hg.adj c d).mpr f, tu_act a c⟩)
    rwa [sq, hg.co c]
theorem E2_act {u g b : U} (hg : Au L g) (hb : TT L b) : act L g (E2 L u b) = E2 L u (act L g b) := by
  refine eqv (F := E2 L u) (E2_mk u) (fun g b hg hb => hb.act hg) (fun g b l hg hb hl => ?_) hg hb
  rcases mem_E2.mp hl with rfl | ⟨hX, z, hz, e, f, k⟩
  · rw [act_emp]; exact E2_mk _ _
  · have hT := ((mem_X L).mp hX).1
    refine mem_E2.mpr (.inr ⟨X_act hg hX, app g z, hg.V hz, (act_tup hg hb.1 u1_om hz).mpr e, fun i x a b' c d => ?_, ?_⟩)
    · rw [← hg.ri c, act_tup hg hT.1 a (hg.iv.V c)] at d
      have := f i _ a b' (hg.iv.V c) d
      rwa [sq, ← hg.co (hg.iv.V c), hg.ri c, sq, ← hg.co hz] at this
    · rw [← rm_act hg hb, rcd_act hg hT.1, hg.co hz]; exact k
      exact (mem_sep (by unfold Ne u1; dfn)).mpr ⟨hb.1, fun z _ e => oq_ne _ _ e.symm⟩

/-! ### The first code is injective -/
theorem nbr (hL : On L) {u y : U} (hu : Sq L u) (hy : y ε V L) (h : Le (sq y) (sh u)) {n : U} (hn : n ε om) :
    ∃ x, x ε V L ∧ Le (sq x) u ∧ nb x = sg y ∧ n ε st x := by
  obtain ⟨w, hw, a, b⟩ := hu.meet hL (V_sq hy) h
  let m := su (uni (st y) n)
  have hm : m ε om := su_om (om_max (V_st hy) hn)
  have low : ∀ k, k ε om → sb k (uni (st y) n) → k ε m := fun k hk q => (om_On hk).lt (om_On hm) q (by simp [m])
  refine ⟨op m (op (op w emp) (sg y)), (mem_V L).mpr ⟨hm, (mem_Co L).mpr ⟨w, emp, rfl, hw, fun x h => absurd h (nmem_emp x)⟩, fun z hz => ?_⟩, by simpa [sq] using a, by simp, by simpa using low n hn fun x h => by simp [h]⟩
  rw [mem_sg] at hz; subst hz
  exact ⟨hy, low _ (V_st hy) fun x h => by simp [h], by simpa using b⟩
theorem E1_inj (hL : On L) {u b b' : U} (hu : Sq L u) (h : b ε X L (sh u)) (h' : b' ε X L (sh u)) (e : E1 L u b = E1 L u b') : b = b' := by
  rw [mem_X] at h h'
  have one : ∀ b b', TT L b → (∀ i x, i ε om → i ≠ emp → x ε V L → oq i x ε b → Le (sq x) (sh u)) → TT L b' → E1 L u b = E1 L u b' →
      ∀ i y, i ε om → i ≠ emp → y ε V L → oq i y ε b → oq i y ε b' := by
    intro b b' hb hle hb' e i y hi hi0 hy k
    obtain ⟨c, hc, kc⟩ := hb'.fin
    obtain ⟨n, hn, bd⟩ := hc.bd
    obtain ⟨x, hx, a1, a2, a3⟩ := nbr hL hu hy (hle i y hi hi0 hy k) hn
    have : tu i x ε E1 L u b' := by
      rw [← e]; exact mem_E1.mpr (.inr ⟨i, x, y, hi, hi0, hx, hy, a1, k, .inl (by rw [a2]; simp), rfl⟩)
    obtain ⟨i', x', y', b1, b2, b3, b4, _, b5, b6, b7⟩ := (mem_E1.mp this).resolve_left fun e => nmem_emp emp (by have q := (tu_TT hi hi0 hx).1; rwa [e] at q)
    obtain ⟨rfl, rfl⟩ := (tu_mem b2 b3 hi0 hx).mp (b7 ▸ (tu_mem hi0 hx hi0 hx).mpr ⟨rfl, rfl⟩)
    rcases b6 with k3 | k3
    · rw [a2, mem_sg] at k3; rw [← k3]; exact b5
    · have q1 := (V_nb b4 k3).2.1
      have q2 := bd _ (kc _ _ b1 b2 b4 b5)
      exact absurd ((om_On hn).1 _ q2 _ q1) (no_two a3)
  exact h.1.ext h'.1 fun i y a b c => ⟨one _ _ h.1 h.2 h'.1 e i y a b c, one _ _ h'.1 h'.2 h.1 e.symm i y a b c⟩
end ZR

/-! Part 10. The second code reaches every symmetric set of tuples. -/
namespace ZR
universe u
variable {U : Type u} [ZF U] {L : U}
/-- every finitely supported set of tuples over u is decoded from a tuple over u⁻ -/
theorem E2_onto (hL : On L) {u Y : U} (hu : Sq L u) (hY : emp ε Y) (hX : ∀ l, l ε Y → l = emp ∨ l ε X L u) (hs : Sym L Y) :
    ∃ b, b ε X L (sh u) ∧ E2 L u b = Y := by
  obtain ⟨c, hc, sup⟩ := hs
  have ⟨n, l0, hn, t0, ec⟩ := hc
  have d0 : D1 fun p : U => p = emp ∨ ∃ i x, x ε V L ∧ op i x ε l0 ∧ Le (sq x) (sh u) ∧ p = oq i x := by dfn
  obtain ⟨b0, mb0⟩ : ∃ b0 : U, ∀ p, p ε b0 ↔ p = emp ∨ ∃ i x, x ε V L ∧ op i x ε l0 ∧ Le (sq x) (sh u) ∧ p = oq i x := by
    refine ⟨mk fun p => p ε OV L ∧ (p = emp ∨ ∃ i x, x ε V L ∧ op i x ε l0 ∧ Le (sq x) (sh u) ∧ p = oq i x), fun p => (mem_sep d0).trans ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩⟩
    rw [OV, mem_uni, mem_sg, mem_mk (isS_im _ (by dfn))]
    exact h.imp id fun ⟨i, x, a, b, _, e⟩ => ⟨op i x, by simp [a, om_trn n hn _ (t0.dom b).1], by simpa using e⟩
  have m0 : ∀ {i x}, i ≠ emp → x ε V L → (oq i x ε b0 ↔ op i x ε l0 ∧ Le (sq x) (sh u)) := fun {i x} hi hx => by
    rw [mb0]; constructor
    · rintro (e | ⟨i', x', a, b, k, e⟩)
      · exact absurd e (oq_ne _ _)
      · obtain ⟨rfl, rfl⟩ := oq_inj hi (V_ne hx) (t0.dom b).2.2.1 (V_ne a) e; exact ⟨b, k⟩
    · exact fun ⟨a, b⟩ => .inr ⟨i, x, hx, a, b, rfl⟩
  have dr : D2 fun r l : U => r = rcd L l b0 := by dfn
  have dne : D1 fun l : U => l ≠ emp := by unfold Ne; dfn
  obtain ⟨d, md⟩ : ∃ d : U, ∀ r, r ε d ↔ ∃ l, l ε Y ∧ l ≠ emp ∧ r = rcd L l b0 := ⟨_, fun r => mem_mk (isS_im' Y dne dr)⟩
  have hd : sb d (RB (Wc L (app (sh u) emp))) := fun r hr => by
    obtain ⟨l, hl, ne, rfl⟩ := (md r).mp hr
    have hl := (mem_X L).mp ((hX l hl).resolve_left ne)
    have pq : ∀ b, sb (Pr L l b) (prod om om) ∧ sb (Qr L l b) (prod om om) := fun b =>
      ⟨fun p hp => ((mem_sep (by unfold Ne; dfn)).mp hp).1, fun p hp => ((mem_sep (by unfold Ne; dfn)).mp hp).1⟩
    rw [rcd, RB]; simp only [op_prod, mem_pw]
    refine ⟨fun p hp => ?_, (pq _).1, (pq _).2, (pq _).1, (pq _).2⟩
    obtain ⟨i, k, rfl⟩ := Kr_pair hp
    obtain ⟨a, b, x, hx, e, rfl⟩ := mem_Kr.mp hp
    exact op_prod.mpr ⟨a, Co_low L (V_co hx) ((hl.2 i x a b hx e).hd hL (V_sq hx) hu)⟩
  obtain ⟨z, hz⟩ : ∃ z : U, z = op emp (op (op (sh u) d) emp) := ⟨_, rfl⟩
  have zV : z ε V L := by rw [hz]; exact (mem_V L).mpr ⟨zero_om, (mem_Co L).mpr ⟨_, d, rfl, hu.sh, hd⟩, fun y h => absurd h (nmem_emp y)⟩
  have zs : sq z = sh u := by rw [hz, sq, co_op, fst_op]
  have zd : snd (co z) = d := by rw [hz, co_op, snd_op]
  obtain ⟨b, hb⟩ : ∃ b : U, b = uni b0 (sg (oq u1 z)) := ⟨_, rfl⟩
  have mb : ∀ p, p ε b ↔ p ε b0 ∨ p = oq u1 z := fun p => by rw [hb]; simp
  have Tb : TT L b := by
    refine ⟨(mb _).mpr (.inl ((mb0 _).mpr (.inl rfl))), ⟨uni n (su u1), om_max hn (su_om u1_om), fun p hp => ?_⟩, fun i x y hi hx hy h k => ?_⟩
    · rcases (mb p).mp hp with h | rfl
      · exact ((mb0 p).mp h).imp id fun ⟨i, x, a, b, _, e⟩ => ⟨i, x, by simp [(t0.dom b).1], (t0.dom b).2.2.1, a, e⟩
      · exact .inr ⟨u1, z, by simp, u1_ne, zV, rfl⟩
    · rcases (mb _).mp h with h | h <;> rcases (mb _).mp k with k | k
      · exact t0.2 i x y ((m0 hi hx).mp h).1 ((m0 hi hy).mp k).1
      · obtain ⟨rfl, _⟩ := oq_inj hi (V_ne hy) u1_ne (V_ne zV) k; exact absurd rfl (t0.dom ((m0 hi hx).mp h).1).2.2.2
      · obtain ⟨rfl, _⟩ := oq_inj hi (V_ne hx) u1_ne (V_ne zV) h; exact absurd rfl (t0.dom ((m0 hi hy).mp k).1).2.2.2
      · rw [(oq_inj hi (V_ne hx) u1_ne (V_ne zV) h).2, (oq_inj hi (V_ne hy) u1_ne (V_ne zV) k).2]
  have hrm : rm L b = b0 := ZR.ext fun p => by
    refine (mem_sep (by unfold Ne u1; dfn)).trans ⟨fun ⟨h, k⟩ => ((mb p).mp h).resolve_right (k z zV), fun h => ⟨(mb p).mpr (.inl h), fun y hy e => ?_⟩⟩
    subst e; exact (t0.dom ((m0 u1_ne hy).mp h).1).2.2.2 rfl
  refine ⟨b, (mem_X L).mpr ⟨Tb, fun i x hi h0 hx h => ?_⟩, ZR.ext fun l => ?_⟩
  · rcases (mb _).mp h with h | h
    · exact ((m0 h0 hx).mp h).2
    · rw [(oq_inj h0 (V_ne hx) u1_ne (V_ne zV) h).2, zs]; exact Le.refl _
  rw [mem_E2, hrm]
  refine ⟨?_, ?_⟩
  rotate_left
  · intro hl
    refine or_iff_not_imp_left.mpr fun ne => ?_
    have hl' := (hX l hl).resolve_left ne
    refine ⟨hl', z, zV, (mb _).mpr (.inr rfl), fun i x a b c e => ?_, by rw [zd]; exact (md _).mpr ⟨l, hl, ne, rfl⟩⟩
    rw [zs]; exact (((mem_X L).mp hl').2 i x a b c e).hd hL (V_sq c) hu
  rintro (rfl | ⟨hl, z', hz', e, _, k⟩)
  · exact hY
  have : z' = z := by
    rcases (mb _).mp e with e | e
    · exact absurd rfl (t0.dom ((m0 u1_ne hz').mp e).1).2.2.2
    · exact (oq_inj u1_ne (V_ne hz') u1_ne (V_ne zV) e).2
  rw [this, zd, md] at k
  obtain ⟨l', hl', ne, er⟩ := k
  have hl2 := (hX l' hl').resolve_left ne
  rw [mem_X] at hl hl2
  -- the five components of the two records agree
  simp only [rcd, op_inj] at er
  obtain ⟨r1, r2, r3, r4, r5⟩ := er
  have back : ∀ i x, i ε om → i ≠ emp → x ε V L → oq i x ε l → ∃ x', x' ε V L ∧ oq i x' ε l' ∧ co x' = co x := fun i x a b c e => by
    have : op i (co x) ε Kr L l' := by rw [← r1]; exact mem_Kr.mpr ⟨a, b, x, c, e, rfl⟩
    obtain ⟨_, _, x', p, q, r⟩ := mem_Kr.mp this; exact ⟨x', p, q, r.symm⟩
  have forw : ∀ i x, i ε om → i ≠ emp → x ε V L → oq i x ε l' → ∃ x', x' ε V L ∧ oq i x' ε l ∧ co x' = co x := fun i x a b c e => by
    have : op i (co x) ε Kr L l := by rw [r1]; exact mem_Kr.mpr ⟨a, b, x, c, e, rfl⟩
    obtain ⟨_, _, x', p, q, r⟩ := mem_Kr.mp this; exact ⟨x', p, q, r.symm⟩
  -- comparison of entries, for two pairs of tuples with equal patterns
  have cmp : ∀ m m', (∀ i x y, i ≠ emp → x ε V L → y ε V L → oq i x ε m → oq i y ε m → x = y) → (∀ i x y, i ≠ emp → x ε V L → y ε V L → oq i x ε m' → oq i y ε m' → x = y) →
      Pr L l m = Pr L l' m' → Qr L l m = Qr L l' m' → ∀ i k x x' y y', i ε om → k ε om → i ≠ emp → k ≠ emp → x ε V L → x' ε V L → y ε V L → y' ε V L →
      oq i x ε l → oq i x' ε l' → oq k y ε m → oq k y' ε m' → (x' = y' ↔ x = y) ∧ (adj x' y' ↔ adj x y) := by
    intro m m' fm fm' e1 e2 i k x x' y y' hi hk hi0 hk0 hx hx' hy hy' a a' b b'
    refine ⟨⟨fun q => ?_, fun q => ?_⟩, ⟨fun q => ?_, fun q => ?_⟩⟩
    · have : op i k ε Pr L l m := by rw [e1]; exact mem_Pr.mpr ⟨hi, hk, hi0, hk0, x', hx', a', q ▸ b'⟩
      obtain ⟨_, _, _, _, w, hw, p, r⟩ := mem_Pr.mp this
      exact (hl.1.2.2 i x w hi0 hx hw a p).trans (fm k w y hk0 hw hy r b)
    · have : op i k ε Pr L l' m' := by rw [← e1]; exact mem_Pr.mpr ⟨hi, hk, hi0, hk0, x, hx, a, q ▸ b⟩
      obtain ⟨_, _, _, _, w, hw, p, r⟩ := mem_Pr.mp this
      exact (hl2.1.2.2 i x' w hi0 hx' hw a' p).trans (fm' k w y' hk0 hw hy' r b')
    · have : op i k ε Qr L l m := by rw [e2]; exact mem_Qr.mpr ⟨hi, hk, hi0, hk0, x', y', hx', hy', a', b', q⟩
      obtain ⟨_, _, _, _, w, w', hw, hw', p, r, q⟩ := mem_Qr.mp this
      rw [hl.1.2.2 i x w hi0 hx hw a p, fm k y w' hk0 hy hw' b r]; exact q
    · have : op i k ε Qr L l' m' := by rw [← e2]; exact mem_Qr.mpr ⟨hi, hk, hi0, hk0, x, y, hx, hy, a, b, q⟩
      obtain ⟨_, _, _, _, w, w', hw, hw', p, r, q⟩ := mem_Qr.mp this
      rw [hl2.1.2.2 i x' w hi0 hx' hw a' p, fm' k y' w' hk0 hy' hw' b' r]; exact q
  have f0 : ∀ i x y, i ≠ emp → x ε V L → y ε V L → oq i x ε b0 → oq i y ε b0 → x = y := fun i x y h0 hx hy a b => t0.2 i x y ((m0 h0 hx).mp a).1 ((m0 h0 hy).mp b).1
  have cc : ∀ {i x x' w}, i ε om → i ≠ emp → x ε V L → x' ε V L → oq i x ε l → oq i x' ε l' → w ε c → (x' = w ↔ x = w) ∧ (adj x' w ↔ adj x w) := by
    intro i x x' w hi h0 hx hx' a a' hw
    have wV := hc.sub hw
    by_cases k : Le (sq w) (sh u)
    · obtain ⟨m, hm⟩ := (ec w).mp hw
      have td := t0.dom hm
      have wb := (m0 td.2.2.1 wV).mpr ⟨hm, k⟩
      exact cmp b0 b0 f0 f0 r4 r5 i m x x' w w hi (om_trn n hn _ td.1) h0 td.2.2.1 hx hx' wV wV a a' wb wb
    · have far : ∀ x, x ε V L → Le (sq x) u → x ≠ w ∧ ¬ adj x w := fun x hx q =>
        ⟨fun e => k (e ▸ q.trans (hu.le hL)), fun e => k ((adj_cp hx wV e).2.trans (q.sh hL (V_sq hx) hu))⟩
      have a1 := far x hx (hl.2 i x hi h0 hx a); have a2 := far x' hx' (hl2.2 i x' hi h0 hx' a')
      exact ⟨iff_of_false a2.1 a1.1, iff_of_false a2.2 a1.2⟩
  have dO : D1 fun p : U => (∃ i x x', i ε om ∧ i ≠ emp ∧ x ε V L ∧ x' ε V L ∧ oq i x ε l ∧ oq i x' ε l' ∧ p = op x' x) ∨ ∃ w, w ε c ∧ p = op w w := by unfold Ne; dfn
  obtain ⟨O, pO, mO⟩ : ∃ O : U, (∀ p, p ε O → ∃ x' x, x' ε V L ∧ x ε V L ∧ p = op x' x) ∧ ∀ x' x, op x' x ε O ↔ (∃ i, i ε om ∧ i ≠ emp ∧ x ε V L ∧ x' ε V L ∧ oq i x ε l ∧ oq i x' ε l') ∨ (x' ε c ∧ x' = x) := by
    refine ⟨mk fun p => p ε prod (V L) (V L) ∧ ((∃ i x x', i ε om ∧ i ≠ emp ∧ x ε V L ∧ x' ε V L ∧ oq i x ε l ∧ oq i x' ε l' ∧ p = op x' x) ∨ ∃ w, w ε c ∧ p = op w w), fun p hp => mem_prod.mp ((mem_sep dO).mp hp).1, fun x' x => (mem_sep dO).trans ⟨?_, ?_⟩⟩
    · rintro ⟨_, ⟨i, y, y', a, b, c, d, e, f, g⟩ | ⟨w, a, b⟩⟩
      · obtain ⟨rfl, rfl⟩ := op_inj.mp g; exact .inl ⟨i, a, b, c, d, e, f⟩
      · obtain ⟨rfl, rfl⟩ := op_inj.mp b; exact .inr ⟨a, rfl⟩
    · rintro (⟨i, a, b, c, d, e, f⟩ | ⟨a, rfl⟩)
      · exact ⟨by simp [c, d], .inl ⟨i, x, x', a, b, c, d, e, f, rfl⟩⟩
      · exact ⟨by simp [hc.sub a], .inr ⟨x', a, rfl⟩⟩
  have asy : ∀ {x y : U}, adj x y ↔ adj y x := Or.comm
  have hO : PIs L O := by
    refine ⟨pO, fun x' x y' y h h' => ?_⟩
    rcases (mO _ _).mp h with ⟨i, a1, a2, a3, a4, a5, a6⟩ | ⟨h1, rfl⟩ <;> rcases (mO _ _).mp h' with ⟨k, b1, b2, b3, b4, b5, b6⟩ | ⟨h2, rfl⟩
    · obtain ⟨w, w1, w2, w3⟩ := back i x a1 a2 a3 a5
      have := cmp l l' hl.1.2.2 hl2.1.2.2 r2 r3 i k x x' y y' a1 b1 a2 b2 a3 a4 b3 b4 a5 a6 b5 b6
      exact ⟨by rw [hl2.1.2.2 i x' w a2 a4 w1 a6 w2, w3], this.1, this.2⟩
    · obtain ⟨w, w1, w2, w3⟩ := back i x a1 a2 a3 a5
      have := cc a1 a2 a3 a4 a5 a6 h2
      exact ⟨by rw [hl2.1.2.2 i x' w a2 a4 w1 a6 w2, w3], this.1, this.2⟩
    · have := cc b1 b2 b3 b4 b5 b6 h1
      exact ⟨rfl, by rw [eq_comm, this.1, eq_comm], by rw [asy, this.2, asy]⟩
    · exact ⟨rfl, Iff.rfl, Iff.rfl⟩
  obtain ⟨c1, hc1, k1⟩ := hl.1.fin; obtain ⟨c2, hc2, k2⟩ := hl2.1.fin
  obtain ⟨m1, hm1, q1⟩ := hc1.bd; obtain ⟨m2, hm2, q2⟩ := hc2.bd; obtain ⟨m3, hm3, q3⟩ := hc.bd
  obtain ⟨g, hg, gO⟩ := homog hO
    ⟨uni m2 m3, om_max hm2 hm3, fun x' x h => by
      rw [mem_uni]; rcases (mO _ _).mp h with ⟨i, a, b, c, d, e, f⟩ | ⟨h, _⟩; exacts [.inl (q2 _ (k2 i x' a b d f)), .inr (q3 _ h)]⟩
    ⟨uni m1 m3, om_max hm1 hm3, fun x' x h => by
      rw [mem_uni]; rcases (mO _ _).mp h with ⟨i, a, b, c, d, e, f⟩ | ⟨h, e⟩; exacts [.inl (q1 _ (k1 i x a b c e)), .inr (q3 _ (e ▸ h))]⟩
  have gl : act L g l' = l := (hl2.1.act hg).ext hl.1 fun i x a b hx => by
    constructor
    · intro e
      rw [← hg.ri hx, act_tup hg hl2.1.1 a (hg.iv.V hx)] at e
      obtain ⟨y, hy, k, _⟩ := forw i _ a b (hg.iv.V hx) e
      have := hg.fn.ap (gO _ ((mO _ _).mpr (.inl ⟨i, a, b, hy, hg.iv.V hx, k, e⟩)))
      rw [hg.ri hx] at this; rw [this]; exact k
    · intro e
      obtain ⟨x', hx', k, _⟩ := back i x a b hx e
      have := hg.fn.ap (gO _ ((mO _ _).mpr (.inl ⟨i, a, b, hx, hx', e, k⟩)))
      rw [← this, act_tup hg hl2.1.1 a hx']; exact k
  have fix := sup g hg fun w hw => hg.fn.ap (gO _ ((mO _ _).mpr (.inr ⟨hw, rfl⟩)))
  rw [← fix, ← gl]; exact (act_mem hg hY).mpr hl'

end ZR

/-! Part 11. Cantor–Bernstein inside the model, with a symmetry clause. -/
namespace ZR
universe u
variable {U : Type u} [ZF U]
/-- the explicit Cantor–Bernstein relation -/
def CBZ (A B : U) (f h : U → U) (a : U) : Prop := a ε A ∧ ∀ W, ((∀ a, a ε A → (∀ b, b ε B → ¬ h b = a) → a ε W) ∧ ∀ a, a ε A → a ε W → h (f a) ε W) → a ε W
def CBR (A B : U) (f h : U → U) (a b : U) : Prop := (CBZ A B f h a ∧ b = f a) ∨ (¬ CBZ A B f h a ∧ a = h b)
theorem CBt0 {A B : U} {f h : U → U} (df : ∀ k, Dt true fun v : ℕ → U => f (v k)) (dh : ∀ k, Dt true fun v : ℕ → U => h (v k))
    (fA : ∀ a, a ε A → f a ε B) (hB : ∀ b, b ε B → h b ε A) (fi : ∀ a a', a ε A → a' ε A → f a = f a' → a = a') (hi : ∀ b b', b ε B → b' ε B → h b = h b' → b = b') :
    ∃ R : U → U → Prop, (∀ a b, R a b ↔ CBR A B f h a b) ∧ (∀ i k, Df true fun v : ℕ → U => R (v i) (v k)) ∧ (∀ a, a ε A → ∃ b, b ε B ∧ R a b) ∧ (∀ b, b ε B → ∃ a, a ε A ∧ R a b) ∧
      (∀ a a' b b', a ε A → a' ε A → b ε B → b' ε B → R a b → R a' b' → (a = a' ↔ b = b')) ∧
      ∀ s s' : U → U, (∀ k, Dt true fun v : ℕ → U => s (v k)) → (∀ k, Dt true fun v : ℕ → U => s' (v k)) → (∀ x, s (s' x) = x) → (∀ x, s' (s x) = x) →
        (∀ a, a ε A → s a ε A ∧ s' a ε A) → (∀ b, b ε B → s b ε B ∧ s' b ε B) → (∀ a, a ε A → f (s a) = s (f a) ∧ f (s' a) = s' (f a)) →
        (∀ b, b ε B → h (s b) = s (h b) ∧ h (s' b) = s' (h b)) → ∀ a b, a ε A → b ε B → R a b → R (s a) (s b) := by
  let Cls : U → Prop := fun W => (∀ a, a ε A → (∀ b, b ε B → ¬ h b = a) → a ε W) ∧ ∀ a, a ε A → a ε W → h (f a) ε W
  have dhf : ∀ k, Dt true fun v : ℕ → U => h (f (v k)) := fun k => (dh 0).sub (fun _ v => f (v k)) (fun _ => df k) |> fun q => by
    have q' : Df true fun v : ℕ → U => ∃ y, y = f (v (k+1)) ∧ v 0 = h y := by
      refine Df.ex (Df.and (Df.eq (Dt.var 0) (df _)) (Df.eq (Dt.var _) (dh 0)))
    exact q'.congr fun v => by simp
  have dC : ∀ k, Df true fun v : ℕ → U => Cls (v k) := fun k => by
    refine Df.and (Df.all (Df.imp (by dfn) (Df.imp (Df.all (Df.imp (by dfn) (Df.neg (Df.eq (dh _) (by dfn))))) (by dfn)))) (Df.all (Df.imp (by dfn) (Df.imp (by dfn) (Df.mem (dhf _) (by dfn)))))
  have dZ : D1 fun a : U => ∀ W, Cls W → a ε W := Df.all (Df.imp (dC _) (by dfn))
  obtain ⟨Z, mZ⟩ : ∃ Z : U, ∀ a, a ε Z ↔ a ε A ∧ ∀ W, Cls W → a ε W := ⟨_, fun a => mem_sep dZ⟩
  have clsZ : ∀ a, a ε A → (∀ b, b ε B → ¬ h b = a) → a ε Z := fun a ha k => (mZ a).mpr ⟨ha, fun W hW => hW.1 a ha k⟩
  have stZ : ∀ a, a ε Z → h (f a) ε Z := fun a ha => by
    have ha := (mZ a).mp ha
    exact (mZ _).mpr ⟨hB _ (fA a ha.1), fun W hW => hW.2 a ha.1 (ha.2 W hW)⟩
  have least : ∀ {P : U → Prop}, D1 P → (∀ a, a ε A → (∀ b, b ε B → ¬ h b = a) → P a) → (∀ a, a ε Z → P a → P (h (f a))) → ∀ a, a ε Z → P a := by
    intro P dP p1 p2 a ha
    have := ((mZ a).mp ha).2 (mk fun x => x ε Z ∧ P x) ⟨fun a ha k => (mem_sep dP).mpr ⟨clsZ a ha k, p1 a ha k⟩, fun a _ h => by
      rw [mem_sep dP] at h ⊢; exact ⟨stZ a h.1, p2 a h.1 h.2⟩⟩
    exact ((mem_sep dP).mp this).2
  have inv : ∀ a, a ε Z → (∀ b, b ε B → ¬ h b = a) ∨ ∃ a', a' ε Z ∧ a = h (f a') := by
    refine least (P := fun a => (∀ b, b ε B → ¬ h b = a) ∨ ∃ a', a' ε Z ∧ a = h (f a')) ?_ (fun a _ k => .inl k) (fun a ha _ => .inr ⟨a, ha, rfl⟩)
    exact Df.or (Df.all (Df.imp (by dfn) (Df.neg (Df.eq (dh _) (by dfn))))) (Df.ex (Df.and (by dfn) (Df.eq (by dfn) (dhf _))))
  refine ⟨fun a b => (a ε Z ∧ b = f a) ∨ (¬ a ε Z ∧ a = h b), fun a b => by rw [CBR, show CBZ A B f h a ↔ a ε Z from (mZ a).symm], fun i k => ?_, fun a ha => ?_, fun b hb => ?_, fun a a' b b' ha ha' hb hb' r r' => ?_, ?_⟩
  · exact Df.or (Df.and (by dfn) (Df.eq (by dfn) (df _))) (Df.and (by dfn) (Df.eq (by dfn) (dh _)))
  · by_cases q : a ε Z
    · exact ⟨f a, fA a ha, .inl ⟨q, rfl⟩⟩
    · by_contra r
      refine q (clsZ a ha fun b hb e => r ⟨b, hb, .inr ⟨q, e.symm⟩⟩)
  · by_cases q : h b ε Z
    · rcases inv _ q with k | ⟨a', ha', e⟩
      · exact absurd rfl (k b hb)
      · have hA := ((mZ a').mp ha').1
        exact ⟨a', hA, .inl ⟨ha', hi _ _ hb (fA _ hA) e⟩⟩
    · exact ⟨h b, hB b hb, .inr ⟨q, rfl⟩⟩
  · rcases r with ⟨p, e⟩ | ⟨p, e⟩ <;> rcases r' with ⟨p', e'⟩ | ⟨p', e'⟩
    · rw [e, e']; exact ⟨fun k => by rw [k], fi _ _ ha ha'⟩
    · refine iff_of_false (fun k => p' (k ▸ p)) fun k => p' ?_
      rw [e', ← k, e]; exact stZ a p
    · refine iff_of_false (fun k => p (k ▸ p')) fun k => p ?_
      rw [e, k, e']; exact stZ a' p'
    · rw [e, e']; exact ⟨hi _ _ hb hb', fun k => by rw [k]⟩
  · intro s s' ds ds' ss' s's sA sB fs hs
    have half : ∀ s s' : U → U, (∀ k, Dt true fun v : ℕ → U => s (v k)) → (∀ x, s' (s x) = x) → (∀ a, a ε A → s a ε A) → (∀ b, b ε B → s' b ε B) →
        (∀ a, a ε A → f (s a) = s (f a)) → (∀ b, b ε B → h (s b) = s (h b)) → (∀ b, b ε B → h (s' b) = s' (h b)) → ∀ a, a ε Z → s a ε Z := by
      intro s s' ds s's sA sB fs hs hs'
      refine least (P := fun a => s a ε Z) (Df.mem (ds _) (by dfn)) (fun a ha k => clsZ _ (sA a ha) fun b hb e => k (s' b) (sB b hb) (by rw [hs' b hb, e, s's])) ?_
      intro a ha k
      have hA := ((mZ a).mp ha).1
      rw [← hs _ (fA a hA), ← fs a hA]; exact stZ _ k
    have h1 := half s s' ds s's (fun a ha => (sA a ha).1) (fun b hb => (sB b hb).2) (fun a ha => (fs a ha).1) (fun b hb => (hs b hb).1) (fun b hb => (hs b hb).2)
    have h2 := half s' s ds' ss' (fun a ha => (sA a ha).2) (fun b hb => (sB b hb).1) (fun a ha => (fs a ha).2) (fun b hb => (hs b hb).2) (fun b hb => (hs b hb).1)
    intro a b ha hb r
    rcases r with ⟨p, e⟩ | ⟨p, e⟩
    · exact .inl ⟨h1 a p, by rw [e, (fs a ha).1]⟩
    · exact .inr ⟨fun q => p (by have := h2 _ q; rwa [s's] at this), by rw [e, (hs b hb).1]⟩
end ZR

namespace ZR
universe u
variable {U : Type u} [ZF U] {L : U}
/-! ### D(u) and the set of its symmetric subsets -/
variable (L)
noncomputable def D (u : U) : U := mk fun S => S ε pw (uni (sg emp) (X L u)) ∧ emp ε S ∧ Sym L S
noncomputable def PD (u : U) : U := mk fun T => T ε pw (uni (sg emp) (D L u)) ∧ emp ε T ∧ Sym L T
theorem Dt.D' : Dt false fun v : ℕ → U => D (v 0) (v 1) := by unfold D; dfn
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s2 Dt.D')
theorem Dt.PD' : Dt false fun v : ℕ → U => PD (v 0) (v 1) := by unfold PD; dfn
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s2 Dt.PD')
variable {L}
theorem mem_D {u S : U} : S ε D L u ↔ emp ε S ∧ (∀ l, l ε S → l = emp ∨ l ε X L u) ∧ Sym L S := by
  refine (mem_sep (by dfn)).trans ?_
  rw [mem_pw]; simp only [sb, mem_uni, mem_sg]; tauto
theorem mem_PD {u T : U} : T ε PD L u ↔ emp ε T ∧ (∀ S, S ε T → S = emp ∨ S ε D L u) ∧ Sym L T := by
  refine (mem_sep (by dfn)).trans ?_
  rw [mem_pw]; simp only [sb, mem_uni, mem_sg]; tauto
theorem D_ne {u S : U} (h : S ε D L u) : S ≠ emp := fun e => nmem_emp emp (e ▸ (mem_D.mp h).1)
theorem D_act {u S g : U} (hg : Au L g) (h : S ε D L u) : act L g S ε D L u := by
  rw [mem_D] at h ⊢
  refine ⟨act_mark h.1, fun l hl => ?_, h.2.2.act hg⟩
  obtain ⟨t, ht, rfl⟩ := (act_set h.1).mp hl
  rcases h.2.1 t ht with rfl | k; exacts [.inl (act_emp g), .inr (X_act hg k)]
theorem PD_act {u S g : U} (hg : Au L g) (h : S ε PD L u) : act L g S ε PD L u := by
  rw [mem_PD] at h ⊢
  refine ⟨act_mark h.1, fun l hl => ?_, h.2.2.act hg⟩
  obtain ⟨t, ht, rfl⟩ := (act_set h.1).mp hl
  rcases h.2.1 t ht with rfl | k; exacts [.inl (act_emp g), .inr (D_act hg k)]
/-- tuples are symmetric -/
theorem TT.sym {l : U} (h : TT L l) : Sym L l := by
  obtain ⟨c, hc, k⟩ := h.fin
  refine ⟨c, hc, fun g hg q => (h.act hg).ext h fun i x a b hx => ⟨fun e => ?_, fun e => ?_⟩⟩
  · rw [← hg.ri hx, act_tup hg h.1 a (hg.iv.V hx)] at e
    have := q _ (k i _ a b (hg.iv.V hx) e)
    rw [hg.ri hx] at this; rw [this]; exact e
  · have := q x (k i x a b hx e)
    rw [← this, act_tup hg h.1 a hx]; exact e
theorem Sym.map {F : U → U} {b : U} (h : Sym L b) (k : ∀ g, Au L g → ZR.act L g (F b) = F (ZR.act L g b)) : Sym L (F b) := by
  obtain ⟨c, hc, q⟩ := h; exact ⟨c, hc, fun g hg r => by rw [k g hg, q g hg r]⟩
theorem E1_D {u b : U} (h : TT L b) : E1 L u b ε D L u := mem_D.mpr ⟨E1_mk u b, fun l => E1_X, h.sym.map (F := E1 L u) fun g hg => E1_act hg h⟩
variable (L)
noncomputable def upp (u S : U) : U := uni (sg emp) (mk fun z => ∃ b, b ε S ∧ b ≠ emp ∧ z = E1 L u b)
noncomputable def dnn (u T : U) : U := uni (sg emp) (mk fun b => b ε X L (sh u) ∧ E2 L u b ε T)
theorem Dt.upp' : Dt false fun v : ℕ → U => upp (v 0) (v 1) (v 2) := by unfold upp Ne; dfn
theorem Dt.dnn' : Dt false fun v : ℕ → U => dnn (v 0) (v 1) (v 2) := by unfold dnn; dfn
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s3 Dt.upp')
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s3 Dt.dnn')
variable {L}
theorem mem_upp {u S z : U} : z ε upp L u S ↔ z = emp ∨ ∃ b, b ε S ∧ b ≠ emp ∧ z = E1 L u b := by
  rw [upp, mem_uni, mem_sg, mem_mk (isS_im' S (by unfold Ne; dfn) (by dfn))]
theorem mem_dnn {u T b : U} : b ε dnn L u T ↔ b = emp ∨ b ε X L (sh u) ∧ E2 L u b ε T := by
  rw [dnn, mem_uni, mem_sg, mem_sep (by dfn)]
theorem D_X {u S b : U} (h : S ε D L u) (k : b ε S) (n : b ≠ emp) : b ε X L u := ((mem_D.mp h).2.1 b k).resolve_left n
theorem X_TT {u b : U} (h : b ε X L u) : TT L b := ((mem_X L).mp h).1
theorem upp_act {u g S : U} (hg : Au L g) (h : S ε D L (sh u)) : act L g (upp L u S) = upp L u (act L g S) := by
  refine eqv (F := upp L u) (T := fun S => S ε D L (sh u)) (fun _ => mem_upp.mpr (.inl rfl)) (fun g b => D_act) (fun g S z hg h hz => ?_) hg h
  rcases mem_upp.mp hz with rfl | ⟨b, hb, n, rfl⟩
  · rw [act_emp]; exact mem_upp.mpr (.inl rfl)
  · exact mem_upp.mpr (.inr ⟨act L g b, (act_mem hg (mem_D.mp h).1).mpr hb, fun e => n ((act_inj hg).mp (e.trans (act_emp g).symm)), E1_act hg (X_TT (D_X h hb n))⟩)
theorem dnn_act {u g T : U} (hg : Au L g) (h : T ε PD L u) : act L g (dnn L u T) = dnn L u (act L g T) := by
  refine eqv (F := dnn L u) (T := fun S => S ε PD L u) (fun _ => mem_dnn.mpr (.inl rfl)) (fun g b => PD_act) (fun g S z hg h hz => ?_) hg h
  rcases mem_dnn.mp hz with rfl | ⟨hb, k⟩
  · rw [act_emp]; exact mem_dnn.mpr (.inl rfl)
  · refine mem_dnn.mpr (.inr ⟨X_act hg hb, ?_⟩)
    rw [← E2_act hg (X_TT hb)]; exact (act_mem hg (mem_PD.mp h).1).mpr k
theorem upp_PD {u S : U} (h : S ε D L (sh u)) : upp L u S ε PD L u :=
  mem_PD.mpr ⟨mem_upp.mpr (.inl rfl), fun z hz => (mem_upp.mp hz).imp id fun ⟨b, hb, n, e⟩ => e ▸ E1_D (X_TT (D_X h hb n)),
    (mem_D.mp h).2.2.map (F := upp L u) fun g hg => upp_act hg h⟩
theorem dnn_D {u T : U} (h : T ε PD L u) : dnn L u T ε D L (sh u) :=
  mem_D.mpr ⟨mem_dnn.mpr (.inl rfl), fun z hz => (mem_dnn.mp hz).imp id fun h => h.1, (mem_PD.mp h).2.2.map (F := dnn L u) fun g hg => dnn_act hg h⟩
theorem upp_inj (hL : On L) {u S T : U} (hu : Sq L u) (h : S ε D L (sh u)) (k : T ε D L (sh u)) (e : upp L u S = upp L u T) : S = T := by
  have one : ∀ S T, S ε D L (sh u) → T ε D L (sh u) → upp L u S = upp L u T → sb S T := by
    intro S T h k e b hb
    by_cases n : b = emp
    · rw [n]; exact (mem_D.mp k).1
    · have : E1 L u b ε upp L u T := e ▸ mem_upp.mpr (.inr ⟨b, hb, n, rfl⟩)
      obtain ⟨b', hb', n', e'⟩ := (mem_upp.mp this).resolve_left (D_ne (E1_D (X_TT (D_X h hb n))))
      rw [E1_inj hL hu (D_X h hb n) (D_X k hb' n') e']; exact hb'
  exact sb_ext (one S T h k e) (one T S k h e.symm)
theorem dnn_inj (hL : On L) {u S T : U} (hu : Sq L u) (h : S ε PD L u) (k : T ε PD L u) (e : dnn L u S = dnn L u T) : S = T := by
  have one : ∀ S T, S ε PD L u → T ε PD L u → dnn L u S = dnn L u T → sb S T := by
    intro S T h k e Y hY
    by_cases n : Y = emp
    · rw [n]; exact (mem_PD.mp k).1
    · have hD := mem_D.mp (((mem_PD.mp h).2.1 Y hY).resolve_left n)
      obtain ⟨b, hb, eb⟩ := E2_onto hL hu hD.1 hD.2.1 hD.2.2
      have : b ε dnn L u T := e ▸ mem_dnn.mpr (.inr ⟨hb, by rw [eb]; exact hY⟩)
      have := ((mem_dnn.mp this).resolve_left (X_ne hb)).2
      rwa [eb] at this
  exact sb_ext (one S T h k e) (one T S k h e.symm)

end ZR

/-! Part 12. The critical sequence of a nontrivial elementary embedding. -/
namespace ZR
universe u
section
variable {U : Type u} [ZF U]
/-! ### Rank -/
noncomputable def Grk (x s : U) : U := un (mk fun z => ∃ t, t ε s ∧ z = su t)
theorem Dt.Grk' : Dt false fun v : ℕ → U => Grk (v 0) (v 1) := by unfold Grk; dfn
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s2 Dt.Grk')
noncomputable def rk (x : U) : U := rc Grk x
theorem Dt.rk' : Dt false fun v : ℕ → U => rk (v 0) := Dt.rc (G := fun _ => Grk) (by dfn) (Dt.var 0)
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Dt.s1 Dt.rk')
theorem mem_rk {x z : U} : z ε rk x ↔ ∃ t, t ε x ∧ z ε su (rk t) := by
  have e : rk x = Grk x (mk fun z => ∃ t, t ε x ∧ z = rk t) := rc_eq (G := Grk) (by dfn) x
  rw [e, Grk, mem_im (by dfn)]
  constructor
  · rintro ⟨n, hn, h⟩; obtain ⟨t, ht, rfl⟩ := (mem_mk (isS_im x (by dfn))).mp hn; exact ⟨t, ht, h⟩
  · rintro ⟨t, ht, h⟩; exact ⟨rk t, (mem_mk (isS_im x (by dfn))).mpr ⟨t, ht, rfl⟩, h⟩
theorem rk_lt {t x : U} (h : t ε x) : rk t ε rk x := mem_rk.mpr ⟨t, h, by simp⟩
theorem On_rk (x : U) : On (rk x) := by
  refine ep_ind (P := fun x => On (rk x)) (by dfn) (fun x ih => ⟨fun y hy z hz => ?_, fun y hy => ?_⟩) x
  · obtain ⟨t, ht, h⟩ := mem_rk.mp hy
    exact mem_rk.mpr ⟨t, ht, (ih t ht).su.1 y h z hz⟩
  · obtain ⟨t, ht, h⟩ := mem_rk.mp hy; exact (ih t ht).su.2 y h
end
section
variable {U : Type u} [ZFR U]
/-- elementarity, for definable predicates and definable terms -/
theorem el {P : (ℕ → U) → Prop} (h : Df false P) (v : ℕ → U) : P v ↔ P fun n => j (v n) := by
  obtain ⟨a, w, p, q⟩ := h; rw [q, q]; exact ZFR.elem a (p rfl) w v
theorem jt {t : (ℕ → U) → U} (h : Dt false t) (v : ℕ → U) : j (t v) = t fun n => j (v n) := (el h (cons (t v) v)).mp rfl
theorem j_mem {x y : U} : x ε y ↔ j x ε j y := el (P := fun v => v 0 ε v 1) (by dfn) (cons x fun _ => y)
theorem j_eq {x y : U} : x = y ↔ j x = j y := el (P := fun v => v 0 = v 1) (by dfn) (cons x fun _ => y)
theorem j_On {x : U} : On x ↔ On (j x) := el (P := fun v => On (v 0)) (by dfn) (fun _ => x)
theorem j_rk (x : U) : j (rk x) = rk (j x) := jt (t := fun v => rk (v 0)) (by dfn) (fun _ => x)
theorem j_emp : j (emp : U) = emp := jt (t := fun _ => emp) (by dfn) (fun _ => emp)
theorem j_su (x : U) : j (su x) = su (j x) := jt (t := fun v => su (v 0)) (by dfn) (fun _ => x)
theorem j_app (f x : U) : j (app f x) = app (j f) (j x) := jt (t := fun v => app (v 0) (v 1)) (by dfn) (cons f fun _ => x)
theorem j_nat {n : U} (h : n ε om) : j n = n := om_ind (P := fun n => j n = n) (by dfn) j_emp (fun n _ e => by rw [j_su, e]) n h
/-- if every ordinal is fixed, then j is the identity -/
theorem fixed (h : ∀ a : U, On a → j a = a) (x : U) : j x = x := by
  have key : ∀ a : U, ∀ x, rk x = a → j x = x := by
    refine ep_ind (P := fun a => ∀ x, rk x = a → j x = x) (by dfn) fun a ih x e => ?_
    subst e
    have r : rk (j x) = rk x := by rw [← j_rk]; exact h _ (On_rk x)
    refine ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩
    · have := ih _ (r ▸ rk_lt hy) y rfl
      rw [← this] at hy; exact j_mem.mpr hy
    · rw [← ih _ (rk_lt hy) y rfl]; exact j_mem.mp hy
  exact key _ x rfl
/-- the critical point -/
theorem crit : ∃ k : U, On k ∧ k ε j k := by
  by_contra H
  obtain ⟨x, hx⟩ := ZFR.nontriv (U := U)
  refine hx (fixed (fun a => ep_ind (P := fun a => On a → j a = a) (by dfn) (fun a ih ha => ?_) a) x)
  rcases ha.tri (j_On.mp ha) with h | h | h
  · exact absurd ⟨a, ha, h⟩ H
  · exact h.symm
  · exact (j_eq.mpr (ih _ h (ha.mem h)))
section
variable (k : U)
noncomputable def Gcr (x s : U) : U := uni k (un (mk fun z => ∃ t, t ε s ∧ z = j t))
theorem Gcr_D : Df true fun v : ℕ → U => v 0 = Gcr k (v 1) (v 2) := by unfold Gcr; dfn
/-- the iterates of the critical point -/
noncomputable def cr (n : U) : U := rc (Gcr k) n
theorem cr_D : D2 fun y x : U => y = cr k x := rc_D (Gcr_D k)
theorem mem_cr {n z : U} : z ε cr k n ↔ z ε k ∨ ∃ m, m ε n ∧ z ε j (cr k m) := by
  rw [cr, rc_eq (Gcr_D k), Gcr, mem_uni, mem_im (by dfn)]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨t, ht, h⟩; obtain ⟨m, hm, rfl⟩ := (mem_mk (isS_im n (cr_D k))).mp ht; exact ⟨m, hm, h⟩
  · rintro ⟨m, hm, h⟩; exact ⟨cr k m, (mem_mk (isS_im n (cr_D k))).mpr ⟨m, hm, rfl⟩, h⟩
variable {k} (hk : On k) (hj : k ε j k)
include hk hj
theorem cr_zero : cr k emp = k := ext fun z => by rw [mem_cr]; exact ⟨fun h => h.resolve_right fun ⟨m, hm, _⟩ => nmem_emp m hm, .inl⟩
theorem cr_step {n : U} (h : On (cr k n) ∧ cr k n ε j (cr k n)) : cr k (su n) = j (cr k n) := ext fun z => by
  have : z ε cr k (su n) ↔ z ε cr k n ∨ z ε j (cr k n) := by
    rw [mem_cr, mem_cr k (n := n)]; simp only [mem_su]
    constructor
    · rintro (a | ⟨m, a | rfl, b⟩); exacts [.inl (.inl a), .inl (.inr ⟨m, a, b⟩), .inr b]
    · rintro ((a | ⟨m, a, b⟩) | b); exacts [.inl a, .inr ⟨m, .inl a, b⟩, .inr ⟨n, .inr rfl, b⟩]
  rw [this]; exact ⟨fun q => q.elim ((j_On.mp h.1).1 _ h.2 z) id, .inr⟩
theorem cr_inc : ∀ n, n ε om → On (cr k n) ∧ cr k n ε j (cr k n) := by
  have d : Dt true fun v : ℕ → U => cr k (v 0) := cr_D k
  refine om_ind (P := fun n => On (cr k n) ∧ cr k n ε j (cr k n)) (Df.and (Df.s1 Df.On' d) (Df.mem d (Dt.ap d))) ?_ fun n hn h => ?_
  · rw [cr_zero hk hj]; exact ⟨hk, hj⟩
  · rw [cr_step hk hj h]; exact ⟨j_On.mp h.1, j_mem.mp h.2⟩
end
/-- Step 1: an ordinal L and an increasing sequence s : ω → L with j(L) = L and j(s) = s⁻ -/
theorem step1 : ∃ L s : U, On L ∧ Sq L s ∧ j L = L ∧ j s = sh s := by
  obtain ⟨k, hk, hj⟩ := crit (U := U)
  have inc := cr_inc hk hj
  have st := fun n hn => cr_step hk hj (inc n hn)
  obtain ⟨L, hL⟩ : ∃ L : U, ∀ z, z ε L ↔ ∃ n, n ε om ∧ z ε cr k n := ⟨_, fun z => mem_im (cr_D k)⟩
  have oL : On L := ⟨fun x hx y hy => by
      obtain ⟨n, hn, h⟩ := (hL x).mp hx; exact (hL y).mpr ⟨n, hn, (inc n hn).1.1 x h y hy⟩, fun y hy => by
      obtain ⟨n, hn, h⟩ := (hL y).mp hy; exact (inc n hn).1.2 y h⟩
  have mL : ∀ n, n ε om → cr k n ε L := fun n hn => (hL _).mpr ⟨su n, su_om hn, by rw [st n hn]; exact (inc n hn).2⟩
  obtain ⟨s, fs, as⟩ : ∃ s : U, Fn om L s ∧ ∀ n, n ε om → app s n = cr k n := ⟨_, lam (cr_D k) mL⟩
  have ss : Sq L s := ⟨fs, fun n hn => by rw [as n hn, as _ (su_om hn), st n hn]; exact (inc n hn).2⟩
  have aj : ∀ n, n ε om → app (j s) n = app s (su n) := fun n hn => by
    have := j_app s n; rw [j_nat hn] at this; rw [← this, as n hn, as _ (su_om hn), st n hn]
  have jL : j L = L := by
    have a := (el (P := fun v : ℕ → U => ∀ z, z ε v 0 ↔ ∃ n, n ε om ∧ z ε app (v 1) n) (by dfn) (cons L fun _ => s)).mp fun z => by
      show z ε L ↔ ∃ n, n ε om ∧ z ε app s n
      rw [hL]; exact exists_congr fun n => and_congr_right fun hn => by rw [as n hn]
    refine ext fun z => (a z).trans ?_
    show (∃ n, n ε om ∧ z ε app (j s) n) ↔ _
    rw [hL]
    constructor
    · rintro ⟨n, hn, h⟩; rw [aj n hn, as _ (su_om hn)] at h; exact ⟨su n, su_om hn, h⟩
    · rintro ⟨n, hn, h⟩
      refine ⟨n, hn, ?_⟩
      rw [aj n hn, as _ (su_om hn), st n hn]; exact (j_On.mp (inc n hn).1).1 _ (inc n hn).2 z h
  have sj : Sq L (j s) := by
    have := (el (P := fun v : ℕ → U => Sq (v 0) (v 1)) (by dfn) (cons L fun _ => s)).mp ss
    have q : Sq (j L) (j s) := this
    rwa [jL] at q
  exact ⟨L, s, oL, ss, jL, sj.1.ext ss.sh.1 fun n hn => by rw [aj n hn, sh_ap ss hn]⟩
end
end ZR

/-! Checks on the definitions of NF and of stratified formulas. -/
namespace ZR
universe u
theorem nf_not_empty (E : PEmpty.{u+1} → PEmpty.{u+1} → Prop) : ¬ NFdef.NF E := fun h => h.1.elim fun x => nomatch x
theorem nf_not_one (E : PUnit.{u+1} → PUnit.{u+1} → Prop) : ¬ NFdef.NF E := fun h => by
  obtain ⟨y, hy⟩ := h.2.2 (.eq 0 0) (fun _ => 0) rfl (fun _ => ⟨⟩) 0
  obtain ⟨z, hz⟩ := h.2.2 (.neg (.eq 0 0)) (fun _ => 0) rfl (fun _ => ⟨⟩) 0
  exact ((hz ⟨⟩).mp ((hy ⟨⟩).mpr rfl)) rfl
theorem russell_not_strat (ty : ℕ → ℕ) : ¬ NFdef.Strat ty (.neg (.mem 0 0)) := by simp [NFdef.Strat]
end ZR

/-! Part 13. The direct route: from ZFR to NF through the levels D(s), D(s⁻), D(s⁻⁻), .... -/
namespace ZR
universe u
section
variable {U : Type u} [ZF U]
/-- the bijection P(u) from D(u⁻) to the power set of D(u), as a relation defined from L and u -/
def PP (L u a b : U) : Prop := CBR (D L (sh u)) (PD L u) (upp L u) (dnn L u) a b
theorem Df.PP' : Df false fun v : ℕ → U => PP (v 0) (v 1) (v 2) (v 3) := by unfold PP CBR CBZ; dfn
macro_rules | `(tactic| dstep) => `(tactic| with_reducible apply Df.s4 Df.PP')
variable {L : U} (hL : On L) {u : U} (hu : Sq L u)
include hL hu
theorem PP_all : (∀ a, a ε D L (sh u) → ∃ b, b ε PD L u ∧ PP L u a b) ∧ (∀ b, b ε PD L u → ∃ a, a ε D L (sh u) ∧ PP L u a b) ∧
    (∀ a a' b b', a ε D L (sh u) → a' ε D L (sh u) → b ε PD L u → b' ε PD L u → PP L u a b → PP L u a' b' → (a = a' ↔ b = b')) ∧
    ∀ g, Au L g → ∀ a b, a ε D L (sh u) → b ε PD L u → PP L u a b → PP L u (act L g a) (act L g b) := by
  obtain ⟨R, eR, dR, tot, ont, uni', eqR⟩ := CBt0 (A := D L (sh u)) (B := PD L u) (f := upp L u) (h := dnn L u) (fun k => by dfn) (fun k => by dfn)
    (fun a => upp_PD) (fun b => dnn_D) (fun a a' h k => upp_inj hL hu h k) (fun b b' h k => dnn_inj hL hu h k)
  have e : R = PP L u := funext fun a => funext fun b => propext (eR a b)
  subst e
  exact ⟨tot, ont, uni', fun g hg => eqR (act L g) (act L (iv g)) (fun k => by dfn) (fun k => by dfn) (act_ri hg) (act_li hg) (fun a h => ⟨D_act hg h, D_act hg.iv h⟩)
      (fun b h => ⟨PD_act hg h, PD_act hg.iv h⟩) (fun a h => ⟨(upp_act hg h).symm, (upp_act hg.iv h).symm⟩) (fun b h => ⟨(dnn_act hg h).symm, (dnn_act hg.iv h).symm⟩)⟩
end
section
variable {U : Type u} [ZF U] (L s : U)
/-- s with its first n terms removed -/
noncomputable def se (n : ℕ) : U := sh^[n] s
theorem se_succ (n : ℕ) : se s (n+1) = sh (se s n) := Function.iterate_succ_apply' _ _ _
/-- the levels: pairs (n, x) with x in D(sₙ) -/
abbrev Lev : Type u := {p : ℕ × U // p.2 ε D L (se s p.1)}
variable {L s}
def lev (x : Lev L s) : ℕ := x.1.1
/-- membership between consecutive levels -/
def LIn (x y : Lev L s) : Prop := lev y = lev x + 1 ∧ ∃ b, b ε PD L (se s (lev x)) ∧ PP L (se s (lev x)) y.1.2 b ∧ x.1.2 ε b
/-- a typed formula as a formula of ZF; w(0) = L, w(2m+1) = variable m, w(2m+2) = the sequence of its level -/
def LS' : NFdef.Fm → (ℕ → U) → Prop
  | .mem i k, w => ∃ b, b ε PD (w 0) (w (2*i+2)) ∧ PP (w 0) (w (2*i+2)) (w (2*k+1)) b ∧ w (2*i+1) ε b
  | .eq i k, w => w (2*i+1) = w (2*k+1)
  | .neg a, w => ¬ LS' a w
  | .and a b, w => LS' a w ∧ LS' b w
  | .all i a, w => ∀ x, x ε D (w 0) (w (2*i+2)) → LS' a (Function.update w (2*i+1) x)
theorem LS_D : ∀ a, Df false fun w : ℕ → U => LS' a w
  | .mem i k => by unfold LS'; dfn
  | .eq i k => by unfold LS'; dfn
  | .neg a => (LS_D a).neg
  | .and a b => (LS_D a).and (LS_D b)
  | .all i a => by
    refine Df.all (P := fun x w => x ε D (w 0) (w (2*i+2)) → LS' a (Function.update w (2*i+1) x)) (Df.imp (by dfn) ?_)
    refine ((LS_D a).ren fun n => if n = 2*i+1 then 0 else n+1).congr fun v => ?_
    have : Function.update (fun n => v (n+1)) (2*i+1) (v 0) = fun n => v (if n = 2*i+1 then 0 else n+1) := by
      funext n; by_cases h : n = 2*i+1
      · subst h; simp
      · simp [Function.update_of_ne h, h]
    rw [this]
variable (L s) in
noncomputable def lmx (ty : ℕ → ℕ) (k : ℕ) (v : ℕ → U) (n : ℕ) : U := if n = 0 then L else if n % 2 = 1 then v (n/2) else se s (k + ty (n/2-1))
variable (ty : ℕ → ℕ) (k : ℕ) (v : ℕ → U)
theorem lmx0 : lmx L s ty k v 0 = L := by unfold lmx; rw [if_pos rfl]
theorem lmx1 (m) : lmx L s ty k v (2*m+1) = v m := by unfold lmx; rw [if_neg (by omega), if_pos (by omega), show (2*m+1)/2 = m by omega]
theorem lmx2 (m) : lmx L s ty k v (2*m+2) = se s (k + ty m) := by
  unfold lmx; rw [if_neg (by omega), if_neg (by omega), show (2*m+2)/2-1 = m by omega]
theorem lmx_up (i : ℕ) (x : U) : lmx L s ty k (Function.update v i x) = Function.update (lmx L s ty k v) (2*i+1) x := by
  funext n; by_cases h : n = 2*i+1
  · subst h; rw [lmx1]; simp
  · rw [Function.update_of_ne h]; unfold lmx
    by_cases h0 : n = 0
    · rw [if_pos h0, if_pos h0]
    · rw [if_neg h0, if_neg h0]
      by_cases q : n % 2 = 1
      · rw [if_pos q, if_pos q, Function.update_of_ne (by omega)]
      · rw [if_neg q, if_neg q]
omit ty k v
theorem up_val {α β : Type*} (f : α → β) (v : ℕ → α) (i : ℕ) (x : α) : (fun n => f (Function.update v i x n)) = Function.update (fun n => f (v n)) i (f x) := by
  funext n; by_cases q : n = i
  · subst q; simp
  · simp [Function.update_of_ne q]
theorem lv_up {ty : ℕ → ℕ} {k : ℕ} {v : ℕ → Lev L s} (hv : ∀ i, lev (v i) = k + ty i) {i : ℕ} {x : Lev L s} (hx : lev x = k + ty i) :
    ∀ m, lev (Function.update v i x m) = k + ty m := fun m => by
  by_cases e : m = i
  · subst e; simpa using hx
  · simpa [Function.update_of_ne e] using hv m
/-- truth in the levels is truth of the translated formula -/
theorem lv_trans (ty : ℕ → ℕ) (k : ℕ) : ∀ a, NFdef.Strat ty a → ∀ v : ℕ → Lev L s, (∀ i, lev (v i) = k + ty i) →
    (RNF.TSat LIn lev k ty a v ↔ LS' a (lmx L s ty k fun n => (v n).1.2))
  | .mem i m, h, v, hv => by
    simp only [LS', lmx0, lmx1, lmx2]
    show LIn (v i) (v m) ↔ _
    rw [LIn, hv, hv, show ty m = ty i + 1 from h]; exact and_iff_right (by omega)
  | .eq i m, h, v, hv => by
    simp only [LS', lmx1]
    show v i = v m ↔ _
    refine ⟨fun e => by rw [e], fun e => Subtype.ext (Prod.ext ?_ e)⟩
    have h1 := hv i; have h2 := hv m; rw [show ty m = ty i from h] at h2; exact h1.trans h2.symm
  | .neg a, h, v, hv => not_congr (lv_trans ty k a h v hv)
  | .and a b, h, v, hv => and_congr (lv_trans ty k a h.1 v hv) (lv_trans ty k b h.2 v hv)
  | .all i a, h, v, hv => by
    simp only [LS', lmx0, lmx2]
    show (∀ x : Lev L s, lev x = k + ty i → RNF.TSat LIn lev k ty a (Function.update v i x)) ↔ _
    constructor
    · intro H x hx
      have := (lv_trans ty k a h _ (lv_up hv (x := ⟨(k + ty i, x), hx⟩) rfl)).mp (H _ rfl)
      rwa [up_val (fun y : Lev L s => y.1.2), lmx_up] at this
    · intro H x hx
      rw [lv_trans ty k a h _ (lv_up hv hx), up_val (fun y : Lev L s => y.1.2), lmx_up]
      exact H _ (hx ▸ x.2)
/-- the action of a graph automorphism on the levels -/
noncomputable def ag {g : U} (hg : Au L g) (x : Lev L s) : Lev L s := ⟨(x.1.1, act L g x.1.2), D_act hg x.2⟩
theorem ag_iv {g : U} (hg : Au L g) (x : Lev L s) : ag hg (ag hg.iv x) = x := Subtype.ext (Prod.ext rfl (act_ri hg _))
theorem iv_ag {g : U} (hg : Au L g) (x : Lev L s) : ag hg.iv (ag hg x) = x := Subtype.ext (Prod.ext rfl (act_li hg _))
section
variable (hL : On L) (hs : ∀ n, Sq L (se s n))
include hL hs
theorem in_ag1 {g : U} (hg : Au L g) {x y : Lev L s} (h : LIn x y) : LIn (ag hg x) (ag hg y) := by
  obtain ⟨l, b, hb, p, q⟩ := h
  have hy : y.1.2 ε D L (sh (se s (lev x))) := by rw [← se_succ, ← l]; exact y.2
  exact ⟨l, act L g b, PD_act hg hb, (PP_all hL (hs _)).2.2.2 g hg _ _ hy hb p, (act_mem hg (mem_PD.mp hb).1).mpr q⟩
theorem in_ag {g : U} (hg : Au L g) (x y : Lev L s) : LIn (ag hg x) (ag hg y) ↔ LIn x y :=
  ⟨fun h => by have := in_ag1 hL hs hg.iv h; rwa [iv_ag, iv_ag] at this, in_ag1 hL hs hg⟩
theorem sat_ag {g : U} (hg : Au L g) (k : ℕ) (ty : ℕ → ℕ) : ∀ a (v : ℕ → Lev L s), RNF.TSat LIn lev k ty a (fun i => ag hg (v i)) ↔ RNF.TSat LIn lev k ty a v
  | .mem i m, v => in_ag hL hs hg _ _
  | .eq i m, v => ⟨fun h => by have := congrArg (ag hg.iv) (show ag hg (v i) = ag hg (v m) from h); rwa [iv_ag, iv_ag] at this, fun h => congrArg (ag hg) (show v i = v m from h)⟩
  | .neg a, v => not_congr (sat_ag hg k ty a v)
  | .and a b, v => and_congr (sat_ag hg k ty a v) (sat_ag hg k ty b v)
  | .all i a, v => by
    show (∀ x : Lev L s, lev x = k + ty i → RNF.TSat LIn lev k ty a (Function.update (fun i => ag hg (v i)) i x)) ↔
      ∀ x : Lev L s, lev x = k + ty i → RNF.TSat LIn lev k ty a (Function.update v i x)
    constructor
    · intro H x hx
      have := H (ag hg x) hx
      rw [← up_val (ag hg) v i x] at this; exact (sat_ag hg k ty a _).mp this
    · intro H x hx
      have := (sat_ag hg k ty a _).mpr (H (ag hg.iv x) hx)
      rwa [up_val (ag hg) v i, ag_iv] at this
/-- finitely many members of the levels have a common support -/
theorem lv_supp (v : ℕ → Lev L s) : ∀ K : ℕ, ∃ c, Fs L c ∧ ∀ g (hg : Au L g), Fx g c → ∀ n < K, ag hg (v n) = v n
  | 0 => ⟨emp, Fs.emp, by simp⟩
  | K+1 => by
    obtain ⟨c, hc, h⟩ := lv_supp v K; obtain ⟨d, hd, k⟩ := (mem_D.mp (v K).2).2.2
    refine ⟨uni c d, hc.uni hd, fun g hg q n hn => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hn | rfl
    · exact h g hg (fun y hy => q y (by simp [hy])) n hn
    · exact Subtype.ext (Prod.ext rfl (k g hg fun y hy => q y (by simp [hy])))
/-- comprehension in the levels -/
theorem lv_comp (a : NFdef.Fm) (ty : ℕ → ℕ) (h : NFdef.Strat ty a) (k : ℕ) (v : ℕ → Lev L s) (hv : ∀ i, lev (v i) = k + ty i) (i : ℕ) :
    ∃ y : Lev L s, lev y = k + ty i + 1 ∧ ∀ x, lev x = k + ty i → (LIn x y ↔ RNF.TSat LIn lev k ty a (Function.update v i x)) := by
  obtain ⟨n, en⟩ : ∃ n, n = k + ty i := ⟨_, rfl⟩
  have dT : D1 fun x : U => LS' a (Function.update (lmx L s ty k fun n => (v n).1.2) (2*i+1) x) := by
    refine ((LS_D a).mono.sub (fun m w => if m = 2*i+1 then w 0 else lmx L s ty k (fun n => (v n).1.2) m) fun m => ?_).congr fun w => ?_
    · by_cases q : m = 2*i+1
      · simp only [if_pos q]; exact Dt.var 0
      · simp only [if_neg q]; exact Dt.const _
    · have : Function.update (lmx L s ty k fun n => (v n).1.2) (2*i+1) (w 0) = fun m => if m = 2*i+1 then w 0 else lmx L s ty k (fun n => (v n).1.2) m := by
        funext m; by_cases q : m = 2*i+1
        · subst q; simp
        · simp [Function.update_of_ne q, q]
      exact iff_of_eq (congrArg (LS' a) this)
  obtain ⟨T, mT⟩ : ∃ T : U, ∀ x, x ε T ↔ x = emp ∨ (x ε D L (se s n) ∧ LS' a (Function.update (lmx L s ty k fun n => (v n).1.2) (2*i+1) x)) :=
    ⟨uni (sg emp) (mk fun x => x ε D L (se s n) ∧ LS' a (Function.update (lmx L s ty k fun n => (v n).1.2) (2*i+1) x)), fun x => by rw [mem_uni, mem_sg, mem_sep dT]⟩
  have tr : ∀ x : Lev L s, lev x = k + ty i → (x.1.2 ε T ↔ RNF.TSat LIn lev k ty a (Function.update v i x)) := fun x hx => by
    have hD : x.1.2 ε D L (se s n) := by rw [en, ← hx]; exact x.2
    rw [mT, lv_trans ty k a h _ (lv_up hv hx), up_val (fun y : Lev L s => y.1.2), lmx_up]
    exact ⟨fun q => (q.resolve_left (D_ne hD)).2, fun q => .inr ⟨hD, q⟩⟩
  have eT : emp ε T := (mT _).mpr (.inl rfl)
  have PT : T ε PD L (se s n) := by
    refine mem_PD.mpr ⟨eT, fun S hS => ((mT S).mp hS).imp id fun q => q.1, ?_⟩
    obtain ⟨K, hK⟩ := RNF.ex_below a
    obtain ⟨c, hc, sup⟩ := lv_supp hL hs v K
    have one : ∀ g (hg : Au L g), Fx g c → ∀ x, x ε T → act L g x ε T := fun g hg q x hx => by
      rcases (mT x).mp hx with rfl | ⟨hD, _⟩
      · rw [act_emp]; exact eT
      · let x' : Lev L s := ⟨(n, x), hD⟩
        have h1 := (sat_ag hL hs hg k ty a _).mpr ((tr x' en).mp hx)
        rw [up_val (ag hg)] at h1
        refine (tr (ag hg x') en).mpr ((RNF.sat_congr _ _ _ K (fun _ _ => rfl) a hK _ _ fun m hm => ?_).mp h1)
        by_cases e : m = i
        · subst e; simp
        · simp only [Function.update_of_ne e]; exact sup g hg q m hm
    refine ⟨c, hc, fun g hg q => sb_ext (fun z hz => ?_) fun z hz => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := (act_set eT).mp hz; exact one g hg q x hx
    · refine (act_set eT).mpr ⟨act L (iv g) z, one _ hg.iv (fun y hy => ?_) z hz, (act_ri hg z).symm⟩
      have e := q y hy
      have := hg.li (hc.sub hy); rwa [e] at this
  obtain ⟨y, hy, p⟩ := (PP_all hL (hs n)).2.1 T PT
  refine ⟨⟨(n+1, y), by show y ε D L (se s (n+1)); rw [se_succ]; exact hy⟩, by rw [← en]; rfl, fun x hx => ?_⟩
  rw [← tr x hx]
  have lx : lev x = n := hx.trans en.symm
  constructor
  · rintro ⟨_, b, hb, p', q⟩
    rw [lx] at hb p'
    rwa [((PP_all hL (hs n)).2.2.1 _ _ _ _ hy hy PT hb p p').mp rfl]
  · exact fun q => ⟨by rw [lx]; rfl, T, by rw [lx]; exact PT, by rw [lx]; exact p, q⟩
/-- extensionality in the levels -/
theorem lv_ext (y z : Lev L s) (l : lev z = lev y) (n0 : lev y ≠ 0) (H : ∀ x : Lev L s, lev x + 1 = lev y → (LIn x y ↔ LIn x z)) : y = z := by
  obtain ⟨n, hn⟩ : ∃ n, lev y = n + 1 := ⟨lev y - 1, by omega⟩
  have hy : y.1.2 ε D L (sh (se s n)) := by rw [← se_succ, ← hn]; exact y.2
  have hz : z.1.2 ε D L (sh (se s n)) := by rw [← se_succ, ← hn, ← l]; exact z.2
  obtain ⟨tot, _, inj, _⟩ := PP_all hL (hs n)
  obtain ⟨b, hb, p⟩ := tot _ hy; obtain ⟨c, hc, q⟩ := tot _ hz
  have key : ∀ {w : Lev L s} {b : U}, lev w = n + 1 → w.1.2 ε D L (sh (se s n)) → b ε PD L (se s n) → PP L (se s n) w.1.2 b →
      ∀ x (hx : x ε D L (se s n)), LIn (⟨(n, x), hx⟩ : Lev L s) w ↔ x ε b := fun {w b} lw hw hb p x hx =>
    ⟨fun ⟨_, b', hb', p', r⟩ => by rwa [(inj _ _ _ _ hw hw hb hb' p p').mp rfl], fun r => ⟨lw, b, hb, p, r⟩⟩
  have : b = c := ZR.ext fun x => by
    by_cases e : x = emp
    · subst e; exact iff_of_true (mem_PD.mp hb).1 (mem_PD.mp hc).1
    · constructor
      · intro r; have hx := ((mem_PD.mp hb).2.1 x r).resolve_left e
        exact (key (l.trans hn) hz hc q x hx).mp ((H _ (by rw [hn]; rfl)).mp ((key hn hy hb p x hx).mpr r))
      · intro r; have hx := ((mem_PD.mp hc).2.1 x r).resolve_left e
        exact (key hn hy hb p x hx).mp ((H _ (by rw [hn]; rfl)).mpr ((key (l.trans hn) hz hc q x hx).mpr r))
  exact Subtype.ext (Prod.ext l.symm ((inj _ _ _ _ hy hz hb hc p q).mpr this))
end
theorem lv_ne (n : ℕ) : ∃ x : Lev L s, lev x = n := by
  have h : (sg emp : U) ε D L (se s n) := mem_D.mpr ⟨by simp, fun l h => .inl (by simpa using h), emp, Fs.emp, fun g _ _ => ZR.ext fun z => by
    rw [act_set (by simp)]; simp [act_emp]⟩
  exact ⟨⟨(n, sg emp), h⟩, rfl⟩
end
section
variable {U : Type u} [ZFR U] {L s : U} (hL : j L = L) (hs : j s = sh s)
theorem j_D (L u : U) : j (D L u) = D (j L) (j u) := jt (t := fun v => D (v 0) (v 1)) (by dfn) (cons L fun _ => u)
theorem j_sh (u : U) : j (sh u) = sh (j u) := jt (t := fun v => sh (v 0)) (by dfn) (fun _ => u)
include hs in
theorem j_se : ∀ n, j (se s n) = se s (n+1)
  | 0 => hs
  | n+1 => by rw [se_succ, j_sh, j_se n, ← se_succ]
/-- j raises every level by one -/
def Jl (x : Lev L s) : Lev L s := ⟨(x.1.1 + 1, j x.1.2), by
  have := j_mem.mp x.2; rw [j_D, hL, j_se hs] at this; exact this⟩
/-- the map given by j satisfies the hypothesis of the passage from levels to NF -/
theorem Jl_elem : RNF.Elem LIn lev (Jl hL hs) := by
  refine ⟨fun _ => rfl, fun a ty h k v hv => ?_⟩
  rw [lv_trans ty k a h v hv, lv_trans ty (k+1) a h _ fun i => by show lev (v i) + 1 = _; rw [hv]; omega]
  refine (el (LS_D a) _).trans (iff_of_eq (congrArg (LS' a) (funext fun n => ?_)))
  unfold lmx
  by_cases h0 : n = 0
  · rw [if_pos h0, if_pos h0, hL]
  · rw [if_neg h0, if_neg h0]
    by_cases q : n % 2 = 1
    · rw [if_pos q, if_pos q]; rfl
    · rw [if_neg q, if_neg q, j_se hs]; congr 1; omega
end
theorem sat_same {M : Type u} (E : M → M → Prop) : ∀ (a : NFdef.Fm) (v : ℕ → M), RNF.Sat E (fun _ _ => True) a v ↔ NFdef.Sat E a v
  | .mem _ _, _ => Iff.rfl
  | .eq _ _, _ => Iff.rfl
  | .neg a, v => not_congr (sat_same E a v)
  | .and a b, v => and_congr (sat_same E a v) (sat_same E b v)
  | .all i a, v => forall_congr' fun x => ⟨fun h => (sat_same E a _).mp (h trivial), fun h _ => (sat_same E a _).mpr h⟩
/-- **Main theorem, direct route.** Every model of ZFR yields a model of NF, namely the direct limit of the levels along j. -/
theorem nf_direct (U : Type u) [ZFR U] : ∃ (M : Type u) (E : M → M → Prop), NFdef.NF E := by
  obtain ⟨L, s, oL, ss, hL, hs⟩ := step1 (U := U)
  have sq : ∀ n, Sq L (se s n) := fun n => by induction n with | zero => exact ss | succ n ih => rw [se_succ]; exact ih.sh
  have h := Jl_elem hL hs
  obtain ⟨x, _⟩ := lv_ne (L := L) (s := s) 0
  have nf := RNF.nf_of_elem _ _ _ h lv_ne (lv_ext oL sq) (lv_comp oL sq)
  exact ⟨_, RNF.LE h, ⟨Quotient.mk (RNF.lim h) x⟩, nf.1, fun a ty hs v i => (nf.2 a ty hs v i).imp fun y hy x => (hy x).trans (sat_same _ a _)⟩
end ZR

/-! Check: the class `ZF` is not contradictory; Mathlib's sets satisfy it, for every function in the role of j. -/
namespace ZR
universe u
open Classical in
noncomputable def zfsetZF (J : ZFSet.{u} → ZFSet.{u}) : ZF ZFSet.{u} where
  E x y := x ∈ y
  j := J
  ne := ⟨∅⟩
  ext a b h := ZFSet.ext h
  found a x h := by
    obtain ⟨y, hy, k⟩ := ZFSet.regularity a (fun e => by subst e; exact ZFSet.notMem_empty x h)
    exact ⟨y, hy, fun z hz hza => ZFSet.notMem_empty z (k ▸ ZFSet.mem_inter.mpr ⟨hza, hz⟩)⟩
  pair a b := ⟨{a, b}, by simp, by simp⟩
  union a := ⟨a.sUnion, fun x y h k => ZFSet.mem_sUnion.mpr ⟨y, k, h⟩⟩
  power a := ⟨a.powerset, fun x h => ZFSet.mem_powerset.mpr fun y hy => h y hy⟩
  inf := ⟨ZFSet.omega, ⟨∅, ZFSet.omega_zero, fun x h => ZFSet.notMem_empty x h⟩, fun x h => ⟨insert x x, ZFSet.omega_succ h, fun z => by
    rw [ZFSet.mem_insert_iff]; exact or_comm⟩⟩
  sep f w v a := ⟨ZFSet.sep _ a, fun x => ZFSet.mem_sep⟩
  repl f w v a h := by
    let F : ZFSet.{u} → ZFSet.{u} := fun x => if q : x ∈ a then (h x q).choose else ∅
    haveI : ZFSet.Definable₁ F := Classical.allZFSetDefinable _
    refine ⟨ZFSet.image F a, fun x hx => ⟨F x, ZFSet.mem_image.mpr ⟨x, hx, rfl⟩, ?_⟩⟩
    simp only [F]; rw [dif_pos hx]; exact (h x hx).choose_spec.1
end ZR

#print axioms ZR.nf_direct
#print axioms ZR.zfsetZF
