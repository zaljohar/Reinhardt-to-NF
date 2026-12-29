import Completeness
import ZFRtoNF

/-! Theories in ordinary first-order syntax. Free slots are universally closed.
Quantifiers bind slot 0, shifting the remaining slots down by one. -/
namespace Transfer
open FirstOrder Language
noncomputable section
variable {L : Language.{0,0}} {M : Type}

def close (p : L.Formula ℕ) : L.Sentence := p.not.exClosure.not

theorem close_iff [L.Structure M] [Nonempty M] (p : L.Formula ℕ) :
    M ⊨ close p ↔ ∀ v : ℕ → M, p.Realize v := by
  rw [close, Sentence.realize_not, Formula.realize_exClosure]
  constructor
  · intro h v
    by_contra hn
    exact h ⟨fun a => v a, (BoundedFormula.realize_restrictFreeVar (φ := p.not)
      (f := id) (v := fun a => v a) (v' := v) (xs := Fin.elim0) (fun _ => rfl)).2
        (Formula.realize_not.mpr hn)⟩
  · rintro h ⟨w, hw⟩
    let v := fun a => if ha : a ∈ p.not.freeVarFinset then w ⟨a, ha⟩ else Classical.arbitrary M
    exact (Formula.realize_not.mp ((BoundedFormula.realize_restrictFreeVar
      (φ := p.not) (f := id) (v := w) (xs := Fin.elim0) v (by intro a; unfold v; rw [dite_eq_left a.property]; rfl)).1 hw)) (h v)

def A (p : L.Formula ℕ) : L.Formula ℕ :=
  Formula.iAlls Unit (Formula.relabel (fun | 0 => Sum.inr () | n+1 => Sum.inl n) p)
def X (p : L.Formula ℕ) : L.Formula ℕ := (A p.not).not

theorem realA [L.Structure M] (p : L.Formula ℕ) (v : ℕ → M) :
    (A p).Realize v ↔ ∀ x, p.Realize (ZR.cons x v) := by
  rw [A, Formula.realize_iAlls]
  have e (u : Unit → M) : (Sum.elim v u ∘ (fun | 0 => Sum.inr () | n+1 => Sum.inl n)) =
      ZR.cons (u ()) v := by funext n; cases n <;> rfl
  simp only [Formula.realize_relabel, e]
  exact ⟨fun h x => h (fun _ => x), fun h u => h (u ())⟩

theorem realX [L.Structure M] (p : L.Formula ℕ) (v : ℕ → M) :
    (X p).Realize v ↔ ∃ x, p.Realize (ZR.cons x v) := by
  simp only [X, Formula.realize_not, realA, not_forall, not_not]

inductive R : ℕ → Type | mem : R 2
inductive F : ℕ → Type | j : F 1
def S : Language := ⟨F, R⟩
def N : Language := ⟨fun _ => Empty, R⟩

instance : Countable S.Symbols := by
  let f : Bool → S.Symbols := fun b => if b then .inl ⟨1,F.j⟩ else .inr ⟨2,R.mem⟩
  suffices Function.Surjective f from this.countable
  rintro (⟨k,g⟩|⟨k,r⟩)
  · change F k at g; cases g; exact ⟨true,rfl⟩
  · change R k at r; cases r; exact ⟨false,rfl⟩

instance : Countable N.Symbols := by
  let f : Unit → N.Symbols := fun _ => .inr ⟨2,R.mem⟩
  suffices Function.Surjective f from this.countable
  rintro (⟨_,g⟩|⟨k,r⟩)
  · exact Empty.elim g
  · change R k at r; cases r; exact ⟨(),rfl⟩

abbrev T := S.Term ℕ
abbrev P := S.Formula ℕ
abbrev V (n : ℕ) : T := .var n
def J (t : T) : T := Functions.apply₁ (L := S) F.j t
def E (s t : T) : P := Relations.formula₂ (L := S) R.mem s t
def up {K : Language.{0,0}} (t : K.Term ℕ) := Term.relabel Nat.succ t
def push {K : Language.{0,0}} (v : ℕ → K.Term ℕ) := ZR.cons (.var 0) (fun n => up (v n))
def val {K : Language.{0,0}} [K.Structure M] (w : ℕ → M) (v : ℕ → K.Term ℕ) :=
  fun i => Term.realize w (v i)

theorem valPush [L.Structure M] (w : ℕ → M) (v : ℕ → L.Term ℕ) (x : M) :
    val (ZR.cons x w) (push v) = ZR.cons x (val w v) := by
  funext i; cases i with
  | zero => rfl
  | succ i => exact Term.realize_relabel (t := v i) (g := Nat.succ) (v := ZR.cons x w)

def trTerm (w v : ℕ → T) : ZR.Tm → T
  | .v i => v i
  | .p i => w i
  | .a t => J (trTerm w v t)

def tr (w v : ℕ → T) : ZR.Fm → P
  | .mem s t => E (trTerm w v s) (trTerm w v t)
  | .eq s t => Term.equal (trTerm w v s) (trTerm w v t)
  | .at _ => ⊥
  | .neg f => (tr w v f).not
  | .and f g => tr w v f ⊓ tr w v g
  | .all f => A (tr (fun n => up (w n)) (push v) f)

section
variable [S.Structure M]
local instance source : ZR.LS M where
  E a b := Structure.RelMap (L := S) R.mem ![a,b]
  At _ := False
  j a := Structure.funMap (L := S) F.j ![a]

theorem realE (s t : T) (a : ℕ → M) :
    (E s t).Realize a ↔ ZR.LS.E (s.realize a) (t.realize a) := Formula.realize_rel₂
theorem realJ (t : T) (a : ℕ → M) :
    (J t).realize a = ZR.j (t.realize a) := Term.realize_functions_apply₁

theorem trTerm_ok (w v : ℕ → T) (a : ℕ → M) (t : ZR.Tm) :
    (trTerm w v t).realize a = t.ev (val a w) (val a v) := by
  induction t <;> simp only [trTerm, ZR.Tm.ev, realJ, *] <;> rfl

theorem tr_ok (w v : ℕ → T) (a : ℕ → M) (f : ZR.Fm) :
    (tr w v f).Realize a ↔ ZR.Sat (val a w) f (val a v) := by
  induction f generalizing w v a with
  | all f ih =>
    rw [tr, realA, ZR.Sat]
    refine forall_congr' fun x => ?_
    rw [ih, valPush]
    have e : val (ZR.cons x a) (fun n => up (w n)) = val a w :=
      funext fun i => Term.realize_relabel (t := w i) (g := Nat.succ) (v := ZR.cons x a)
    rw [e]
  | «at» => rfl
  | _ => simp only [tr, ZR.Sat, realE, Formula.realize_equal, Formula.realize_not,
      Formula.realize_inf, trTerm_ok, *]

-- Slot zero supplies the set parameter. Odd and positive even slots
-- independently supply parameter and free-variable assignments.
def pack (b : M) (w v : ℕ → M) := ZR.cons b
  (fun i => if i % 2 = 0 then w (i/2) else v (i/2))

def inst (d : ℕ) (xs : List T) (f : ZR.Fm) : P :=
  tr (fun i => V (2*i+1+d)) (xs.foldr ZR.cons (fun i => V (2*i+2+d))) f

-- Dropping d bound slots recovers the packed assignment.
theorem inst_ok (d : ℕ) (xs : List T) (f : ZR.Fm) (a : ℕ → M) (b : M) (w v : ℕ → M)
    (ha : ∀ i, a (i+d) = pack b w v i) :
    (inst d xs f).Realize a ↔ ZR.Sat w f
      (xs.foldr (fun t vs => ZR.cons (t.realize a) vs) v) := by
  have odd : val a (fun i => V (2*i+1+d)) = w := by
    funext i; change a (2*i+1+d) = _
    rw [ha]; simp only [pack, ZR.cons, ite_eq_left (show 2*i % 2 = 0 by omega)]
    congr 1; omega
  have ev : val a (fun i => V (2*i+2+d)) = v := by
    funext i; change a (2*i+2+d) = _
    rw [ha]; simp only [pack, ZR.cons, ite_eq_right (show ¬ (2*i+1) % 2 = 0 by omega)]
    congr 1; omega
  rw [inst, tr_ok, odd]
  apply iff_of_eq; apply congrArg (ZR.Sat w f)
  induction xs with
  | nil => exact ev
  | cons t ts ih =>
    simp only [List.foldr]
    funext i; cases i with
    | zero => rfl
    | succ i => exact congrFun ih i

def extAx := A (A ((A ((E (V 0) (V 2)).iff (E (V 0) (V 1)))).imp
  (Term.equal (V 1) (V 0))))
def foundAx := A (A ((E (V 0) (V 1)).imp
  (X (E (V 0) (V 2) ⊓ A ((E (V 0) (V 1)).imp (E (V 0) (V 3)).not)))))
def pairAx := A (A (X (E (V 2) (V 0) ⊓ E (V 1) (V 0))))
def unionAx := A (X (A (A ((E (V 1) (V 0)).imp ((E (V 0) (V 3)).imp (E (V 1) (V 2)))))))
def powerAx := A (X (A ((A ((E (V 0) (V 1)).imp (E (V 0) (V 3)))).imp (E (V 0) (V 1)))))
def infAx := X ((X (E (V 0) (V 1) ⊓ A (E (V 0) (V 1)).not)) ⊓
  A ((E (V 0) (V 1)).imp (X (E (V 0) (V 2) ⊓
    A ((E (V 0) (V 1)).iff (E (V 0) (V 2) ⊔ Term.equal (V 0) (V 2)))))))
def moveAx := X (Term.equal (J (V 0)) (V 0)).not
def sepAx (f : ZR.Fm) := X (A ((E (V 0) (V 1)).iff
  (E (V 0) (V 2) ⊓ inst 2 [V 0] f)))
def replAx (f : ZR.Fm) :=
  (A ((E (V 0) (V 1)).imp (X (inst 2 [V 0,V 1] f ⊓
    A ((inst 3 [V 0,V 2] f).imp (Term.equal (V 0) (V 1))))))).imp
  (X (A ((E (V 0) (V 2)).imp (X (E (V 0) (V 2) ⊓ inst 3 [V 0,V 1] f)))))
def elemAx (f : ZR.Fm) := (inst 0 [] f).iff
  (tr (fun i => V (2*i+1)) (fun i => J (V (2*i+2))) f)

inductive SourceAx : P → Prop
  | ext : SourceAx extAx
  | found : SourceAx foundAx
  | pair : SourceAx pairAx
  | union : SourceAx unionAx
  | power : SourceAx powerAx
  | inf : SourceAx infAx
  | move : SourceAx moveAx
  | sep (f) : SourceAx (sepAx f)
  | repl (f) : SourceAx (replAx f)
  | elem (f : ZR.Fm) : f.pure → SourceAx (elemAx f)

def ZFR : S.Theory := {s | ∃ p, SourceAx p ∧ s = close p}

variable [Nonempty M] [M ⊨ ZFR]

theorem ax {p} (h : SourceAx p) : ∀ a : ℕ → M, p.Realize a :=
  (close_iff p).mp (Theory.Model.realize_of_mem (T := ZFR) _ ⟨p,h,rfl⟩)

@[instance_reducible] def sourceModel : ZR.ZFR M where
  toLS := source
  ne := inferInstance
  ext := by
    simpa only [extAx, realA, Formula.realize_imp, Formula.realize_iff, realE,
      Formula.realize_equal, V, Term.realize_var, ZR.cons] using
        (ax .ext (fun _ => Classical.arbitrary M))
  found := by
    simpa only [foundAx, realA, realX, Formula.realize_imp, Formula.realize_inf,
      Formula.realize_not, realE, V, Term.realize_var, ZR.cons] using
        (ax .found (fun _ => Classical.arbitrary M))
  pair := by
    simpa only [pairAx, realA, realX, Formula.realize_inf, realE, V, Term.realize_var,
      ZR.cons] using (ax .pair (fun _ => Classical.arbitrary M))
  union := by
    simpa only [unionAx, realA, realX, Formula.realize_imp, realE, V, Term.realize_var,
      ZR.cons] using (ax .union (fun _ => Classical.arbitrary M))
  power := by
    simpa only [powerAx, realA, realX, Formula.realize_imp, realE, V, Term.realize_var,
      ZR.cons] using (ax .power (fun _ => Classical.arbitrary M))
  inf := by
    simpa only [infAx, realA, realX, Formula.realize_imp, Formula.realize_iff,
      Formula.realize_not, Formula.realize_inf, Formula.realize_sup,
      Formula.realize_equal, realE, V, Term.realize_var, ZR.cons] using
        (ax .inf (fun _ => Classical.arbitrary M))
  nontriv := by
    simpa only [moveAx, realX, Formula.realize_not, Formula.realize_equal, realJ,
      V, Term.realize_var, ZR.cons, ne_eq] using (ax .move (fun _ => Classical.arbitrary M))
  sep f w v b := by
    obtain ⟨c,hc⟩ := (realX _ _).mp (ax (.sep f) (pack b w v))
    refine ⟨c, fun x => ?_⟩
    have h := (realA _ _).mp hc x
    rw [Formula.realize_iff, realE, Formula.realize_inf, realE,
      inst_ok _ _ _ _ b w v (fun _ => rfl)] at h
    exact h
  repl f w v b hu := by
    have h := (Formula.realize_imp.mp (ax (.repl f) (pack b w v)))
    have pre : (A ((E (V 0) (V 1)).imp (X (inst 2 [V 0,V 1] f ⊓
        A ((inst 3 [V 0,V 2] f).imp (Term.equal (V 0) (V 1))))))).Realize (pack b w v) := by
      rw [realA]
      intro x
      rw [Formula.realize_imp, realE, realX]
      intro hx
      obtain ⟨y,hy,k⟩ := hu x hx
      refine ⟨y, ?_⟩
      rw [Formula.realize_inf, inst_ok _ _ _ _ b w v (fun _ => rfl), realA]
      refine ⟨hy, fun z => ?_⟩
      rw [Formula.realize_imp, inst_ok _ _ _ _ b w v (fun _ => rfl), Formula.realize_equal]
      exact k z
    obtain ⟨c,hc⟩ := (realX _ _).mp (h pre)
    refine ⟨c, fun x hx => ?_⟩
    have q := (realA _ _).mp hc x
    rw [Formula.realize_imp, realE, realX] at q
    obtain ⟨y,hy⟩ := q hx
    rw [Formula.realize_inf, realE, inst_ok _ _ _ _ b w v (fun _ => rfl)] at hy
    exact ⟨y,hy⟩
  elem f hf w v := by
    let a := pack (v 0) w v
    have h := Formula.realize_iff.mp (ax (.elem f hf) a)
    rw [inst_ok _ _ _ _ (v 0) w v (fun _ => rfl), tr_ok] at h
    have e : val a (fun i => J (V (2*i+2))) = fun i => ZR.j (v i) := by
      funext i
      simp only [val, realJ, V, Term.realize_var, a, pack, ZR.cons,
        ite_eq_right (show ¬ (2*i+1) % 2 = 0 by omega)]
      congr 2; omega
    rw [e] at h
    exact h.trans (ZR.sat_pure _ _ f hf _)

/- Universal closure ranges over both independent parameter sequences. -/
omit [M ⊨ ZFR] [Nonempty M] [S.Structure M] in
theorem unpack (a : ℕ → M) : ∃ b w v, a = pack b w v := by
  refine ⟨a 0, fun i => a (2*i+1), fun i => a (2*i+2), ?_⟩
  funext i
  cases i with
  | zero => rfl
  | succ n => simp only [pack, ZR.cons]; split <;> congr 1 <;> omega

/- Exactness for the interpretation with the auxiliary predicate constantly false. -/
omit [M ⊨ ZFR] in
theorem source_iff : M ⊨ ZFR ↔ ∃ z : ZR.ZFR M, z.toZF.toLS = source := by
  constructor
  · intro h
    have : M ⊨ ZFR := h
    exact ⟨sourceModel,rfl⟩
  rintro ⟨@⟨@⟨ls,_,he,hf,hp,hu,hw,hi,hs,hr⟩,hj,hm⟩,e⟩
  change ls = source at e
  subst ls
  rw [Theory.model_iff]
  rintro _ ⟨p,hp',rfl⟩
  rw [close_iff]
  intro a
  obtain ⟨b,w,v,rfl⟩ := unpack a
  cases hp' with
  | ext => simpa only [extAx, realA, Formula.realize_imp, Formula.realize_iff,
      realE, Formula.realize_equal, V, Term.realize_var, ZR.cons] using he
  | found => simpa only [foundAx, realA, realX, Formula.realize_imp, Formula.realize_inf,
      Formula.realize_not, realE, V, Term.realize_var, ZR.cons] using hf
  | pair => simpa only [pairAx, realA, realX, Formula.realize_inf, realE, V,
      Term.realize_var, ZR.cons] using hp
  | union => simpa only [unionAx, realA, realX, Formula.realize_imp, realE, V,
      Term.realize_var, ZR.cons] using hu
  | power => simpa only [powerAx, realA, realX, Formula.realize_imp, realE, V,
      Term.realize_var, ZR.cons] using hw
  | inf => simpa only [infAx, realA, realX, Formula.realize_imp, Formula.realize_iff,
      Formula.realize_not, Formula.realize_inf, Formula.realize_sup, Formula.realize_equal,
      realE, V, Term.realize_var, ZR.cons] using hi
  | move => simpa only [moveAx, realX, Formula.realize_not, Formula.realize_equal,
      realJ, V, Term.realize_var, ZR.cons, ne_eq] using hm
  | sep f =>
    obtain ⟨c,hc⟩ := hs f w v b
    rw [sepAx, realX]
    refine ⟨c, ?_⟩
    rw [realA]
    intro x
    rw [Formula.realize_iff, realE, Formula.realize_inf, realE,
      inst_ok _ _ _ _ b w v (fun _ => rfl)]
    exact hc x
  | repl f =>
    rw [replAx, Formula.realize_imp, realA, realX]
    intro hyp
    have u : ∀ x, ZR.LS.E x b → ∃! y, ZR.Sat w f (ZR.cons y (ZR.cons x v)) := by
      intro x hx
      have q := hyp x
      rw [Formula.realize_imp, realE, realX] at q
      obtain ⟨y,hy⟩ := q hx
      rw [Formula.realize_inf, inst_ok _ _ _ _ b w v (fun _ => rfl), realA] at hy
      refine ⟨y,hy.1,fun z => ?_⟩
      have eq := hy.2 z
      rw [Formula.realize_imp, inst_ok _ _ _ _ b w v (fun _ => rfl), Formula.realize_equal] at eq
      exact eq
    obtain ⟨c,hc⟩ := hr f w v b u
    refine ⟨c, ?_⟩
    rw [realA]
    intro x
    rw [Formula.realize_imp, realE, realX]
    intro hx
    obtain ⟨y,hy⟩ := hc x hx
    refine ⟨y, ?_⟩
    rw [Formula.realize_inf, realE, inst_ok _ _ _ _ b w v (fun _ => rfl)]
    exact hy
  | elem f pure =>
    rw [elemAx, Formula.realize_iff, inst_ok _ _ _ _ b w v (fun _ => rfl), tr_ok]
    have e : val (pack b w v) (fun i => J (V (2*i+2))) = fun i => ZR.j (v i) := by
      funext i
      simp only [val, realJ, V, Term.realize_var, pack, ZR.cons,
        ite_eq_right (show ¬ (2*i+1) % 2 = 0 by omega)]
      congr 2; omega
    rw [e]
    exact (hj f pure w v).trans (ZR.sat_pure _ _ f pure _)
end

abbrev U := N.Term ℕ
def member (s t : U) := Relations.formula₂ (L := N) R.mem s t
def bindVar (v : ℕ → U) (i : ℕ) : ℕ → U :=
  Function.update (fun n => up (v n)) i (.var 0)

def nf (v : ℕ → U) : NFdef.Fm → N.Formula ℕ
  | .mem i k => member (v i) (v k)
  | .eq i k => Term.equal (v i) (v k)
  | .neg f => (nf v f).not
  | .and f g => nf v f ⊓ nf v g
  | .all i f => A (nf (bindVar v i) f)

@[instance_reducible] def target (r : M → M → Prop) : N.Structure M where
  funMap g := Empty.elim g
  RelMap := fun {k} (g : R k) => match g with
    | .mem => fun v => r (v 0) (v 1)

def nfExt := A (A ((A ((member (.var 0) (.var 2)).iff (member (.var 0) (.var 1)))).imp
  (Term.equal (.var 1) (.var 0))))
def compAx (f : NFdef.Fm) (i : ℕ) :=
  X (A ((member (.var 0) (.var 1)).iff (nf (bindVar (fun n => .var (n+1)) i) f)))

def NF : N.Theory := {s | s = close nfExt ∨ ∃ (f : NFdef.Fm) (ty : ℕ → ℕ) (i : ℕ),
    NFdef.Strat ty f ∧ s = close (compAx f i)}

section
variable (r : M → M → Prop)

theorem realMember (s t : U) (a : ℕ → M) :
    letI := target r
    (member s t).Realize a ↔ r (s.realize a) (t.realize a) := by
  let := target r
  exact Formula.realize_rel₂

theorem bind_ok [N.Structure M] (a : ℕ → M) (x : M) (v : ℕ → U) (i : ℕ) :
    val (ZR.cons x a) (bindVar v i) = Function.update (val a v) i x := by
  funext n
  by_cases h : n = i
  · subst n; simp only [val, bindVar, Function.update_self]; rfl
  · simp only [val, bindVar, Function.update_of_ne h]
    exact Term.realize_relabel (t := v n) (g := Nat.succ) (v := ZR.cons x a)

theorem nf_ok (a : ℕ → M) (v : ℕ → U) (f : NFdef.Fm) :
    letI := target r
    (nf v f).Realize a ↔ NFdef.Sat r f (val a v) := by
  let := target r
  induction f generalizing v a with
  | mem i k => exact realMember r (v i) (v k) a
  | eq => exact Formula.realize_equal
  | neg f ih => exact Formula.realize_not.trans (not_congr (ih a v))
  | and f g ih ik => exact Formula.realize_inf.trans (and_congr (ih a v) (ik a v))
  | all i f ih =>
    rw [nf, realA, NFdef.Sat]
    refine forall_congr' fun x => ?_
    refine (ih (ZR.cons x a) (bindVar v i)).trans ?_
    rw [bind_ok]

theorem target_iff [Nonempty M] :
    letI := target r
    M ⊨ NF ↔ NFdef.NF r := by
  let := target r
  have ex : M ⊨ close nfExt ↔ ∀ y z, (∀ x, r x y ↔ r x z) → y = z := by
    rw [close_iff]
    simp only [nfExt, realA, Formula.realize_imp, Formula.realize_iff, realMember r,
      Formula.realize_equal, Term.realize_var, ZR.cons]
    exact ⟨fun h => h (fun _ => Classical.arbitrary M), fun h _ => h⟩
  have co (f : NFdef.Fm) (i : ℕ) : M ⊨ close (compAx f i) ↔
      ∀ v : ℕ → M, ∃ y, ∀ x, r x y ↔ NFdef.Sat r f (Function.update v i x) := by
    rw [close_iff]
    simp only [compAx, realX, realA, Formula.realize_iff, realMember r,
      nf_ok r, bind_ok, Term.realize_var, ZR.cons]
    rfl
  rw [Theory.model_iff]
  constructor
  · intro h
    exact ⟨inferInstance, ex.mp (h _ (.inl rfl)),
      fun f ty ht v i => (co f i).mp (h _ (.inr ⟨f,ty,i,ht,rfl⟩)) v⟩
  · rintro h _ (rfl | ⟨f,ty,i,ht,rfl⟩)
    · exact ex.mpr h.2.1
    · exact (co f i).mpr fun v => h.2.2 f ty ht v i
end

theorem modelTransfer : ZFR.IsSatisfiable → NF.IsSatisfiable := by
  rintro ⟨D⟩
  obtain ⟨M,r,h⟩ := @ZR.nf_of_zfr D (sourceModel (M := D))
  let := target r
  let := h.1
  let : M ⊨ NF := (target_iff r).mpr h
  exact ⟨Theory.ModelType.of NF M⟩

theorem conNF_of_conZFR : Ground.Consistent ZFR → Ground.Consistent NF :=
  fun h => Ground.soundness (modelTransfer (Ground.completeness h))

theorem no_refutation_transfer :
    (¬ Tableau.Refute (Ground.Bad ZFR) Ground.supp Ground.inst []) →
    (¬ Tableau.Refute (Ground.Bad NF) Ground.supp Ground.inst []) :=
  conNF_of_conZFR

theorem finite_contradiction_transfer (h : Ground.Derivation NF []) :
    ∃ s : Finset S.Sentence, (s : S.Theory) ⊆ ZFR ∧ Ground.Derivation (s : S.Theory) [] := by
  have ref : Ground.Derivation ZFR [] := by
    by_contra hn
    exact conNF_of_conZFR hn h
  obtain ⟨s, hs, hu⟩ := Ground.finite_support ref
  exact ⟨s, hs, hu _ (Set.Subset.refl _)⟩
end
end Transfer

#print axioms Transfer.conNF_of_conZFR
#print axioms Transfer.finite_contradiction_transfer
