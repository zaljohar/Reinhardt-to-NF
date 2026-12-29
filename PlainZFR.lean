import Consistency

/- Conventional signature with no atoms, parameter constants or extra predicates.
A term (i,k) denotes j iterated k times on variable i. -/
namespace Plain
variable {M : Type}
abbrev Term := ℕ × ℕ
inductive Form where
  | mem (a b : Term)
  | eq (a b : Term)
  | neg (f : Form)
  | conj (f g : Form)
  | all (f : Form)

def base : Form → Prop
  | .mem a b | .eq a b => a.2 = 0 ∧ b.2 = 0
  | .neg f | .all f => base f
  | .conj f g => base f ∧ base g

def ev (j : M → M) (v : ℕ → M) (t : Term) := j^[t.2] (v t.1)
def sat (r : M → M → Prop) (j : M → M) : Form → (ℕ → M) → Prop
  | .mem a b,v => r (ev j v a) (ev j v b)
  | .eq a b,v => ev j v a = ev j v b
  | .neg f,v => ¬ sat r j f v
  | .conj f g,v => sat r j f v ∧ sat r j g v
  | .all f,v => ∀ x, sat r j f (ZR.cons x v)

structure Standard (r : M → M → Prop) (j : M → M) : Prop where
  ext : ∀ a b, (∀ x, r x a ↔ r x b) → a = b
  empty : ∃ e, ∀ x, ¬ r x e
  pair : ∀ a b, ∃ c, ∀ z, r z c ↔ z = a ∨ z = b
  union : ∀ a, ∃ b, ∀ z, r z b ↔ ∃ x, r x a ∧ r z x
  power : ∀ a, ∃ b, ∀ x, r x b ↔ ∀ y, r y x → r y a
  infinity : ∃ a, (∃ e, r e a ∧ ∀ x, ¬ r x e) ∧
    ∀ x, r x a → ∃ y, r y a ∧ ∀ z, r z y ↔ z = x ∨ r z x
  foundation : ∀ a, (∃ x, r x a) → ∃ b, r b a ∧ ¬ ∃ z, r z a ∧ r z b
  sep : ∀ f v a, ∃ c, ∀ x, r x c ↔ r x a ∧ sat r j f (ZR.cons x v)
  image : ∀ f v a, (∀ x, r x a → ∃! y, sat r j f (ZR.cons y (ZR.cons x v))) →
    ∃ c, ∀ y, r y c ↔ ∃ x, r x a ∧ sat r j f (ZR.cons y (ZR.cons x v))
  moved : ∃ x, j x ≠ x
  elem : ∀ f, base f → ∀ v, sat r j f v ↔ sat r j f (j ∘ v)

open ZR
def injectTerm (t : Term) := Tm.a^[t.2] (.v t.1)
def inject : Form → Fm
  | .mem a b => .mem (injectTerm a) (injectTerm b)
  | .eq a b => .eq (injectTerm a) (injectTerm b)
  | .neg f => .neg (inject f)
  | .conj f g => .and (inject f) (inject g)
  | .all f => .all (inject f)

theorem injectBase (f : Form) (h : base f) : (inject f).pure := by
  induction f with
  | mem a b | eq a b => simp only [base] at h; simp [inject,injectTerm,h,Fm.pure,Tm.pure]
  | neg f ih | all f ih => exact ih h
  | conj f g u v => exact ⟨u h.1,v h.2⟩

section
variable [LS M]
theorem inject_ev (w v : ℕ → M) (t : Term) :
    (injectTerm t).ev w v = ev j v t := by
  rcases t with ⟨i,k⟩
  induction k with
  | zero => rfl
  | succ n ih =>
    change (Tm.a^[n+1] (.v i)).ev w v = j^[n+1] (v i)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Tm.ev]
    exact congrArg j ih

theorem inject_ok (w v : ℕ → M) (f : Form) :
    Sat w (inject f) v ↔ sat LS.E j f v := by
  induction f generalizing v <;> simp only [Sat,inject,sat,inject_ev, *]
end

theorem exact_image [ZF M] (f : Fm) (w v : ℕ → M) (a : M)
    (h : ∀ x, x ε a → ∃! y, Sat w f (cons y (cons x v))) :
    ∃ c, ∀ y, y ε c ↔ ∃ x, x ε a ∧ Sat w f (cons y (cons x v)) := by
  apply isS_rep a _ h
  have d : Df true (Sat w f) := ⟨f,w,by simp,fun _ => Iff.rfl⟩
  let t : ℕ → (ℕ → M) → M := fun i u => cons (u 0) (cons (u 1) v) i
  have dt : ∀ i, Dt true (t i) := by
    rintro (_|_|n)
    · exact Dt.var 0
    · exact Dt.var 1
    · exact Dt.const (v n)
  exact d.sub t dt

theorem standard [ZFR M] : Standard (LS.E (U := M)) j where
  ext := ZF.ext
  empty := ex_emp
  pair a b := ⟨pr a b, fun _ => mem_pr⟩
  union a := ⟨un a, fun _ => mem_un⟩
  power a := ⟨pw a, fun _ => mem_pw⟩
  infinity := by
    obtain ⟨a,e,h⟩ := ZF.inf (U := M)
    exact ⟨a,e,fun x hx => by
      obtain ⟨y,k,l⟩ := h x hx
      exact ⟨y,k,fun z => (l z).trans or_comm⟩⟩
  foundation a := by
    rintro ⟨x,h⟩
    obtain ⟨b,hb,k⟩ := ZF.found a x h
    exact ⟨b,hb,fun ⟨z,hz,h'⟩ => k z h' hz⟩
  sep f v a := by simpa only [inject_ok] using ZF.sep (inject f) v v a
  image f v a := by simpa only [inject_ok] using exact_image (inject f) v v a
  moved := ZFR.nontriv
  elem f h v := by simpa only [inject_ok, Function.comp_def] using ZFR.elem (inject f) (injectBase f h) v v

-- Erase At and replace the parameter slots with ordinary free variables.
def eraseT (p q : ℕ → ℕ) : Tm → Term
  | .v i => (q i,0)
  | .p i => (p i,0)
  | .a t => ((eraseT p q t).1,(eraseT p q t).2+1)

def erase (p q : ℕ → ℕ) : Fm → Form
  | .mem s t => .mem (eraseT p q s) (eraseT p q t)
  | .eq s t => .eq (eraseT p q s) (eraseT p q t)
  | .at _ => .neg (.eq (0,0) (0,0))
  | .neg f => .neg (erase p q f)
  | .and f g => .conj (erase p q f) (erase p q g)
  | .all f => .all (erase (Nat.succ ∘ p) (lift q) f)

theorem eraseBase (p q : ℕ → ℕ) (f : Fm) (h : f.pure) : base (erase p q f) := by
  have d (t : Tm) (ht : t.pure) (u v) : (eraseT u v t).2 = 0 := by
    cases t <;> simp_all only [Tm.pure, eraseT]
  induction f generalizing p q with
  | mem a b | eq a b => exact ⟨d a h.1 p q,d b h.2 p q⟩
  | «at» => exact ⟨rfl,rfl⟩
  | neg _ ih => exact ih p q h
  | and _ _ u v => exact ⟨u p q h.1,v p q h.2⟩
  | all _ ih => exact ih _ _ h

section
variable [LS M]
theorem erase_ev (p q : ℕ → ℕ) (u : ℕ → M) (t : Tm) :
    ev j u (eraseT p q t) = t.ev (u ∘ p) (u ∘ q) := by
  induction t with
  | v | p => rfl
  | a t ih =>
    simp only [ev,eraseT,Function.iterate_succ_apply',Tm.ev]
    exact congrArg j ih

theorem erase_ok (ha : ∀ x : M, ¬At x) (p q : ℕ → ℕ) (u : ℕ → M) (f : Fm) :
    sat LS.E j (erase p q f) u ↔ Sat (u ∘ p) f (u ∘ q) := by
  induction f generalizing p q u with
  | «at» => simp [erase,sat,Sat,ha]
  | all f ih =>
    rw [erase,sat,Sat]
    refine forall_congr' fun x => (ih _ _ _).trans ?_
    have e : cons x u ∘ lift q = cons x (u ∘ q) := by funext n; cases n <;> rfl
    rw [e]; rfl
  | _ => simp only [erase,sat,Sat,erase_ev, *]
end

abbrev even (i : ℕ) := 2*i
abbrev odd (i : ℕ) := 2*i+1
def mix (w v : ℕ → M) (i : ℕ) := if i % 2 = 0 then w (i/2) else v (i/2)
theorem left (w v : ℕ → M) : mix w v ∘ even = w := by
  funext i; simp only [Function.comp_apply,even,mix]
  rw [ite_eq_left (show 2*i % 2 = 0 by omega),show 2*i/2=i by omega]
theorem right (w v : ℕ → M) : mix w v ∘ odd = v := by
  funext i; simp only [Function.comp_apply,odd,mix]
  rw [ite_eq_right (show ¬ (2*i+1) % 2 = 0 by omega),show (2*i+1)/2=i by omega]

section
variable [LS M] (ha : ∀ x : M, ¬At x)
include ha
theorem sep_ok (f : Fm) (w v : ℕ → M) (x : M) :
    sat LS.E j (erase (Nat.succ ∘ even) (lift odd) f) (cons x (mix w v)) ↔
      Sat w f (cons x v) := by
  rw [erase_ok ha]
  have h : cons x (mix w v) ∘ lift odd = cons x v := by
    funext i; cases i with
    | zero => rfl
    | succ i => exact congrFun (right w v) i
  rw [h, ← Function.comp_assoc, show cons x (mix w v) ∘ Nat.succ = mix w v from rfl, left]

theorem rep_ok (f : Fm) (w v : ℕ → M) (x y : M) :
    sat LS.E j (erase (Nat.succ ∘ (Nat.succ ∘ even)) (lift (lift odd)) f)
      (cons y (cons x (mix w v))) ↔ Sat w f (cons y (cons x v)) := by
  rw [erase_ok ha]
  have h : cons y (cons x (mix w v)) ∘ lift (lift odd) = cons y (cons x v) := by
    funext i; rcases i with _|_|i
    · rfl
    · rfl
    · exact congrFun (right w v) i
  rw [h, show cons y (cons x (mix w v)) ∘ (Nat.succ ∘ (Nat.succ ∘ even)) = w from left w v]

theorem backwards (s : Standard (LS.E (U := M)) j) :
    ∃ z : ZFR M, z.toZF.toLS = (inferInstance : LS M) := by
  have ne : Nonempty M := ⟨s.empty.choose⟩
  let z : ZFR M := {
    toLS := inferInstance
    ne := ne
    ext := s.ext
    found := fun a x h => by
      obtain ⟨b,k,m⟩ := s.foundation a ⟨x,h⟩
      exact ⟨b,k,fun t ht hta => m ⟨t,hta,ht⟩⟩
    pair := fun a b => by
      obtain ⟨c,h⟩ := s.pair a b
      exact ⟨c,(h a).mpr (.inl rfl),(h b).mpr (.inr rfl)⟩
    union := fun a => by
      obtain ⟨b,h⟩ := s.union a
      exact ⟨b,fun z x hz hx => (h z).mpr ⟨x,hx,hz⟩⟩
    power := fun a => by
      obtain ⟨b,h⟩ := s.power a
      exact ⟨b,fun x => (h x).mpr⟩
    inf := by
      obtain ⟨a,e,h⟩ := s.infinity
      exact ⟨a,e,fun x hx => by
        obtain ⟨y,k,l⟩ := h x hx
        exact ⟨y,k,fun z => (l z).trans or_comm⟩⟩
    sep := fun f w v a => by
      simpa only [sep_ok ha] using s.sep (erase (Nat.succ ∘ even) (lift odd) f) (mix w v) a
    repl := fun f w v a h => by
      have im := s.image (erase (Nat.succ ∘ (Nat.succ ∘ even)) (lift (lift odd)) f) (mix w v) a
      simp only [rep_ok ha] at im
      obtain ⟨c,hc⟩ := im h
      refine ⟨c,fun x hx => ?_⟩
      obtain ⟨y,hy,_⟩ := h x hx
      exact ⟨y,(hc y).mpr ⟨x,hx,hy⟩,hy⟩
    nontriv := s.moved
    elem := fun f hf w v => by
      have q := s.elem (erase id id f) (eraseBase _ _ _ hf) v
      simp only [erase_ok ha,Function.comp_id] at q
      exact (sat_pure w v f hf v).trans (q.trans (sat_pure _ w f hf _))
  }
  exact ⟨z,rfl⟩
end

open FirstOrder Language in
theorem sentences [Transfer.S.Structure M] [Nonempty M] :
    M ⊨ Transfer.ZFR ↔ Standard (@LS.E M Transfer.source) (@LS.j M Transfer.source) := by
  rw [Transfer.source_iff]
  constructor
  · rintro ⟨z,h⟩
    rw [← h]
    exact @standard M z
  · exact @backwards M Transfer.source (fun _ h => h)

#print axioms sentences
end Plain
