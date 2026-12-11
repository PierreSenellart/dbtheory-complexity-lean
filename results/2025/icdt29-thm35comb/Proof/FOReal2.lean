import Proof.FOReal

/-!
# Realization of the frame, step and check builders
-/

namespace FCD

open FirstOrder Language Structure DescriptiveComplexity Spec

variable {L' : FirstOrder.Language.{0, 0}} (S S' : Syms L')

/-- A ternary symbol read as a ternary relation on positions. -/
def Reads3 {l : List Token} {M : L'.Structure (Fin l.length)} (R : L'.Relations 3)
    (T : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ f : Fin 3 → Fin l.length, RelMap R f ↔ T (f 0) (f 1) (f 2)

theorem Interp.reads3 {S : Syms L'} {l : List Token} {σ : St} {M : L'.Structure (Fin l.length)}
    (hI : Interp S l σ M) : Reads3 (M := M) S.Th σ.Th := hI.Th'

noncomputable def fFunTh (Th : L'.Relations 3) {α : Type} (o : α) : L'.Formula α :=
  fo%[o] ∃ b, ∃ b', Th(o, b, b') ∧ (fBLe S)⟨b, b'⟩ ∧
    ∀ c, ∀ c', Th(o, c, c') → (c ≐ b ∧ c' ≐ b')

noncomputable def fEqOK (Th : L'.Relations 3) {α : Type} (a b1 b2 : α) : L'.Formula α :=
  fo%[a, b1, b2]
    (∀ s, (fInAtom S)⟨a, s⟩ → (fKP S isSymK)⟨s⟩ →
      (∀ s', (fInAtom S)⟨a, s'⟩ → (fKP S isSymK)⟨s'⟩ → ¬ (S.lt)(s', s)) →
      ∀ c, ∀ c', Th(s, c, c') → c ≐ b1) ∧
    (∀ s, ∀ s', (fInAtom S)⟨a, s⟩ → (fInAtom S)⟨a, s'⟩ → (fKP S isSymK)⟨s⟩ →
      (fKP S isSymK)⟨s'⟩ → (S.lt)(s, s') →
      (∀ z, (fInAtom S)⟨a, z⟩ → (fKP S isSymK)⟨z⟩ → ¬ ((S.lt)(s, z) ∧ (S.lt)(z, s'))) →
      ∀ c, ∀ c', ∀ e, ∀ e', Th(s, c, c') → Th(s', e, e') → c' ≐ e) ∧
    (∀ s, (fInAtom S)⟨a, s⟩ → (fKP S isSymK)⟨s⟩ →
      (∀ s', (fInAtom S)⟨a, s'⟩ → (fKP S isSymK)⟨s'⟩ → ¬ (S.lt)(s, s')) →
      ∀ c, ∀ c', Th(s, c, c') → c' ≐ b2) ∧
    ((∀ s, (fInAtom S)⟨a, s⟩ → ¬ (fKP S isSymK)⟨s⟩) → b1 ≐ b2)

noncomputable def fFrameOK (Th : L'.Relations 3) {α : Type} (r : α) : L'.Formula α :=
  fo%[r]
    (∀ o, (fInRule S)⟨r, o⟩ → (fKP S isSlotK)⟨o⟩ → (fFunTh S Th)⟨o⟩) ∧
    (∀ o1, ∀ o2, (fInRule S)⟨r, o1⟩ → (fInRule S)⟨r, o2⟩ → (fKP S isVSlotK)⟨o1⟩ →
      (fKP S isVSlotK)⟨o2⟩ → (fNameEq S)⟨o1, o2⟩ →
      ∀ b1, ∀ b2, ∀ b3, ∀ b4, Th(o1, b1, b2) → Th(o2, b3, b4) → (fWordEq S)⟨b1, b2, b3, b4⟩) ∧
    (∀ o, (fInRule S)⟨r, o⟩ → (fKP S isVSlotK)⟨o⟩ → ∀ u, (fIsEnd S)⟨u⟩ → (fNameEq S)⟨o, u⟩ →
      ∀ b, ∀ b', Th(o, b, b') → ∀ f, (fFirstB S)⟨f⟩ → (fWordEq S)⟨b, b', f, u⟩) ∧
    (∀ s, (fInRule S)⟨r, s⟩ → (S.kd Kind.term)(s) → ∀ b, ∀ b', Th(s, b, b') →
      ((fBSucc S)⟨b, b'⟩ ∧ (fNameEq S)⟨b, s⟩)) ∧
    (∀ a, (fInRule S)⟨r, a⟩ → (S.kd Kind.eqAtom)(a) → ∀ b1, ∀ b2, Th(a, b1, b2) →
      (fEqOK S Th)⟨a, b1, b2⟩)

noncomputable def fLink (Th Th' : L'.Relations 3) {α : Type} (r' a : α) : L'.Formula α :=
  fo%[r', a] (fNameEq S)⟨r', a⟩ ∧
    (∀ h, (S.kd Kind.head)(h) → (fInRule S)⟨r', h⟩ →
      ∃ y, (S.kd Kind.arg)(y) ∧ (fInAtom S)⟨a, y⟩ ∧ (S.D)(h, y)) ∧
    (∀ y, (S.kd Kind.arg)(y) → (fInAtom S)⟨a, y⟩ →
      ∃ h, (S.kd Kind.head)(h) ∧ (fInRule S)⟨r', h⟩ ∧ (S.D)(h, y)) ∧
    (∀ h, ∀ y, (S.kd Kind.head)(h) → (fInRule S)⟨r', h⟩ → (S.kd Kind.arg)(y) →
      (fInAtom S)⟨a, y⟩ → (S.D)(h, y) →
      ∀ b1, ∀ b2, ∀ b3, ∀ b4, Th'(h, b1, b2) → Th(y, b3, b4) → (fWordEq S)⟨b1, b2, b3, b4⟩)

noncomputable def fRootOK {α : Type} (r : α) : L'.Formula α :=
  fo%[r] (∃ pa, (S.kd Kind.ans)(pa) ∧ (fNameEq S)⟨r, pa⟩) ∧
    ∀ h, (S.kd Kind.head)(h) → ¬ (fInRule S)⟨r, h⟩

noncomputable def fNewPend (Pend : L'.Relations 1) {α : Type} (r : α) : L'.Formula α :=
  fo%[r] ∀ a, (fInRule S)⟨r, a⟩ → (S.kd Kind.relAtom)(a) → Pend(a)

section Realize

variable {S S'} {l : List Token} {σ : St} {M : L'.Structure (Fin l.length)}

theorem realize_fFunTh (hI : Interp S l σ M) {Th : L'.Relations 3} {T : ℕ → ℕ → ℕ → Prop}
    (hT : ∀ f : Fin 3 → Fin l.length, RelMap Th f ↔ T (f 0) (f 1) (f 2)) {α : Type} (o : α) (v : α → Fin l.length) :
    (fFunTh S Th o).Realize v ↔ FunTh l T (v o) := by
  real_simp [fFunTh, realize_fBLe hI, hT, Formula.realize_rel, Formula.realize_equal, FunTh,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]

theorem realize_fEqOK (hI : Interp S l σ M) {Th : L'.Relations 3} {T : ℕ → ℕ → ℕ → Prop}
    (hT : ∀ f : Fin 3 → Fin l.length, RelMap Th f ↔ T (f 0) (f 1) (f 2)) {α : Type} (a b1 b2 : α) (v : α → Fin l.length) :
    (fEqOK S Th a b1 b2).Realize v ↔ EqOK l T (v a) (v b1) (v b2) := by
  real_simp [fEqOK, realize_fInAtom hI, realize_fKP hI, hI.lt, hT, Formula.realize_rel,
    Formula.realize_equal, EqOK, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]

theorem realize_fFrameOK (hI : Interp S l σ M) {Th : L'.Relations 3} {T : ℕ → ℕ → ℕ → Prop}
    (hT : ∀ f : Fin 3 → Fin l.length, RelMap Th f ↔ T (f 0) (f 1) (f 2)) {α : Type} (r : α) (v : α → Fin l.length) :
    (fFrameOK S Th r).Realize v ↔ FrameOK l σ.D σ.E T (v r) := by
  real_simp [fFrameOK, realize_fInRule hI, realize_fKP hI, realize_fFunTh hI hT,
    realize_fNameEq hI, realize_fWordEq hI, realize_fIsEnd hI, realize_fFirstB hI,
    realize_fBSucc hI, realize_fEqOK hI hT, hI.kd, hT, Formula.realize_rel, FrameOK,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]

theorem realize_fLink (hI : Interp S l σ M) {Th Th' : L'.Relations 3} {T T' : ℕ → ℕ → ℕ → Prop}
    (hT : ∀ f : Fin 3 → Fin l.length, RelMap Th f ↔ T (f 0) (f 1) (f 2)) (hT' : ∀ f : Fin 3 → Fin l.length, RelMap Th' f ↔ T' (f 0) (f 1) (f 2)) {α : Type} (r' a : α)
    (v : α → Fin l.length) :
    (fLink S Th Th' r' a).Realize v ↔ Link l σ.D σ.E T T' (v r') (v a) := by
  real_simp [fLink, realize_fInRule hI, realize_fInAtom hI, realize_fNameEq hI,
    realize_fWordEq hI, hI.kd, hI.D, hT, hT', Formula.realize_rel, Link, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

theorem realize_fRootOK (hI : Interp S l σ M) {α : Type} (r : α) (v : α → Fin l.length) :
    (fRootOK S r).Realize v ↔ RootOK l σ.D (v r) := by
  real_simp [fRootOK, realize_fInRule hI, realize_fNameEq hI, hI.kd, RootOK]

theorem realize_fNewPend (hI : Interp S l σ M) {Pend : L'.Relations 1} {P : ℕ → Prop}
    (hP : ∀ i : Fin l.length, RelMap Pend ![i] ↔ P i) {α : Type} (r : α) (v : α → Fin l.length) :
    (fNewPend S Pend r).Realize v ↔ NewPend l P (v r) := by
  real_simp [fNewPend, realize_fInRule hI, hI.kd, hP, NewPend]

end Realize

end FCD

namespace FCD

open FirstOrder Language Structure DescriptiveComplexity Spec

variable {L' : FirstOrder.Language.{0, 0}} (S S' : Syms L')

noncomputable def fTop {α : Type} (g : α) : L'.Formula α :=
  fo%[g] (S.Act)(g) ∧ ∀ x, ∀ b, (S.Act)(x) → (S.Par)(x, b) → ¬ (fInRule S)⟨g, b⟩

noncomputable def fKeep {α : Type} (x : α) : L'.Formula α :=
  fo%[x] (∀ o, (fInRule S)⟨x, o⟩ → ∀ b, ∀ b', ((S'.Th)(o, b, b') ↔ (S.Th)(o, b, b'))) ∧
    (∀ a, (fInRule S)⟨x, a⟩ → ((S'.Pend)(a) ↔ (S.Pend)(a))) ∧
    (∀ b, ((S'.Par)(x, b) ↔ (S.Par)(x, b)))

noncomputable def fKeepPop {α : Type} (p a : α) : L'.Formula α :=
  fo%[p, a] (∀ o, (fInRule S)⟨p, o⟩ → ∀ b, ∀ b', ((S'.Th)(o, b, b') ↔ (S.Th)(o, b, b'))) ∧
    (∀ b, (fInRule S)⟨p, b⟩ → ((S'.Pend)(b) ↔ ((S.Pend)(b) ∧ ¬ b ≐ a))) ∧
    (∀ b, ((S'.Par)(p, b) ↔ (S.Par)(p, b)))

noncomputable def fConst : L'.Formula Empty :=
  fo% (∀ p, ∀ q, ((S'.D)(p, q) ↔ (S.D)(p, q))) ∧
    (∀ a, ∀ b, ∀ c, ∀ d, ((S'.E)(a, b, c, d) ↔ (S.E)(a, b, c, d))) ∧
    (∀ p, ∀ q, ((S'.T)(p, q) ↔ (S.T)(p, q)))

noncomputable def fPush : L'.Formula Empty :=
  fo% ∃ g, ∃ a, ∃ r', (fTop S)⟨g⟩ ∧ (fInRule S)⟨g, a⟩ ∧ (S.kd Kind.relAtom)(a) ∧ (S.Pend)(a) ∧
    (S.kd Kind.rule)(r') ∧ ¬ (S.Act)(r') ∧ (fLink S S.Th S'.Th)⟨r', a⟩ ∧
    (fFrameOK S S'.Th)⟨r'⟩ ∧ (fNewPend S S'.Pend)⟨r'⟩ ∧ (∀ b, ((S'.Par)(r', b) ↔ b ≐ a)) ∧
    (∀ x, ((S'.Act)(x) ↔ ((S.Act)(x) ∨ x ≐ r'))) ∧ (∀ x, (S.Act)(x) → (fKeep S S')⟨x⟩)

noncomputable def fReplace : L'.Formula Empty :=
  fo% ∃ g, ∃ a, ∃ r', (fTop S)⟨g⟩ ∧ (fInRule S)⟨g, a⟩ ∧ (S.kd Kind.relAtom)(a) ∧ (S.Pend)(a) ∧
    (∀ b, (fInRule S)⟨g, b⟩ → (S.kd Kind.relAtom)(b) → (S.Pend)(b) → b ≐ a) ∧
    (S.kd Kind.rule)(r') ∧ (¬ (S.Act)(r') ∨ r' ≐ g) ∧ (fLink S S.Th S'.Th)⟨r', a⟩ ∧
    (fFrameOK S S'.Th)⟨r'⟩ ∧ (fNewPend S S'.Pend)⟨r'⟩ ∧ (∀ b, ((S'.Par)(r', b) ↔ (S.Par)(g, b))) ∧
    (∀ x, ((S'.Act)(x) ↔ (((S.Act)(x) ∧ ¬ x ≐ g) ∨ x ≐ r'))) ∧
    (∀ x, (S.Act)(x) → ¬ x ≐ g → (fKeep S S')⟨x⟩)

noncomputable def fPop : L'.Formula Empty :=
  fo% ∃ g, ∃ a, ∃ p, (fTop S)⟨g⟩ ∧
    (∀ b, (fInRule S)⟨g, b⟩ → (S.kd Kind.relAtom)(b) → ¬ (S.Pend)(b)) ∧
    (S.Par)(g, a) ∧ (S.Act)(p) ∧ ¬ p ≐ g ∧ (fInRule S)⟨p, a⟩ ∧
    (∀ x, ((S'.Act)(x) ↔ ((S.Act)(x) ∧ ¬ x ≐ g))) ∧
    (∀ x, (S.Act)(x) → ¬ x ≐ g → ¬ x ≐ p → (fKeep S S')⟨x⟩) ∧ (fKeepPop S S')⟨p, a⟩

noncomputable def fStep : L'.Formula Empty :=
  fConst S S' ⊓ (fPush S S' ⊔ (fReplace S S' ⊔ fPop S S'))

section Realize

variable {S S'} {l : List Token} {σ σ' : St} {M : L'.Structure (Fin l.length)}

theorem realize_fTop (hI : Interp S l σ M) {α : Type} (g : α) (v : α → Fin l.length) :
    (fTop S g).Realize v ↔ Top l σ (v g) := by
  real_simp [fTop, realize_fInRule hI, hI.Act, hI.Par, Top]

theorem realize_fKeep (hI : Interp S l σ M) (hI' : Interp S' l σ' M) {α : Type} (x : α)
    (v : α → Fin l.length) : (fKeep S S' x).Realize v ↔ Keep l σ σ' (v x) := by
  real_simp [fKeep, realize_fInRule hI, hI.Th', hI'.Th', hI.Pend, hI'.Pend, hI.Par, hI'.Par,
    Formula.realize_rel, Keep, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]

theorem realize_fKeepPop (hI : Interp S l σ M) (hI' : Interp S' l σ' M) {α : Type} (p a : α)
    (v : α → Fin l.length) : (fKeepPop S S' p a).Realize v ↔ KeepPop l σ σ' (v p) (v a) := by
  real_simp [fKeepPop, realize_fInRule hI, hI.Th', hI'.Th', hI.Pend, hI'.Pend, hI.Par, hI'.Par,
    Formula.realize_rel, Formula.realize_equal, KeepPop, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

theorem realize_fConst (hI : Interp S l σ M) (hI' : Interp S' l σ' M) (v : Empty → Fin l.length) :
    Formula.Realize (fConst S S') v ↔ Const l σ σ' := by
  real_simp [fConst, hI.D, hI'.D, hI.E', hI'.E', hI.T, hI'.T, Formula.realize_rel, Const,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]

theorem realize_fPush (hI : Interp S l σ M) (hI' : Interp S' l σ' M) (v : Empty → Fin l.length) :
    Formula.Realize (fPush S S') v ↔ Push l σ σ' := by
  real_simp [fPush, realize_fTop hI, realize_fInRule hI, realize_fLink hI hI.Th' hI'.Th',
    realize_fFrameOK hI hI'.Th', realize_fNewPend hI hI'.Pend, realize_fKeep hI hI', hI.kd,
    hI.Pend, hI.Act, hI'.Act, hI'.Par, Formula.realize_equal, Push]

theorem realize_fReplace (hI : Interp S l σ M) (hI' : Interp S' l σ' M)
    (v : Empty → Fin l.length) : Formula.Realize (fReplace S S') v ↔ Replace l σ σ' := by
  real_simp [fReplace, realize_fTop hI, realize_fInRule hI, realize_fLink hI hI.Th' hI'.Th',
    realize_fFrameOK hI hI'.Th', realize_fNewPend hI hI'.Pend, realize_fKeep hI hI', hI.kd,
    hI.Pend, hI.Act, hI'.Act, hI.Par, hI'.Par, Formula.realize_equal, Replace]

theorem realize_fPop (hI : Interp S l σ M) (hI' : Interp S' l σ' M) (v : Empty → Fin l.length) :
    Formula.Realize (fPop S S') v ↔ Pop l σ σ' := by
  real_simp [fPop, realize_fTop hI, realize_fInRule hI, realize_fKeep hI hI',
    realize_fKeepPop hI hI', hI.kd, hI.Pend, hI.Act, hI'.Act, hI.Par, Formula.realize_equal, Pop]

theorem realize_fStep (hI : Interp S l σ M) (hI' : Interp S' l σ' M) (v : Empty → Fin l.length) :
    Formula.Realize (fStep S S') v ↔ Step l σ σ' := by
  simp only [fStep, Formula.realize_inf, Formula.realize_sup, realize_fConst hI hI',
    realize_fPush hI hI', realize_fReplace hI hI', realize_fPop hI hI', Step]

end Realize

end FCD
