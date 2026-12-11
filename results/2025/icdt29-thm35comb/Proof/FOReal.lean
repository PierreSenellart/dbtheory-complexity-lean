import Proof.Walk

/-!
# Realization of the builders
-/

namespace FCD

open FirstOrder Language Structure DescriptiveComplexity Spec

/-- The simp set reading realizations of builders. -/
syntax "real_simp" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| real_simp [$ls,*]) =>
    `(tactic| simp (config := {contextual := true}) only [Formula.realize_inf,
      Formula.realize_sup, Formula.realize_iAlls, Formula.realize_iExs, Formula.realize_imp,
      Formula.realize_not, Formula.realize_iff, Formula.realize_rel₁, Formula.realize_rel₂,
      Formula.realize_top, Formula.realize_bot, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
      Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi, Fin.forall_fin_zero_pi,
      Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.cons_succ, Fin.forall_iff, Fin.exists_iff,
      Fin.val_mk, Fin.is_lt, Fin.ext_iff, exists_prop, true_and, and_true, not_lt,
      Bool.not_eq_true, and_assoc, and_self_left, kd, kp, $ls,*])

variable {L' : FirstOrder.Language.{0, 0}} {S : Syms L'} {l : List Token} {σ : St}
  {M : L'.Structure (Fin l.length)}

theorem realize_fInRule (hI : Interp S l σ M) {α : Type} (r o : α) (v : α → Fin l.length) :
    (fInRule S r o).Realize v ↔ InRule l (v r) (v o) := by
  real_simp [fInRule, realize_fKP hI, hI.lt, hI.kd, InRule]
  exact and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h z h1 h2 => h z (by omega) h1 h2,
    fun h z _ h1 h2 => h z h1 h2⟩)

theorem realize_fDigOf' (hI : Interp S l σ M) {α : Type} (m d : α) (v : α → Fin l.length) :
    (fDigOf S m d).Realize v ↔ DigOf l (v m) (v d) := realize_fDigOf hI m d v

theorem realize_fInAtom (hI : Interp S l σ M) {α : Type} (q s : α) (v : α → Fin l.length) :
    (fInAtom S q s).Realize v ↔ InAtom l (v q) (v s) := by
  real_simp [fInAtom, realize_fKP hI, hI.lt, hI.kd, InAtom]
  exact and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h z h1 h2 => h z (by omega) h1 h2,
    fun h z _ h1 h2 => h z h1 h2⟩)

theorem realize_fItem (hI : Interp S l σ M) {α : Type} (p m : α) (v : α → Fin l.length) :
    (fItem S p m).Realize v ↔ Item l (v p) (v m) := by
  real_simp [fItem, realize_fDigOf hI, realize_fInRule hI, realize_fInAtom hI, hI.kd, Item]

variable (S) in
noncomputable def fSib {α : Type} (p' p : α) : L'.Formula α :=
  fo%[p', p] ∃ m, (fItem S)⟨p', m⟩ ∧ (fItem S)⟨p, m⟩ ∧
    ((fKP S Kind.IsMarker)⟨p'⟩ ↔ (fKP S Kind.IsMarker)⟨p⟩)

theorem realize_fSib (hI : Interp S l σ M) {α : Type} (p' p : α) (v : α → Fin l.length) :
    (fSib S p' p).Realize v ↔ Sib l (v p') (v p) := by
  real_simp [fSib, realize_fItem hI, realize_fKP hI, Sib]
  simp only [← Bool.eq_iff_iff]

variable (S) in
noncomputable def fIsItem {α : Type} (p : α) : L'.Formula α :=
  fo%[p] ∃ m, (fItem S)⟨p, m⟩

theorem realize_fIsItem (hI : Interp S l σ M) {α : Type} (p : α) (v : α → Fin l.length) :
    (fIsItem S p).Realize v ↔ IsItem l (v p) := by
  real_simp [fIsItem, realize_fItem hI, IsItem]

variable (S) in
noncomputable def fFirstI {α : Type} (p : α) : L'.Formula α :=
  fo%[p] (fIsItem S)⟨p⟩ ∧ ∀ p', (fSib S)⟨p', p⟩ → ¬ (S.lt)(p', p)

theorem realize_fFirstI (hI : Interp S l σ M) {α : Type} (p : α) (v : α → Fin l.length) :
    (fFirstI S p).Realize v ↔ FirstI l (v p) := by
  real_simp [fFirstI, realize_fIsItem hI, realize_fSib hI, hI.lt, FirstI]

variable (S) in
noncomputable def fPrevI {α : Type} (p' p : α) : L'.Formula α :=
  fo%[p', p] (fSib S)⟨p', p⟩ ∧ (S.lt)(p', p) ∧
    ∀ z, (fSib S)⟨z, p⟩ → ¬ ((S.lt)(p', z) ∧ (S.lt)(z, p))

theorem realize_fPrevI (hI : Interp S l σ M) {α : Type} (p' p : α) (v : α → Fin l.length) :
    (fPrevI S p' p).Realize v ↔ PrevI l (v p') (v p) := by
  real_simp [fPrevI, realize_fSib hI, hI.lt, PrevI]

theorem Interp.E' (hI : Interp S l σ M) (f : Fin 4 → Fin l.length) :
    RelMap S.E f ↔ σ.E (f 0) (f 1) (f 2) (f 3) := by
  have : f = ![f 0, f 1, f 2, f 3] := by
    funext i; fin_cases i <;> rfl
  rw [this, hI.E]; rfl

theorem Interp.Th' (hI : Interp S l σ M) (f : Fin 3 → Fin l.length) :
    RelMap S.Th f ↔ σ.Th (f 0) (f 1) (f 2) := by
  have : f = ![f 0, f 1, f 2] := by
    funext i; fin_cases i <;> rfl
  rw [this, hI.Th]; rfl

variable (S) in
noncomputable def fDOK : L'.Formula Empty :=
  fo% ∀ p, ∀ q, (S.D)(p, q) ↔ ((fIsItem S)⟨p⟩ ∧ (fIsItem S)⟨q⟩ ∧
    (((fFirstI S)⟨p⟩ ∧ (fFirstI S)⟨q⟩) ∨
      ∃ p', ∃ q', (fPrevI S)⟨p', p⟩ ∧ (fPrevI S)⟨q', q⟩ ∧ (S.D)(p', q')))

theorem realize_fDOK (hI : Interp S l σ M) (v : Empty → Fin l.length) :
    Formula.Realize (fDOK S) v ↔ DOK l σ.D := by
  real_simp [fDOK, realize_fIsItem hI, realize_fFirstI hI, realize_fPrevI hI, hI.D, DOK]

variable (S) in
noncomputable def fIsEnd {α : Type} (x : α) : L'.Formula α :=
  fo%[x] ∀ y, ¬ (S.lt)(y, x)

theorem realize_fIsEnd (hI : Interp S l σ M) {α : Type} (x : α) (v : α → Fin l.length) :
    (fIsEnd S x).Realize v ↔ IsEnd l (v x) := by
  real_simp [fIsEnd, hI.lt, IsEnd]

variable (S) in
noncomputable def fBd {α : Type} (x : α) : L'.Formula α :=
  fo%[x] (S.kd Kind.letter)(x) ∨ (fIsEnd S)⟨x⟩

theorem realize_fBd (hI : Interp S l σ M) {α : Type} (x : α) (v : α → Fin l.length) :
    (fBd S x).Realize v ↔ Bd l (v x) := by
  real_simp [fBd, hI.kd, realize_fIsEnd hI, Bd]

variable (S) in
noncomputable def fBLt {α : Type} (b b' : α) : L'.Formula α :=
  fo%[b, b'] (S.kd Kind.letter)(b) ∧ (((S.kd Kind.letter)(b') ∧ (S.lt)(b, b')) ∨ (fIsEnd S)⟨b'⟩)

theorem realize_fBLt (hI : Interp S l σ M) {α : Type} (b b' : α) (v : α → Fin l.length) :
    (fBLt S b b').Realize v ↔ BLt l (v b) (v b') := by
  real_simp [fBLt, hI.kd, hI.lt, realize_fIsEnd hI, BLt]

variable (S) in
noncomputable def fBLe {α : Type} (b b' : α) : L'.Formula α :=
  fo%[b, b'] ((fBd S)⟨b⟩ ∧ b ≐ b') ∨ (fBLt S)⟨b, b'⟩

theorem realize_fBLe (hI : Interp S l σ M) {α : Type} (b b' : α) (v : α → Fin l.length) :
    (fBLe S b b').Realize v ↔ BLe l (v b) (v b') := by
  real_simp [fBLe, realize_fBd hI, realize_fBLt hI, BLe, Formula.realize_equal]

variable (S) in
noncomputable def fBSucc {α : Type} (b b' : α) : L'.Formula α :=
  fo%[b, b'] (S.kd Kind.letter)(b) ∧
    (((S.kd Kind.letter)(b') ∧ (S.lt)(b, b') ∧
        ∀ z, (S.kd Kind.letter)(z) → ¬ ((S.lt)(b, z) ∧ (S.lt)(z, b'))) ∨
      ((fIsEnd S)⟨b'⟩ ∧ ∀ z, (S.kd Kind.letter)(z) → ¬ (S.lt)(b, z)))

theorem realize_fBSucc (hI : Interp S l σ M) {α : Type} (b b' : α) (v : α → Fin l.length) :
    (fBSucc S b b').Realize v ↔ BSucc l (v b) (v b') := by
  real_simp [fBSucc, hI.kd, hI.lt, realize_fIsEnd hI, BSucc]

variable (S) in
noncomputable def fFirstB {α : Type} (b : α) : L'.Formula α :=
  fo%[b] ((S.kd Kind.letter)(b) ∧ ∀ z, (S.kd Kind.letter)(z) → ¬ (S.lt)(z, b)) ∨
    ((fIsEnd S)⟨b⟩ ∧ ∀ z, ¬ (S.kd Kind.letter)(z))

theorem realize_fFirstB (hI : Interp S l σ M) {α : Type} (b : α) (v : α → Fin l.length) :
    (fFirstB S b).Realize v ↔ FirstB l (v b) := by
  real_simp [fFirstB, hI.kd, hI.lt, realize_fIsEnd hI, FirstB]

variable (S) in
noncomputable def fEOK : L'.Formula Empty :=
  fo% ∀ b, ∀ x, ∀ c, ∀ y, (S.E)(b, x, c, y) ↔ ((fBd S)⟨b⟩ ∧ (fBd S)⟨c⟩ ∧ ((x ≐ b ∧ y ≐ c) ∨
    ∃ x', ∃ y', (fBSucc S)⟨x', x⟩ ∧ (fBSucc S)⟨y', y⟩ ∧ (S.E)(b, x', c, y')))

theorem realize_fEOK (hI : Interp S l σ M) (v : Empty → Fin l.length) :
    Formula.Realize (fEOK S) v ↔ EOK l σ.E := by
  real_simp [fEOK, realize_fBd hI, realize_fBSucc hI, hI.E', EOK, Formula.realize_rel,
    Formula.realize_equal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]

variable (S) in
noncomputable def fNameEq {α : Type} (m1 m2 : α) : L'.Formula α :=
  fo%[m1, m2] (∀ d, (fDigOf S)⟨m1, d⟩ → (S.one)(d) →
      ∃ d', (fDigOf S)⟨m2, d'⟩ ∧ (S.D)(d, d') ∧ (S.one)(d')) ∧
    (∀ d', (fDigOf S)⟨m2, d'⟩ → (S.one)(d') →
      ∃ d, (fDigOf S)⟨m1, d⟩ ∧ (S.D)(d, d') ∧ (S.one)(d))

theorem realize_fNameEq (hI : Interp S l σ M) {α : Type} (m1 m2 : α) (v : α → Fin l.length) :
    (fNameEq S m1 m2).Realize v ↔ NameEq l σ.D (v m1) (v m2) := by
  real_simp [fNameEq, realize_fDigOf hI, hI.D, hI.one, NameEq]

variable (S) in
noncomputable def fWordEq {α : Type} (b1 b2 b3 b4 : α) : L'.Formula α :=
  fo%[b1, b2, b3, b4] (S.E)(b1, b2, b3, b4) ∧ ∀ x, ∀ y, (fBLe S)⟨b1, x⟩ → (fBLt S)⟨x, b2⟩ →
    (S.E)(b1, x, b3, y) → ((S.kd Kind.letter)(y) ∧ (fNameEq S)⟨x, y⟩)

theorem realize_fWordEq (hI : Interp S l σ M) {α : Type} (b1 b2 b3 b4 : α)
    (v : α → Fin l.length) :
    (fWordEq S b1 b2 b3 b4).Realize v ↔ WordEq l σ.D σ.E (v b1) (v b2) (v b3) (v b4) := by
  real_simp [fWordEq, realize_fBLe hI, realize_fBLt hI, realize_fNameEq hI, hI.kd, hI.E',
    WordEq, Formula.realize_rel, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]

end FCD
