import Proof.MemDefs

/-!
# Formula builders for the kernel

Atomic formulas for the relations of the structure and the guessed relations, quantifiers
over single elements and over tuples, and the derived formulas (order, wide positions,
active domain, ripple-carry additions), each with its realization.
-/

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

set_option linter.unusedSectionVars false

namespace ProofDC.Mem

variable (q : Param)

/-- The language of the kernel. -/
abbrev Lk : Language := (L q).sum (blk q).lang

variable {q} {α : Type}

/-- A guessed relation, as a formula. -/
def fB (i : Idx q) (t : Fin (arIdx q i) → α) : (Lk q).Formula α :=
  Relations.formula (Sum.inr ⟨i, rfl⟩ : (Lk q).Relations (arIdx q i)) fun k => Term.var (t k)

/-- A relation of the structure, as a formula. -/
def fL {n : ℕ} (R : (L q).Relations n) (t : Fin n → α) : (Lk q).Formula α :=
  Relations.formula (Sum.inl R : (Lk q).Relations n) fun k => Term.var (t k)

/-- Equality of two variables. -/
def fEq (x y : α) : (Lk q).Formula α := Term.equal (Term.var x) (Term.var y)

/-- Quantifying over one element. -/
noncomputable def all1 (φ : (Lk q).Formula (α ⊕ Unit)) : (Lk q).Formula α := φ.iAlls Unit

/-- Quantifying existentially over one element. -/
noncomputable def ex1 (φ : (Lk q).Formula (α ⊕ Unit)) : (Lk q).Formula α := φ.iExs Unit

/-- Quantifying over a tuple. -/
noncomputable def allT (k : ℕ) (φ : (Lk q).Formula (α ⊕ Fin k)) : (Lk q).Formula α :=
  φ.iAlls (Fin k)

/-- Quantifying existentially over a tuple. -/
noncomputable def exT (k : ℕ) (φ : (Lk q).Formula (α ⊕ Fin k)) : (Lk q).Formula α :=
  φ.iExs (Fin k)

section Realize

variable {A : Type} [(L q).Structure A] (ρ : (blk q).Assignment A) (v : α → A)

/-- The expanded structure. -/
abbrev expS : (Lk q).Structure A := @sumStructure (L q) (blk q).lang A _ ((blk q).structure ρ)

theorem realize_fB (i : Idx q) (t : Fin (arIdx q i) → α) :
    @Formula.Realize _ A (expS ρ) _ (fB i t) v ↔ ρ i (fun k => v (t k)) := by
  exact Iff.rfl

theorem realize_fL {n : ℕ} (R : (L q).Relations n) (t : Fin n → α) :
    @Formula.Realize _ A (expS ρ) _ (fL R t) v ↔ RelMap R (fun k => v (t k)) := by
  exact Iff.rfl

theorem realize_fEq (x y : α) :
    @Formula.Realize _ A (expS ρ) _ (fEq (q := q) x y) v ↔ v x = v y := by
  exact Iff.rfl

theorem realize_all1 (φ : (Lk q).Formula (α ⊕ Unit)) :
    @Formula.Realize _ A (expS ρ) _ (all1 φ) v ↔
      ∀ a : A, @Formula.Realize _ A (expS ρ) _ φ (Sum.elim v fun _ => a) := by
  letI := expS ρ
  unfold all1
  rw [Formula.realize_iAlls]
  constructor
  · intro h a
    exact h fun _ => a
  · intro h i
    have := h (i ())
    convert this using 2

theorem realize_ex1 (φ : (Lk q).Formula (α ⊕ Unit)) :
    @Formula.Realize _ A (expS ρ) _ (ex1 φ) v ↔
      ∃ a : A, @Formula.Realize _ A (expS ρ) _ φ (Sum.elim v fun _ => a) := by
  letI := expS ρ
  unfold ex1
  rw [Formula.realize_iExs]
  constructor
  · rintro ⟨i, h⟩
    refine ⟨i (), ?_⟩
    convert h using 2
  · rintro ⟨a, h⟩
    exact ⟨fun _ => a, h⟩

theorem realize_allT (k : ℕ) (φ : (Lk q).Formula (α ⊕ Fin k)) :
    @Formula.Realize _ A (expS ρ) _ (allT k φ) v ↔
      ∀ x : Fin k → A, @Formula.Realize _ A (expS ρ) _ φ (Sum.elim v x) := by
  letI := expS ρ
  exact Formula.realize_iAlls

theorem realize_exT (k : ℕ) (φ : (Lk q).Formula (α ⊕ Fin k)) :
    @Formula.Realize _ A (expS ρ) _ (exT k φ) v ↔
      ∃ x : Fin k → A, @Formula.Realize _ A (expS ρ) _ φ (Sum.elim v x) := by
  letI := expS ρ
  exact Formula.realize_iExs

end Realize

/-! ## Accessor formulas -/

section Access

theorem comp_vec1' {A : Type} (v : α → A) (a : α) : (fun k => v (![a] k)) = ![v a] := by
  funext k; fin_cases k; rfl

theorem comp_vec2' {A : Type} (v : α → A) (a b : α) : (fun k => v (![a, b] k)) = ![v a, v b] := by
  funext k; fin_cases k <;> rfl

theorem comp_vec3' {A : Type} (v : α → A) (a b c : α) :
    (fun k => v (![a, b, c] k)) = ![v a, v b, v c] := by
  funext k; fin_cases k <;> rfl

theorem comp_append' {A : Type} {m n : ℕ} (v : α → A) (t1 : Fin m → α) (t2 : Fin n → α) :
    (fun k => v (Fin.append t1 t2 k)) = Fin.append (fun k => v (t1 k)) (fun k => v (t2 k)) := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · simp [Fin.append_left]
  · simp [Fin.append_right]

theorem comp_snoc' {A : Type} {m : ℕ} (v : α → A) (t : Fin m → α) (p : α) :
    (fun k => v (Fin.snoc (α := fun _ => α) t p k)) =
      Fin.snoc (α := fun _ => A) (fun k => v (t k)) (v p) := by
  have := Fin.comp_snoc v t p
  exact this

/-- `pos y`. -/
def posF (y : α) : (Lk q).Formula α := fL (relPos q) ![y]
/-- `le y p`. -/
def leSF (y p : α) : (Lk q).Formula α := fL (relLe q) ![y, p]
/-- `fact E x̄`. -/
def factF (E : EI q) (t : Fin (ar q E.1) → α) : (Lk q).Formula α := fL (relFact q E.1 E.2) t
/-- `mult E x̄ p`. -/
def multF (E : EI q) (t : Fin (ar q E.1) → α) (p : α) : (Lk q).Formula α :=
  fL (relMult q E.1 E.2) (Fin.snoc (α := fun _ => α) t p)
/-- `tup j y`. -/
def tupF (j : Fin (ar q q.query.answerPred)) (y : α) : (Lk q).Formula α := fL (relTup q j) ![y]
/-- The guessed order. -/
def ordF (a b : α) : (Lk q).Formula α := fB (q := q) .ord ![a, b]
/-- The ranks. -/
def rkF (p b : α) : (Lk q).Formula α := fB (q := q) .rk ![p, b]
/-- The rank bijections. -/
def bijF (p y y' : α) : (Lk q).Formula α := fB (q := q) .bij ![p, y, y']
/-- The running sums. -/
def accF (E : EI q) (t : Fin (ar q E.1) → α) (p a b : α) : (Lk q).Formula α :=
  fB (.acc E) (Fin.append t ![p, a, b])
/-- The carries of the running sums. -/
def accCF (E : EI q) (t : Fin (ar q E.1) → α) (p a b : α) : (Lk q).Formula α :=
  fB (.accC E) (Fin.append t ![p, a, b])
/-- The reached facts. -/
def reachF (P : II q) (t : Fin (ar q P.1) → α) : (Lk q).Formula α := fB (.reach P) t
/-- The strict order. -/
def beforeF (P Q : II q) (t1 : Fin (ar q P.1) → α) (t2 : Fin (ar q Q.1) → α) :
    (Lk q).Formula α := fB (.before P Q) (Fin.append t1 t2)
/-- The choices. -/
def choiceF (r : RI q) (t : Fin (nv q r) → α) : (Lk q).Formula α := fB (.choice r) t
/-- The counts. -/
def cntF (P : II q) (E : EI q) (t1 : Fin (ar q P.1) → α) (t2 : Fin (ar q E.1) → α) (a b : α) :
    (Lk q).Formula α := fB (.cnt P E) (Fin.append (Fin.append t1 t2) ![a, b])
/-- The partial sums. -/
def psF (r : RI q) (j : Fin (bl q r)) (E : EI q) (t1 : Fin (nv q r) → α) (t2 : Fin (ar q E.1) → α)
    (a b : α) : (Lk q).Formula α := fB (.ps r j E) (Fin.append (Fin.append t1 t2) ![a, b])
/-- The carries of the partial sums. -/
def pcF (r : RI q) (j : Fin (bl q r)) (E : EI q) (t1 : Fin (nv q r) → α) (t2 : Fin (ar q E.1) → α)
    (a b : α) : (Lk q).Formula α := fB (.pc r j E) (Fin.append (Fin.append t1 t2) ![a, b])

variable {A : Type} [(L q).Structure A] (ρ : (blk q).Assignment A) (v : α → A)

theorem realize_posF (y : α) :
    @Formula.Realize _ A (expS ρ) _ (posF (q := q) y) v ↔ Pos q (v y) := by
  rw [posF, realize_fL, comp_vec1']; rfl
theorem realize_leSF (y p : α) :
    @Formula.Realize _ A (expS ρ) _ (leSF (q := q) y p) v ↔ LeS q (v y) (v p) := by
  rw [leSF, realize_fL, comp_vec2']; rfl
theorem realize_factF (E : EI q) (t : Fin (ar q E.1) → α) :
    @Formula.Realize _ A (expS ρ) _ (factF E t) v ↔ FactS E (fun k => v (t k)) := by
  rw [factF, realize_fL]; rfl
theorem realize_multF (E : EI q) (t : Fin (ar q E.1) → α) (p : α) :
    @Formula.Realize _ A (expS ρ) _ (multF E t p) v ↔ MultS E (fun k => v (t k)) (v p) := by
  rw [multF, realize_fL, comp_snoc']; rfl
theorem realize_tupF (j : Fin (ar q q.query.answerPred)) (y : α) :
    @Formula.Realize _ A (expS ρ) _ (tupF j y) v ↔ TupS j (v y) := by
  rw [tupF, realize_fL, comp_vec1']; rfl
theorem realize_ordF (a b : α) :
    @Formula.Realize _ A (expS ρ) _ (ordF (q := q) a b) v ↔ GOrd ρ (v a) (v b) := by
  exact Iff.of_eq (congrArg (ρ Idx.ord) (comp_vec2' v a b))
theorem realize_rkF (p b : α) :
    @Formula.Realize _ A (expS ρ) _ (rkF (q := q) p b) v ↔ GRk ρ (v p) (v b) := by
  exact Iff.of_eq (congrArg (ρ Idx.rk) (comp_vec2' v p b))
theorem realize_bijF (p y y' : α) :
    @Formula.Realize _ A (expS ρ) _ (bijF (q := q) p y y') v ↔ GBij ρ (v p) (v y) (v y') := by
  exact Iff.of_eq (congrArg (ρ Idx.bij) (comp_vec3' v p y y'))
theorem realize_accF (E : EI q) (t : Fin (ar q E.1) → α) (p a b : α) :
    @Formula.Realize _ A (expS ρ) _ (accF E t p a b) v ↔
      GAcc ρ E (fun k => v (t k)) (v p) (v a, v b) := by
  exact Iff.of_eq (congrArg (ρ (Idx.acc E)) (by rw [comp_append', comp_vec3'] :
    (fun k => v (Fin.append t ![p, a, b] k)) = Fin.append (fun k => v (t k)) ![v p, v a, v b]))
theorem realize_accCF (E : EI q) (t : Fin (ar q E.1) → α) (p a b : α) :
    @Formula.Realize _ A (expS ρ) _ (accCF E t p a b) v ↔
      GAccC ρ E (fun k => v (t k)) (v p) (v a, v b) := by
  exact Iff.of_eq (congrArg (ρ (Idx.accC E)) (by rw [comp_append', comp_vec3'] :
    (fun k => v (Fin.append t ![p, a, b] k)) = Fin.append (fun k => v (t k)) ![v p, v a, v b]))
theorem realize_reachF (P : II q) (t : Fin (ar q P.1) → α) :
    @Formula.Realize _ A (expS ρ) _ (reachF P t) v ↔ GReach ρ P (fun k => v (t k)) := by
  exact Iff.rfl
theorem realize_beforeF (P Q : II q) (t1 : Fin (ar q P.1) → α) (t2 : Fin (ar q Q.1) → α) :
    @Formula.Realize _ A (expS ρ) _ (beforeF P Q t1 t2) v ↔
      GBefore ρ P Q (fun k => v (t1 k)) (fun k => v (t2 k)) := by
  exact Iff.of_eq (congrArg (ρ (Idx.before P Q)) (comp_append' v t1 t2))
theorem realize_choiceF (r : RI q) (t : Fin (nv q r) → α) :
    @Formula.Realize _ A (expS ρ) _ (choiceF r t) v ↔ GChoice ρ r (fun k => v (t k)) := by
  exact Iff.rfl
theorem realize_cntF (P : II q) (E : EI q) (t1 : Fin (ar q P.1) → α) (t2 : Fin (ar q E.1) → α)
    (a b : α) : @Formula.Realize _ A (expS ρ) _ (cntF P E t1 t2 a b) v ↔
      GCnt ρ P E (fun k => v (t1 k)) (fun k => v (t2 k)) (v a, v b) := by
  exact Iff.of_eq (congrArg (ρ (Idx.cnt P E)) (by rw [comp_append', comp_append', comp_vec2'] :
    (fun k => v (Fin.append (Fin.append t1 t2) ![a, b] k)) =
      Fin.append (Fin.append (fun k => v (t1 k)) (fun k => v (t2 k))) ![v a, v b]))
theorem realize_psF (r : RI q) (j : Fin (bl q r)) (E : EI q) (t1 : Fin (nv q r) → α)
    (t2 : Fin (ar q E.1) → α) (a b : α) :
    @Formula.Realize _ A (expS ρ) _ (psF r j E t1 t2 a b) v ↔
      GPS ρ r j E (fun k => v (t1 k)) (fun k => v (t2 k)) (v a, v b) := by
  exact Iff.of_eq (congrArg (ρ (Idx.ps r j E)) (by rw [comp_append', comp_append', comp_vec2'] :
    (fun k => v (Fin.append (Fin.append t1 t2) ![a, b] k)) =
      Fin.append (Fin.append (fun k => v (t1 k)) (fun k => v (t2 k))) ![v a, v b]))
theorem realize_pcF (r : RI q) (j : Fin (bl q r)) (E : EI q) (t1 : Fin (nv q r) → α)
    (t2 : Fin (ar q E.1) → α) (a b : α) :
    @Formula.Realize _ A (expS ρ) _ (pcF r j E t1 t2 a b) v ↔
      GPC ρ r j E (fun k => v (t1 k)) (fun k => v (t2 k)) (v a, v b) := by
  exact Iff.of_eq (congrArg (ρ (Idx.pc r j E)) (by rw [comp_append', comp_append', comp_vec2'] :
    (fun k => v (Fin.append (Fin.append t1 t2) ![a, b] k)) =
      Fin.append (Fin.append (fun k => v (t1 k)) (fun k => v (t2 k))) ![v a, v b]))

end Access

end ProofDC.Mem
