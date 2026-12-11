import Problem
import DescriptiveComplexity.Counting.Class
import DescriptiveComplexity.Counting.Encoding
import DescriptiveComplexity.Counting.Restrict
import DescriptiveComplexity.Syntax

/-!
# Theorem 16 of Standke, Tziavelis, Gatterbauer, Kimelfeld, over finite structures

The problem `EXP⟨r, e_md⟩` of `Problem.lean` (for a fixed ranking function `r`, a 0/1 matrix
`M`, and the uniform distribution on `{0,1}^m`) as a counting problem on finite structures of
a relational vocabulary, with a faithful encoding of matrices, a first-order well-formedness
sentence, and a computable decoding of well-formed structures.

A matrix with `n` rows and `m` columns is a structure whose universe has one element per row
and one per column: `row` marks the rows, `rowLt` orders the rows by index, `colLt` orders the
columns by index, `cell(r, c)` says that row `r` has an entry in column `c`, and `one(r, c)`
says that this entry is `1`.  The count of a structure is the sum, over all sets `U` of
columns (the weight vectors `u ∈ {0,1}^m`), of the maximum displacement of the ranking of the
rows under the weights `u` with respect to the ranking under the all-one weights.
-/

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

/-! ### The vocabulary -/

/-- The relation symbols of the vocabulary of matrices. -/
inductive MatRel : ℕ → Type
  /-- `row(a)`: the element `a` is a row (the other elements are columns). -/
  | row : MatRel 1
  /-- `rowLt(a, b)`: the row `a` has a smaller index than the row `b`. -/
  | rowLt : MatRel 2
  /-- `colLt(a, b)`: the column `a` has a smaller index than the column `b`. -/
  | colLt : MatRel 2
  /-- `cell(a, c)`: the row `a` has an entry in the column `c`. -/
  | cell : MatRel 2
  /-- `one(a, c)`: the entry of the row `a` in the column `c` is `1`. -/
  | one : MatRel 2
  deriving DecidableEq

/-- The relational vocabulary of the problem: the same for the four ranking functions. -/
def L (_ : Problem.Param) : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, MatRel⟩

instance (q : Problem.Param) : (L q).IsRelational := fun _ => (inferInstance : IsEmpty Empty)

/-- The symbol `row`. -/
abbrev rowSym (q : Problem.Param) : (L q).Relations 1 := MatRel.row
/-- The symbol `rowLt`. -/
abbrev rowLtSym (q : Problem.Param) : (L q).Relations 2 := MatRel.rowLt
/-- The symbol `colLt`. -/
abbrev colLtSym (q : Problem.Param) : (L q).Relations 2 := MatRel.colLt
/-- The symbol `cell`. -/
abbrev cellSym (q : Problem.Param) : (L q).Relations 2 := MatRel.cell
/-- The symbol `one`. -/
abbrev oneSym (q : Problem.Param) : (L q).Relations 2 := MatRel.one

/-! ### The predicates read off a structure -/

section Predicates

variable (q : Problem.Param) {A : Type} [(L q).Structure A]

/-- `a` is a row. -/
def IsRow (a : A) : Prop := RelMap (rowSym q) ![a]
/-- The row `a` comes before the row `b` in the order of the rows. -/
def RowLt (a b : A) : Prop := RelMap (rowLtSym q) ![a, b]
/-- The column `a` comes before the column `b` in the order of the columns. -/
def ColLt (a b : A) : Prop := RelMap (colLtSym q) ![a, b]
/-- The row `a` has an entry in the column `c`. -/
def Cell (a c : A) : Prop := RelMap (cellSym q) ![a, c]
/-- The entry of the row `a` in the column `c` is `1`. -/
def One (a c : A) : Prop := RelMap (oneSym q) ![a, c]

end Predicates

/-! ### The count of a structure -/

section Semantics

variable (q : Problem.Param) {A : Type} [(L q).Structure A]

/-- The entry of the row `a` in the column `c` of the weighted matrix `M ◦ u` is `1`, where the
weight vector `u` is given by its values on the columns (its values elsewhere are ignored). -/
def Wt (u : A → Bool) (a c : A) : Prop := One q a c ∧ u c = true

/-- The row `a` of `M ◦ u` has an entry `1` in some column: its `Max` score is `1`
(otherwise all its entries, if any, are `0`). -/
def HasOne (u : A → Bool) (a : A) : Prop := ∃ c, ¬IsRow q c ∧ Wt q u a c

/-- The `Sum` score of the row `a` of `M ◦ u`: the number of its entries equal to `1`. -/
noncomputable def sumScore (u : A → Bool) (a : A) : ℕ :=
  Nat.card {c : A // ¬IsRow q c ∧ Wt q u a c}

/-- The row `a` of `M ◦ u` comes strictly before the row `b` in the lexicographic order (left
to right along the order of the columns, each column ascending): at the first column where
they differ, `a` has `0` and `b` has `1`. -/
def LexBefore (u : A → Bool) (a b : A) : Prop :=
  ∃ c, ¬IsRow q c ∧ ¬Wt q u a c ∧ Wt q u b c ∧
    ∀ c', ¬IsRow q c' → ColLt q c' c → (Wt q u a c' ↔ Wt q u b c')

/-- Under the ranking function `p`, the row `a` of `M ◦ u` is placed strictly before the row `b`,
independently of tie-breaking: increasing `Max` for `r^asc_Max`, decreasing `Max` for
`r^dsc_Max`, increasing `Sum` for `r_Sum`, lexicographic for `r_Lex`. -/
def AheadBy (p : Problem.Param) (u : A → Bool) (a b : A) : Prop :=
  match p with
  | .maxAsc => ¬HasOne q u a ∧ HasOne q u b
  | .maxDsc => HasOne q u a ∧ ¬HasOne q u b
  | .sum => sumScore q u a < sumScore q u b
  | .lex => LexBefore q u a b

/-- Under the ranking function `q`, the row `a` of `M ◦ u` is placed strictly before the row
`b`, independently of tie-breaking. -/
def Ahead (u : A → Bool) (a b : A) : Prop := AheadBy q q u a b

/-- In the ranking `q(M ◦ u)`, the row `b` comes before the row `a`: it is strictly ahead, or
the two are tied and `b` comes first in the order of the rows. -/
def Precedes (u : A → Bool) (b a : A) : Prop :=
  Ahead q u b a ∨ (¬Ahead q u a b ∧ RowLt q b a)

/-- The position of the row `a` in the ranking `q(M ◦ u)`: one plus the number of rows that come
before it. -/
noncomputable def rank (u : A → Bool) (a : A) : ℕ :=
  Nat.card {b : A // IsRow q b ∧ Precedes q u b a} + 1

open Classical in
/-- The maximum displacement `e_md(q(M ◦ u))` with respect to the original ranking `q(M)`
(the ranking under the all-one weights): the maximum over the rows of the distance between
their two positions (`0` when there is no row). -/
noncomputable def effect [Fintype A] (u : A → Bool) : ℕ :=
  (Finset.univ.filter (IsRow q)).sup fun a =>
    Int.natAbs ((rank q u a : ℤ) - (rank q (fun _ => true) a : ℤ))

open Classical in
/-- The count of a finite structure: the sum of `e_md(q(M ◦ u))` over all weight vectors
`u ∈ {0,1}^m`, given as the maps `u : A → Bool` that vanish on the rows. -/
noncomputable def countFin [Fintype A] : ℕ :=
  ∑ u ∈ Finset.univ.filter (fun u : A → Bool => ∀ a, IsRow q a → u a = false), effect q u

open Classical in
/-- The count of a structure: `countFin` if it is finite, `0` otherwise. -/
noncomputable def countOf (A : Type) [(L q).Structure A] : ℕ :=
  if _ : Finite A then @countFin q A _ (Fintype.ofFinite A) else 0

end Semantics

/-! ### Invariance under isomorphism -/

private theorem comp_vec1 {A B : Type} (f : A → B) (a : A) : f ∘ ![a] = ![f a] := by
  ext i; fin_cases i; rfl

private theorem comp_vec2 {A B : Type} (f : A → B) (a b : A) : f ∘ ![a, b] = ![f a, f b] := by
  ext i; fin_cases i <;> rfl

section Invariance

variable {q : Problem.Param} {A B : Type} [(L q).Structure A] [(L q).Structure B]
  (e : A ≃[L q] B)
include e

private theorem rel1_e (R : (L q).Relations 1) (a : A) : RelMap R ![e a] ↔ RelMap R ![a] := by
  rw [← comp_vec1]; exact e.map_rel R ![a]

private theorem rel2_e (R : (L q).Relations 2) (a b : A) :
    RelMap R ![e a, e b] ↔ RelMap R ![a, b] := by
  rw [← comp_vec2]; exact e.map_rel R ![a, b]

private theorem isRow_e (a : A) : IsRow q (e a) ↔ IsRow q a := rel1_e e _ a

private theorem colLt_e (a b : A) : ColLt q (e a) (e b) ↔ ColLt q a b := rel2_e e _ a b

private theorem rowLt_e (a b : A) : RowLt q (e a) (e b) ↔ RowLt q a b := rel2_e e _ a b

private theorem wt_e (u : A → Bool) (a c : A) :
    Wt q (fun b => u (e.symm b)) (e a) (e c) ↔ Wt q u a c := by
  simp only [Wt, One, rel2_e e, Language.Equiv.symm_apply_apply]

private theorem hasOne_e (u : A → Bool) (a : A) :
    HasOne q (fun b => u (e.symm b)) (e a) ↔ HasOne q u a := by
  refine (e.toEquiv.exists_congr fun {c} => ?_).symm
  change _ ↔ ¬IsRow q (e c) ∧ Wt q _ (e a) (e c)
  rw [isRow_e e, wt_e e]

private theorem sumScore_e (u : A → Bool) (a : A) :
    sumScore q (fun b => u (e.symm b)) (e a) = sumScore q u a := by
  refine (Nat.card_congr (e.toEquiv.subtypeEquiv fun c => ?_)).symm
  change _ ↔ ¬IsRow q (e c) ∧ Wt q _ (e a) (e c)
  rw [isRow_e e, wt_e e]

private theorem lexBefore_e (u : A → Bool) (a b : A) :
    LexBefore q (fun b => u (e.symm b)) (e a) (e b) ↔ LexBefore q u a b := by
  refine (e.toEquiv.exists_congr fun {c} => ?_).symm
  change _ ↔ ¬IsRow q (e c) ∧ ¬Wt q _ (e a) (e c) ∧ Wt q _ (e b) (e c) ∧
    ∀ c', ¬IsRow q c' → ColLt q c' (e c) → (Wt q _ (e a) c' ↔ Wt q _ (e b) c')
  rw [isRow_e e, wt_e e, wt_e e]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  refine e.toEquiv.forall_congr fun {c'} => ?_
  change _ ↔ ¬IsRow q (e c') → ColLt q (e c') (e c) → (Wt q _ (e a) (e c') ↔ Wt q _ (e b) (e c'))
  rw [isRow_e e, colLt_e e, wt_e e, wt_e e]

private theorem ahead_e (u : A → Bool) (a b : A) :
    Ahead q (fun b => u (e.symm b)) (e a) (e b) ↔ Ahead q u a b := by
  unfold Ahead AheadBy
  cases q
  · simp only [hasOne_e e]
  · simp only [hasOne_e e]
  · simp only [sumScore_e e]
  · exact lexBefore_e e u a b

private theorem precedes_e (u : A → Bool) (a b : A) :
    Precedes q (fun b => u (e.symm b)) (e a) (e b) ↔ Precedes q u a b := by
  simp only [Precedes, ahead_e e, rowLt_e e]

private theorem rank_e (u : A → Bool) (a : A) :
    rank q (fun b => u (e.symm b)) (e a) = rank q u a := by
  unfold rank
  congr 1
  refine (Nat.card_congr (e.toEquiv.subtypeEquiv fun c => ?_)).symm
  change _ ↔ IsRow q (e c) ∧ Precedes q _ (e c) (e a)
  rw [isRow_e e, precedes_e e]

private theorem effect_e [Fintype A] [Fintype B] (u : A → Bool) :
    effect q (fun b => u (e.symm b)) = effect q u := by
  classical
  unfold effect
  have hmap : (Finset.univ.filter (IsRow q)).map e.toEquiv.toEmbedding =
      Finset.univ.filter (IsRow q (A := B)) := by
    ext b
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact (isRow_e e a).mpr ha
    · intro hb
      refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
      rw [← isRow_e e, Language.Equiv.apply_symm_apply]
      exact hb
  rw [← hmap, Finset.sup_map]
  congr 1
  funext a
  have h2 := rank_e e (fun _ => true) a
  simp only [Function.comp_apply, Equiv.toEmbedding_apply] at h2 ⊢
  change Int.natAbs ((rank q (fun b => u (e.symm b)) (e a) : ℤ) - (rank q _ (e a) : ℤ)) = _
  rw [rank_e e, h2]

private theorem countFin_e [Fintype A] [Fintype B] :
    countFin q (A := A) = countFin q (A := B) := by
  classical
  unfold countFin
  refine Finset.sum_equiv (e.toEquiv.arrowCongr (Equiv.refl Bool)) (fun u => ?_) (fun u _ => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.arrowCongr_apply,
      Equiv.coe_refl, Function.comp_apply, id]
    refine e.toEquiv.forall_congr fun {a} => ?_
    change _ ↔ IsRow q (e a) → u (e.symm (e a)) = false
    rw [isRow_e e, Language.Equiv.symm_apply_apply]
  · exact (effect_e e u).symm

end Invariance

/-- **The problem `EXP⟨q, e_md⟩` on finite structures**, as a count: the sum, over all weight
vectors `u ∈ {0,1}^m` (the maps on the columns), of the maximum displacement `e_md(q(M ◦ u))`
of the ranking of the rows of `M ◦ u` with respect to the ranking `q(M)`; `0` on infinite
structures. -/
noncomputable def problem (q : Problem.Param) : CountingProblem (L q) where
  Count := fun A _ => countOf q A
  iso_invariant := fun {A B} _ _ e => by
    by_cases hA : Finite A
    · have hB : Finite B := Finite.of_equiv A e.toEquiv
      simp only [countOf, hA, hB, ↓reduceDIte]
      exact @countFin_e q A B _ _ e (Fintype.ofFinite A) (Fintype.ofFinite B)
    · have hB : ¬Finite B := fun h => hA (Finite.of_equiv B e.toEquiv.symm)
      simp only [countOf, hA, hB, ↓reduceDIte]

/-! ### Well-formedness -/

/-- The well-formed structures: those that represent a matrix (a list of rows of the same length
`m`, with entries in `{0, 1}`).  The elements are the rows (marked by `row`) and the columns
(the other elements); `cell` holds exactly between a row and a column; `one` only where `cell`
holds; `rowLt` is a strict linear order on the rows and `colLt` one on the columns; and there is
a row if there is a column (a matrix with no row has no column). -/
structure WF (q : Problem.Param) (A : Type) [(L q).Structure A] : Prop where
  /-- `cell` only relates a row to a column. -/
  cell_typed : ∀ x y : A, Cell q x y → IsRow q x ∧ ¬IsRow q y
  /-- Every row has an entry in every column. -/
  cell_total : ∀ x y : A, IsRow q x ∧ ¬IsRow q y → Cell q x y
  /-- `one` only holds at entries. -/
  one_cell : ∀ x y : A, One q x y → Cell q x y
  /-- `rowLt` only relates rows. -/
  rowLt_typed : ∀ x y : A, RowLt q x y → IsRow q x ∧ IsRow q y
  /-- `rowLt` is irreflexive. -/
  rowLt_irrefl : ∀ x : A, ¬RowLt q x x
  /-- `rowLt` is transitive. -/
  rowLt_trans : ∀ x y z : A, RowLt q x y ∧ RowLt q y z → RowLt q x z
  /-- `rowLt` is total on the rows. -/
  rowLt_total : ∀ x y : A, IsRow q x ∧ IsRow q y → RowLt q x y ∨ x = y ∨ RowLt q y x
  /-- `colLt` only relates columns. -/
  colLt_typed : ∀ x y : A, ColLt q x y → ¬IsRow q x ∧ ¬IsRow q y
  /-- `colLt` is irreflexive. -/
  colLt_irrefl : ∀ x : A, ¬ColLt q x x
  /-- `colLt` is transitive. -/
  colLt_trans : ∀ x y z : A, ColLt q x y ∧ ColLt q y z → ColLt q x z
  /-- `colLt` is total on the columns. -/
  colLt_total : ∀ x y : A, ¬IsRow q x ∧ ¬IsRow q y → ColLt q x y ∨ x = y ∨ ColLt q y x
  /-- If there is a column, there is a row. -/
  row_of_col : ∀ x : A, ¬IsRow q x → ∃ y : A, IsRow q y

/-- **The well-formedness sentence**: the first-order sentence whose models are the structures
satisfying `WF` (see `realize_wfSentence`). -/
noncomputable def wfSentence (q : Problem.Param) : (L q).Sentence :=
  (fo% ∀ x y, (cellSym q)(x, y) → (rowSym q)(x) ∧ ¬ (rowSym q)(y)) ⊓
  ((fo% ∀ x y, (rowSym q)(x) ∧ ¬ (rowSym q)(y) → (cellSym q)(x, y)) ⊓
  ((fo% ∀ x y, (oneSym q)(x, y) → (cellSym q)(x, y)) ⊓
  ((fo% ∀ x y, (rowLtSym q)(x, y) → (rowSym q)(x) ∧ (rowSym q)(y)) ⊓
  ((fo% ∀ x, ¬ (rowLtSym q)(x, x)) ⊓
  ((fo% ∀ x y z, (rowLtSym q)(x, y) ∧ (rowLtSym q)(y, z) → (rowLtSym q)(x, z)) ⊓
  ((fo% ∀ x y, (rowSym q)(x) ∧ (rowSym q)(y) →
      (rowLtSym q)(x, y) ∨ x ≐ y ∨ (rowLtSym q)(y, x)) ⊓
  ((fo% ∀ x y, (colLtSym q)(x, y) → ¬ (rowSym q)(x) ∧ ¬ (rowSym q)(y)) ⊓
  ((fo% ∀ x, ¬ (colLtSym q)(x, x)) ⊓
  ((fo% ∀ x y z, (colLtSym q)(x, y) ∧ (colLtSym q)(y, z) → (colLtSym q)(x, z)) ⊓
  ((fo% ∀ x y, ¬ (rowSym q)(x) ∧ ¬ (rowSym q)(y) →
      (colLtSym q)(x, y) ∨ x ≐ y ∨ (colLtSym q)(y, x)) ⊓
  (fo% ∀ x, ¬ (rowSym q)(x) → ∃ y, (rowSym q)(y))))))))))))

/-- The models of `wfSentence` are the structures satisfying `WF`. -/
theorem realize_wfSentence (q : Problem.Param) (A : Type) [(L q).Structure A] :
    A ⊨ wfSentence q ↔ WF q A := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, Formula.realize_rel₁, Formula.realize_rel₂,
    Formula.realize_not, Formula.realize_sup, Formula.realize_equal, Term.realize_var,
    Sum.elim_inr, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.cons_one]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

/-! ### The encoding of matrices -/

/-- The rows of an instance. -/
def rows (M : Problem.Instance) : List (List Bool) := M

/-- The number of column elements of the encoding: the length of the longest row (`0` when
there is no row).  On a matrix (all rows of the same length) it is the number `m` of
columns. -/
def width (M : Problem.Instance) : ℕ := ((rows M).map List.length).foldr max 0

/-- The universe of the encoding of an instance: one element per row, then one per column. -/
abbrev Univ (M : Problem.Instance) : Type := Fin (rows M).length ⊕ Fin (width M)

/-- The entry of the row `i` in the column `j`, `false` (that is, `0`) where there is none. -/
def entry (M : Problem.Instance) (i j : ℕ) : Bool := ((rows M).getD i []).getD j false

/-- The relations of the encoding of an instance, as computations. -/
def encRel (M : Problem.Instance) : ∀ {k : ℕ}, MatRel k → (Fin k → Univ M) → Bool
  | _, .row, x => (x 0).isLeft
  | _, .rowLt, x =>
    match x 0, x 1 with
    | .inl i, .inl i' => decide (i < i')
    | _, _ => false
  | _, .colLt, x =>
    match x 0, x 1 with
    | .inr j, .inr j' => decide (j < j')
    | _, _ => false
  | _, .cell, x =>
    match x 0, x 1 with
    | .inl i, .inr j => decide ((j : ℕ) < ((rows M).getD i []).length)
    | _, _ => false
  | _, .one, x =>
    match x 0, x 1 with
    | .inl i, .inr j => entry M i j
    | _, _ => false

private theorem width_cons (r : List Bool) (M : List (List Bool)) :
    width (r :: M) = max r.length (width M) := rfl

private theorem width_le_sum (M : List (List Bool)) : width M ≤ (M.map List.length).sum := by
  induction M with
  | nil => simp [width, rows]
  | cons r M ih => rw [width_cons, List.map_cons, List.sum_cons]; omega

private theorem sum_le_mul (M : List (List Bool)) :
    (M.map List.length).sum ≤ M.length * width M := by
  induction M with
  | nil => simp
  | cons r M ih =>
    rw [width_cons, List.map_cons, List.sum_cons, List.length_cons]
    have h1 : M.length * width M ≤ M.length * max r.length (width M) :=
      Nat.mul_le_mul_left _ (le_max_right _ _)
    have h2 : r.length ≤ max r.length (width M) := le_max_left _ _
    nlinarith

private theorem size_eq (M : List (List Bool)) :
    Problem.size M = (M.map List.length).sum + M.length + 1 := by
  induction M with
  | nil => simp [Problem.size]
  | cons r M ih =>
    simp only [Problem.size, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

private theorem length_le_width (M : List (List Bool)) (r : List Bool) (hr : r ∈ M) :
    r.length ≤ width M := by
  induction M with
  | nil => simp at hr
  | cons r' M ih =>
    rw [width_cons]
    rcases List.mem_cons.mp hr with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

private theorem width_eq_of_wellFormed (M : Problem.Instance) (hM : Problem.WellFormed M = true) :
    width M = Problem.numCols M := by
  have hall : ∀ r ∈ rows M, r.length = Problem.numCols M := by
    intro r hr
    have := List.all_eq_true.mp hM r hr
    simpa using this
  cases hM' : rows M with
  | nil => simp [width, Problem.numCols, rows] at hM' ⊢; simp [hM']
  | cons r M' =>
    have key : ∀ M'' : List (List Bool), (∀ r ∈ M'', r.length = Problem.numCols M) →
        width M'' ≤ Problem.numCols M := by
      intro M'' h
      induction M'' with
      | nil => simp [width, rows]
      | cons r'' M'' ih =>
        rw [width_cons]
        exact max_le (le_of_eq (h r'' (by simp))) (ih fun r hr => h r (by simp [hr]))
    apply le_antisymm (key _ hall)
    have hr : r ∈ rows M := by rw [hM']; simp
    rw [← hall r hr]
    exact length_le_width _ r hr

/-- **The encoding of an instance**: the universe has one element per row and one per column
(as many columns as the longest row has entries), `row` marks the rows, `rowLt` and `colLt`
order the rows and the columns by index, `cell(i, j)` holds when the row `i` has an entry in
the column `j`, and `one(i, j)` when that entry is `1`.  The universe has `n + m` elements for
a matrix of `n` rows and `m` columns, of size `n·m + n + 1`. -/
def encoding (q : Problem.Param) : Encoding (L q) Problem.Instance where
  size := Problem.size
  Univ := Univ
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun M {_} R x => encRel M R x
  card_le := ⟨1, 1, fun M => by
    have h1 := width_le_sum (rows M)
    have h2 := size_eq (rows M)
    have hc : Nat.card (Univ M) = (rows M).length + width M := by
      simp [Univ, Nat.card_eq_fintype_card, Fintype.card_sum]
    rw [hc, pow_one, one_mul]
    change _ ≤ Problem.size (rows M) + 1
    have : width (rows M) = width M := rfl
    omega⟩
  le_card := ⟨1, 2, fun M => by
    have h1 := sum_le_mul (rows M)
    have h2 := size_eq (rows M)
    have hc : Nat.card (Univ M) = (rows M).length + width M := by
      simp [Univ, Nat.card_eq_fintype_card, Fintype.card_sum]
    rw [hc, one_mul]
    change Problem.size (rows M) ≤ _
    have h1' : (List.map List.length (rows M)).sum ≤ (rows M).length * width M := h1
    rw [h2]
    nlinarith [Nat.zero_le ((rows M).length * width M)]⟩

theorem encoding_size (q : Problem.Param) : (encoding q).size = Problem.size := rfl

/-! ### Rows of a 0/1 matrix as bit vectors -/

section Vectors

open Problem

/-- Under the ranking function `p`, the 0/1 row `x` is placed strictly before the 0/1 row `y`
independently of tie-breaking, stated on bit vectors. -/
def AheadVec {m : ℕ} (p : Param) (x y : Fin m → Bool) : Prop :=
  match p with
  | .maxAsc => (∀ k, x k = false) ∧ ∃ k, y k = true
  | .maxDsc => (∃ k, x k = true) ∧ ∀ k, y k = false
  | .sum => (Finset.univ.filter fun k => x k = true).card <
      (Finset.univ.filter fun k => y k = true).card
  | .lex => ∃ k, x k = false ∧ y k = true ∧ ∀ k' < k, x k' = y k'

private theorem bitToRat_mul (a b : Bool) : bitToRat a * bitToRat b = bitToRat (a && b) := by
  cases a <;> cases b <;> simp [bitToRat]

private theorem bitToRat_lt (a b : Bool) : bitToRat a < bitToRat b ↔ a = false ∧ b = true := by
  cases a <;> cases b <;> norm_num [bitToRat]

private theorem bitToRat_inj (a b : Bool) : bitToRat a = bitToRat b ↔ a = b := by
  cases a <;> cases b <;> norm_num [bitToRat]

private theorem weightRow_eq {m : ℕ} (t : List Bool) (ht : t.length = m) (v : Fin m → Bool) :
    weightRow t (weightVector v) = List.ofFn (fun k : Fin m => bitToRat (t.getD k false && v k)) := by
  apply List.ext_getElem
  · simp [weightRow, weightVector, ht]
  · intro k h1 h2
    have hk : k < t.length := by simp [weightRow, weightVector] at h1; omega
    simp [weightRow, weightVector, List.getElem_zipWith, bitToRat_mul, List.getElem?_eq_getElem hk]

private theorem replicate_eq (m : ℕ) :
    List.replicate m (1 : ℚ) = weightVector (fun _ : Fin m => true) := by
  simp [weightVector, bitToRat]

private theorem rowSum_ofFn {m : ℕ} (x : Fin m → Bool) :
    rowSum (List.ofFn fun k => bitToRat (x k)) =
      ((Finset.univ.filter fun k => x k = true).card : ℚ) := by
  rw [rowSum, List.sum_ofFn, ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun k _ => ?_
  cases x k <;> simp [bitToRat]

private theorem rowMax_ofFn {m : ℕ} (x : Fin m → Bool) :
    rowMax (List.ofFn fun k => bitToRat (x k)) =
      if ∃ k, x k = true then ((1 : ℚ) : WithBot ℚ)
      else if m = 0 then ⊥ else ((0 : ℚ) : WithBot ℚ) := by
  unfold rowMax
  split_ifs with h h0
  · obtain ⟨k, hk⟩ := h
    refine List.maximum_eq_coe_iff.mpr ⟨?_, ?_⟩
    · simp only [List.mem_ofFn]
      exact ⟨k, by simp [hk, bitToRat]⟩
    · intro a ha
      simp only [List.mem_ofFn] at ha
      obtain ⟨k', rfl⟩ := ha
      cases x k' <;> norm_num [bitToRat]
  · subst h0
    exact List.maximum_eq_bot.mpr (by simp)
  · simp only [not_exists, Bool.not_eq_true] at h
    refine List.maximum_eq_coe_iff.mpr ⟨?_, ?_⟩
    · simp only [List.mem_ofFn]
      refine ⟨⟨0, Nat.pos_of_ne_zero h0⟩, ?_⟩
      simp [h, bitToRat]
    · intro a ha
      simp only [List.mem_ofFn] at ha
      obtain ⟨k', rfl⟩ := ha
      simp [h, bitToRat]

private theorem rowMax_lt {m : ℕ} (x y : Fin m → Bool) :
    rowMax (List.ofFn fun k => bitToRat (x k)) < rowMax (List.ofFn fun k => bitToRat (y k)) ↔
      (∀ k, x k = false) ∧ ∃ k, y k = true := by
  rw [rowMax_ofFn, rowMax_ofFn]
  by_cases hx : ∃ k, x k = true
  · have : ¬∀ k, x k = false := fun h => by obtain ⟨k, hk⟩ := hx; simp [h k] at hk
    simp only [hx, ite_true, this, false_and, iff_false]
    split_ifs <;> simp
  · have hx' : ∀ k, x k = false := by simpa only [not_exists, Bool.not_eq_true] using hx
    rw [ite_eq_right hx]
    by_cases hy : ∃ k, y k = true
    · have h0 : m ≠ 0 := by obtain ⟨k, -⟩ := hy; exact (Fin.pos k).ne'
      rw [ite_eq_left hy, ite_eq_right h0]
      simp only [hx', implies_true, hy, and_self, iff_true]
      exact WithBot.coe_lt_coe.mpr (by norm_num)
    · rw [ite_eq_right hy]
      simp only [hy, and_false, iff_false]
      exact lt_irrefl _

private theorem lexLt_ofFn : ∀ {m : ℕ} (f g : Fin m → ℚ),
    lexLt (List.ofFn f) (List.ofFn g) = true ↔ ∃ k, f k < g k ∧ ∀ k' < k, f k' = g k'
  | 0, f, g => by simp [lexLt]
  | m + 1, f, g => by
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [lexLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    rw [lexLt_ofFn, Fin.exists_fin_succ]
    constructor
    · rintro (h | ⟨h0, k, hk, hk'⟩)
      · exact Or.inl ⟨h, fun k' hk' => absurd hk' (Fin.not_lt_zero _)⟩
      · refine Or.inr ⟨k, hk, fun k' hlt => ?_⟩
        cases k' using Fin.cases with
        | zero => exact h0
        | succ j => exact hk' j (Fin.succ_lt_succ_iff.mp hlt)
    · rintro (⟨h, -⟩ | ⟨k, hk, hk'⟩)
      · exact Or.inl h
      · exact Or.inr ⟨hk' 0 (Fin.succ_pos _), k, hk,
          fun j hj => hk' j.succ (Fin.succ_lt_succ_iff.mpr hj)⟩

private theorem ahead_ofFn {m : ℕ} (p : Param) (x y : Fin m → Bool) :
    ahead p (List.ofFn fun k => bitToRat (x k)) (List.ofFn fun k => bitToRat (y k)) = true ↔
      AheadVec p x y := by
  cases p
  · simp only [ahead, decide_eq_true_eq, AheadVec]
    exact rowMax_lt x y
  · simp only [ahead, decide_eq_true_eq, AheadVec]
    rw [rowMax_lt y x]
    exact and_comm
  · simp only [ahead, decide_eq_true_eq, AheadVec, rowSum_ofFn, Nat.cast_lt]
  · simp only [ahead, AheadVec]
    rw [lexLt_ofFn]
    simp only [bitToRat_lt, bitToRat_inj, and_assoc]

end Vectors

/-! ### Structures laid out as a matrix -/

section Layout

variable {q : Problem.Param} {A : Type} [(L q).Structure A] {n m : ℕ}
  (σ : Fin n ⊕ Fin m ≃ A) (hrow : ∀ x, IsRow q (σ x) ↔ x.isLeft = true)
include hrow

private theorem isRow_inl (i : Fin n) : IsRow q (σ (.inl i)) := (hrow _).mpr rfl

private theorem not_isRow_inr (k : Fin m) : ¬IsRow q (σ (.inr k)) := fun h => by
  simpa using (hrow _).mp h

private theorem exists_col (P : A → Prop) : (∃ c, ¬IsRow q c ∧ P c) ↔ ∃ k, P (σ (.inr k)) := by
  constructor
  · rintro ⟨c, hc, hP⟩
    obtain ⟨x, rfl⟩ := σ.surjective c
    cases x with
    | inl i => exact absurd (isRow_inl σ hrow i) hc
    | inr k => exact ⟨k, hP⟩
  · rintro ⟨k, hk⟩
    exact ⟨_, not_isRow_inr σ hrow k, hk⟩

private theorem forall_col (P : A → Prop) : (∀ c, ¬IsRow q c → P c) ↔ ∀ k, P (σ (.inr k)) := by
  constructor
  · intro h k
    exact h _ (not_isRow_inr σ hrow k)
  · intro h c hc
    obtain ⟨x, rfl⟩ := σ.surjective c
    cases x with
    | inl i => exact absurd (isRow_inl σ hrow i) hc
    | inr k => exact h k

private theorem card_col (P : A → Prop) :
    Nat.card {c // ¬IsRow q c ∧ P c} = Nat.card {k : Fin m // P (σ (.inr k))} := by
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun k => ⟨σ (.inr k.1), not_isRow_inr σ hrow _, k.2⟩) ⟨?_, ?_⟩)
  · intro k k' h
    exact Subtype.ext (Sum.inr_injective (σ.injective (congrArg Subtype.val h)))
  · rintro ⟨c, hc, hP⟩
    obtain ⟨x, rfl⟩ := σ.surjective c
    cases x with
    | inl i => exact absurd (isRow_inl σ hrow i) hc
    | inr k => exact ⟨⟨k, hP⟩, rfl⟩

private theorem card_row (P : A → Prop) :
    Nat.card {b // IsRow q b ∧ P b} = Nat.card {i : Fin n // P (σ (.inl i))} := by
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun i => ⟨σ (.inl i.1), isRow_inl σ hrow _, i.2⟩) ⟨?_, ?_⟩)
  · intro i i' h
    exact Subtype.ext (Sum.inl_injective (σ.injective (congrArg Subtype.val h)))
  · rintro ⟨b, hb, hP⟩
    obtain ⟨x, rfl⟩ := σ.surjective b
    cases x with
    | inl i => exact ⟨⟨i, hP⟩, rfl⟩
    | inr k => exact absurd hb (not_isRow_inr σ hrow k)

open Classical in
private theorem sup_row [Fintype A] (f : A → ℕ) :
    (Finset.univ.filter (IsRow q)).sup f = Finset.univ.sup fun i : Fin n => f (σ (.inl i)) := by
  have : Finset.univ.filter (IsRow q) = Finset.univ.map
      ⟨fun i : Fin n => σ (.inl i), fun i i' h => Sum.inl_injective (σ.injective h)⟩ := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hb
      obtain ⟨x, rfl⟩ := σ.surjective b
      cases x with
      | inl i => exact ⟨i, rfl⟩
      | inr k => exact absurd hb (not_isRow_inr σ hrow k)
    · rintro ⟨i, rfl⟩
      exact isRow_inl σ hrow i
  rw [this, Finset.sup_map]
  rfl

variable (M : Problem.Instance)

/-- The row `i` of `M ◦ v` as a bit vector. -/
def xv (M : Problem.Instance) {m : ℕ} (v : Fin m → Bool) (i : ℕ) : Fin m → Bool :=
  fun k => entry M i k && v k

/-- The rows of `M ◦ v`, as lists of rationals. -/
def wrows (M : Problem.Instance) {n m : ℕ} (v : Fin m → Bool) : Fin n → List ℚ :=
  fun i => List.ofFn fun k => Problem.bitToRat (xv M v i k)

variable (hone : ∀ i j, One q (σ (.inl i)) (σ (.inr j)) ↔ entry M i j = true)
  (hcolLt : ∀ j j', ColLt q (σ (.inr j)) (σ (.inr j')) ↔ j < j')
  (hrowLt : ∀ i i', RowLt q (σ (.inl i)) (σ (.inl i')) ↔ i < i')

omit hrow in
include hone in
private theorem wt_iff (u : A → Bool) (v : Fin m → Bool) (hu : ∀ k, u (σ (.inr k)) = v k)
    (i : Fin n) (k : Fin m) :
    Wt q u (σ (.inl i)) (σ (.inr k)) ↔ xv M v i k = true := by
  simp [Wt, hone, hu, xv]

include hone hcolLt in
private theorem aheadBy_iff (p : Problem.Param) (u : A → Bool) (v : Fin m → Bool)
    (hu : ∀ k, u (σ (.inr k)) = v k) (i j : Fin n) :
    AheadBy q p u (σ (.inl i)) (σ (.inl j)) ↔ AheadVec p (xv M v i) (xv M v j) := by
  have hhas : ∀ i : Fin n, HasOne q u (σ (.inl i)) ↔ ∃ k, xv M v i k = true := fun i => by
    rw [HasOne, exists_col σ hrow]
    simp only [wt_iff σ M hone u v hu]
  cases p
  · simp only [AheadBy, AheadVec, hhas, not_exists, Bool.not_eq_true]
  · simp only [AheadBy, AheadVec, hhas, not_exists, Bool.not_eq_true]
  · simp only [AheadBy, AheadVec, sumScore, card_col σ hrow, wt_iff σ M hone u v hu]
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Fintype.card_subtype]
  · simp only [AheadBy, AheadVec, LexBefore, exists_col σ hrow]
    refine exists_congr fun k => ?_
    rw [wt_iff σ M hone u v hu, wt_iff σ M hone u v hu, Bool.not_eq_true]
    refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
    rw [forall_col σ hrow (fun c' => ColLt q c' (σ (.inr k)) →
      (Wt q u (σ (.inl i)) c' ↔ Wt q u (σ (.inl j)) c'))]
    simp only [hcolLt, wt_iff σ M hone u v hu, Bool.coe_iff_coe]

include hone hcolLt hrowLt in
private theorem precedes_iff (u : A → Bool) (v : Fin m → Bool) (hu : ∀ k, u (σ (.inr k)) = v k)
    (j i : Fin n) :
    Precedes q u (σ (.inl j)) (σ (.inl i)) ↔ Problem.precedes q (wrows M v) j i = true := by
  unfold Precedes Ahead Problem.precedes wrows
  rw [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, ahead_ofFn,
    ahead_ofFn, decide_eq_true_eq, aheadBy_iff σ hrow M hone hcolLt,
    aheadBy_iff σ hrow M hone hcolLt, hrowLt]
  all_goals exact hu

include hone hcolLt hrowLt in
private theorem rank_eq (u : A → Bool) (v : Fin m → Bool) (hu : ∀ k, u (σ (.inr k)) = v k)
    (i : Fin n) :
    rank q u (σ (.inl i)) = Problem.rank q (wrows M v) i := by
  unfold rank Problem.rank
  congr 1
  rw [card_row σ hrow, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun j =>
    precedes_iff σ hrow M hone hcolLt hrowLt u v hu j i)

include hone hcolLt hrowLt in
private theorem effect_eq [Fintype A] (u : A → Bool) (v : Fin m → Bool)
    (hu : ∀ k, u (σ (.inr k)) = v k) :
    effect q u = Problem.maxDisplacement
      (Problem.rank q (wrows (n := n) M (fun _ : Fin m => true)))
      (Problem.rank q (wrows (n := n) M v)) := by
  unfold effect Problem.maxDisplacement
  rw [sup_row σ hrow]
  refine congrArg _ (funext fun i => ?_)
  rw [rank_eq σ hrow M hone hcolLt hrowLt u v hu,
    rank_eq σ hrow M hone hcolLt hrowLt (fun _ => true) (fun _ => true) (fun _ => rfl)]

include hone hcolLt hrowLt in
private theorem countFin_eq_sum [Fintype A] :
    countFin q (A := A) = ∑ v : Fin m → Bool, Problem.maxDisplacement
      (Problem.rank q (wrows (n := n) M (fun _ : Fin m => true)))
      (Problem.rank q (wrows (n := n) M v)) := by
  classical
  unfold countFin
  symm
  refine Finset.sum_nbij' (fun v a => Sum.elim (fun _ => false) v (σ.symm a))
    (fun u k => u (σ (.inr k))) (fun v _ => ?_) (fun u _ => Finset.mem_univ _)
    (fun v _ => ?_) (fun u hu => ?_) (fun v _ => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro a ha
    obtain ⟨x, rfl⟩ := σ.surjective a
    cases x with
    | inl i => simp
    | inr k => exact absurd ha (not_isRow_inr σ hrow k)
  · funext k
    simp
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    funext a
    obtain ⟨x, rfl⟩ := σ.surjective a
    cases x with
    | inl i => simp [hu _ (isRow_inl σ hrow i)]
    | inr k => simp
  · exact (effect_eq σ hrow M hone hcolLt hrowLt _ v (fun k => by simp)).symm

end Layout

/-- **The count of a structure laid out as a matrix is the count of the matrix**: if the rows and
the columns of a finite structure are enumerated by `σ` along the orders `rowLt` and `colLt`, and
`one` holds exactly at the entries `1` of the matrix `M`, then the structure has the count of
`M`. -/
theorem countFin_eq_count {q : Problem.Param} {A : Type} [(L q).Structure A] [Fintype A]
    (M : Problem.Instance) (hwf : Problem.WellFormed M = true) {n m : ℕ}
    (hn : (rows M).length = n) (hm : Problem.numCols M = m) (σ : Fin n ⊕ Fin m ≃ A)
    (hrow : ∀ x, IsRow q (σ x) ↔ x.isLeft = true)
    (hone : ∀ i j, One q (σ (.inl i)) (σ (.inr j)) ↔ entry M i j = true)
    (hcolLt : ∀ j j', ColLt q (σ (.inr j)) (σ (.inr j')) ↔ j < j')
    (hrowLt : ∀ i i', RowLt q (σ (.inl i)) (σ (.inl i')) ↔ i < i') :
    countFin q (A := A) = Problem.count q M := by
  subst hn hm
  rw [countFin_eq_sum σ hrow M hone hcolLt hrowLt]
  unfold Problem.count
  rw [ite_eq_left hwf]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hlen : ∀ i : Fin (rows M).length, ((rows M).get i).length = Problem.numCols M := by
    intro i
    have := List.all_eq_true.mp hwf _ (List.get_mem (rows M) i)
    simpa using this
  have hw : ∀ w : Fin (Problem.numCols M) → Bool,
      Problem.weightedRows M (Problem.weightVector w) = wrows M w := by
    intro w
    funext i
    unfold Problem.weightedRows wrows xv entry
    refine (weightRow_eq ((rows M).get i) (hlen i) w).trans ?_
    have : (rows M).getD i [] = (rows M).get i := by
      have hi : i.1 < (rows M).length := i.2
      show (rows M).getD i.1 [] = (rows M).get ⟨i.1, hi⟩
      rw [List.get_eq_getElem]
      exact List.getD_eq_getElem _ _ hi
    rw [this]
  unfold Problem.effect
  rw [replicate_eq, hw, hw]
  rfl

/-! ### Faithfulness of the encoding -/

section Faithful

variable (q : Problem.Param) (M : Problem.Instance)

/-- The structure of the encoding of `M`, on `Univ M`. -/
abbrev encStr : (L q).Structure (Univ M) := (encoding q).str M

attribute [local instance] encStr

private theorem enc_isRow (x : Univ M) : IsRow q x ↔ x.isLeft = true := Iff.rfl

private theorem enc_rowLt (x y : Univ M) :
    RowLt q x y ↔ ∃ i i', x = .inl i ∧ y = .inl i' ∧ i < i' := by
  change encRel M MatRel.rowLt ![x, y] = true ↔ _
  rcases x with i | j <;> rcases y with i' | j' <;> simp [encRel]

private theorem enc_colLt (x y : Univ M) :
    ColLt q x y ↔ ∃ j j', x = .inr j ∧ y = .inr j' ∧ j < j' := by
  change encRel M MatRel.colLt ![x, y] = true ↔ _
  rcases x with i | j <;> rcases y with i' | j' <;> simp [encRel]

private theorem enc_cell (x y : Univ M) :
    Cell q x y ↔ ∃ i j, x = .inl i ∧ y = .inr j ∧ (j : ℕ) < ((rows M).getD i []).length := by
  change encRel M MatRel.cell ![x, y] = true ↔ _
  rcases x with i | j <;> rcases y with i' | j' <;> simp [encRel]

private theorem enc_one (x y : Univ M) :
    One q x y ↔ ∃ i j, x = .inl i ∧ y = .inr j ∧ entry M i j = true := by
  change encRel M MatRel.one ![x, y] = true ↔ _
  rcases x with i | j <;> rcases y with i' | j' <;> simp [encRel]

private theorem lengths_of_wellFormed (hM : Problem.WellFormed M = true) :
    ∀ r ∈ rows M, r.length = width M := by
  intro r hr
  rw [width_eq_of_wellFormed M hM]
  simpa using List.all_eq_true.mp hM r hr

private theorem wellFormed_of_lengths (h : ∀ r ∈ rows M, width M ≤ r.length) :
    Problem.WellFormed M = true := by
  have heq : ∀ r ∈ rows M, r.length = width M := fun r hr =>
    le_antisymm (length_le_width _ r hr) (h r hr)
  show (rows M).all (fun row => row.length == Problem.numCols M) = true
  rw [List.all_eq_true]
  intro r hr
  cases hM : rows M with
  | nil => change r ∈ rows M at hr; rw [hM] at hr; simp at hr
  | cons r₀ M' =>
    have hnum : Problem.numCols M = r₀.length := by
      unfold Problem.numCols
      change ((rows M).headD []).length = _
      rw [hM]; rfl
    rw [hnum, heq r hr, heq r₀ (by rw [hM]; simp)]
    simp

private theorem enc_WF (hM : Problem.WellFormed M = true) : WF q (Univ M) := by
  have hlen := lengths_of_wellFormed M hM
  have hget : ∀ i : Fin (rows M).length, ((rows M).getD i []).length = width M := fun i => by
    rw [List.getD_eq_getElem _ _ i.2]
    exact hlen _ (List.getElem_mem _)
  constructor
  · intro x y h
    obtain ⟨i, j, rfl, rfl, -⟩ := (enc_cell q M x y).mp h
    simp [enc_isRow]
  · rintro x y ⟨hx, hy⟩
    rcases x with i | j <;> rcases y with i' | j' <;> simp [enc_isRow] at hx hy
    exact (enc_cell q M _ _).mpr ⟨i, j', rfl, rfl, by rw [hget i]; exact j'.2⟩
  · intro x y h
    obtain ⟨i, j, rfl, rfl, he⟩ := (enc_one q M x y).mp h
    refine (enc_cell q M _ _).mpr ⟨i, j, rfl, rfl, ?_⟩
    by_contra hc
    unfold entry at he
    rw [List.getD_eq_default _ _ (by omega)] at he
    exact Bool.false_ne_true he
  · intro x y h
    obtain ⟨i, i', rfl, rfl, -⟩ := (enc_rowLt q M x y).mp h
    simp [enc_isRow]
  · intro x h
    obtain ⟨i, i', rfl, h1, h2⟩ := (enc_rowLt q M x x).mp h
    cases h1
    exact lt_irrefl _ h2
  · rintro x y z ⟨hxy, hyz⟩
    obtain ⟨a, b, rfl, rfl, hab⟩ := (enc_rowLt q M _ _).mp hxy
    obtain ⟨c, d, h3, rfl, hcd⟩ := (enc_rowLt q M _ _).mp hyz
    obtain rfl := Sum.inl.inj h3
    exact (enc_rowLt q M _ _).mpr ⟨_, _, rfl, rfl, lt_trans hab hcd⟩
  · rintro x y ⟨hx, hy⟩
    rcases x with i | j <;> rcases y with i' | j' <;> simp [enc_isRow] at hx hy
    rcases lt_trichotomy i i' with h | rfl | h
    · exact Or.inl ((enc_rowLt q M _ _).mpr ⟨_, _, rfl, rfl, h⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ((enc_rowLt q M _ _).mpr ⟨_, _, rfl, rfl, h⟩))
  · intro x y h
    obtain ⟨j, j', rfl, rfl, -⟩ := (enc_colLt q M x y).mp h
    simp [enc_isRow]
  · intro x h
    obtain ⟨j, j', rfl, h1, h2⟩ := (enc_colLt q M x x).mp h
    cases h1
    exact lt_irrefl _ h2
  · rintro x y z ⟨hxy, hyz⟩
    obtain ⟨a, b, rfl, rfl, hab⟩ := (enc_colLt q M _ _).mp hxy
    obtain ⟨c, d, h3, rfl, hcd⟩ := (enc_colLt q M _ _).mp hyz
    obtain rfl := Sum.inr.inj h3
    exact (enc_colLt q M _ _).mpr ⟨_, _, rfl, rfl, lt_trans hab hcd⟩
  · rintro x y ⟨hx, hy⟩
    rcases x with i | j <;> rcases y with i' | j' <;> simp [enc_isRow] at hx hy
    rcases lt_trichotomy j j' with h | rfl | h
    · exact Or.inl ((enc_colLt q M _ _).mpr ⟨_, _, rfl, rfl, h⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ((enc_colLt q M _ _).mpr ⟨_, _, rfl, rfl, h⟩))
  · intro x hx
    rcases x with i | j
    · simp [enc_isRow] at hx
    · have hpos : 0 < (rows M).length := by
        rcases hM' : rows M with _ | ⟨r, M'⟩
        · have : width M = 0 := by unfold width; rw [hM']; rfl
          exact absurd j.2 (by omega)
        · simp
      exact ⟨.inl ⟨0, hpos⟩, rfl⟩

private theorem wellFormed_of_enc_WF (h : WF q (Univ M)) :
    Problem.WellFormed M = true := by
  apply wellFormed_of_lengths
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  by_contra hc
  push Not at hc
  have hcell := h.cell_total (.inl ⟨i, hi⟩) (.inr ⟨(rows M)[i].length, hc⟩)
    ⟨rfl, by simp [enc_isRow]⟩
  obtain ⟨i', j', h1, h2, h3⟩ := (enc_cell q M _ _).mp hcell
  cases h1
  cases h2
  rw [List.getD_eq_getElem _ _ hi] at h3
  exact lt_irrefl _ h3

private theorem enc_count (hW : Problem.WellFormed M = true) :
    countFin q (A := Univ M) = Problem.count q M :=
  countFin_eq_count M hW rfl (width_eq_of_wellFormed M hW).symm (Equiv.refl _)
    (fun x => Iff.rfl) (fun i j => Iff.rfl)
    (fun j j' => by simp [enc_colLt]) (fun i i' => by simp [enc_rowLt])

end Faithful

/-- **The encoding is faithful**: on every instance, the count of the encoded structure,
restricted to well-formed structures, is the count of the instance (`0` on a list of rows of
different lengths, whose encoding is not well-formed). -/
theorem faithful (q : Problem.Param) :
    (encoding q).CountFaithful (Problem.count q) ((problem q).restrict (wfSentence q)) := by
  intro M
  by_cases hW : Problem.WellFormed M = true
  · have hwf : (encoding q).Univ M ⊨ wfSentence q :=
      (realize_wfSentence q _).mpr (enc_WF q M hW)
    rw [CountingProblem.restrict_of_realize _ _ _ hwf]
    change Problem.count q M = countOf q ((encoding q).Univ M)
    unfold countOf
    rw [dite_eq_left (Finite.of_fintype _)]
    rw [show Fintype.ofFinite ((encoding q).Univ M) = (encoding q).fintype M from
      Subsingleton.elim _ _]
    exact (enc_count q M hW).symm
  · have hwf : ¬(encoding q).Univ M ⊨ wfSentence q := fun h =>
      hW (wellFormed_of_enc_WF q M ((realize_wfSentence q ((encoding q).Univ M)).mp h))
    rw [CountingProblem.restrict_of_not_realize _ _ _ hwf]
    unfold Problem.count
    rw [ite_eq_right hW]

/-! ### Positions along a strict linear order -/

section Position

variable {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] (R : α → α → Prop)
  [DecidableRel R]

/-- The position of `a` along `R`: the number of elements strictly below it. -/
def pos (a : α) : ℕ := (Finset.univ.filter fun b => R b a).card

variable {P R}
variable (htyped : ∀ x y, R x y → P x ∧ P y) (hirr : ∀ x, ¬R x x)
  (htrans : ∀ x y z, R x y ∧ R y z → R x z)
  (htot : ∀ x y, P x ∧ P y → R x y ∨ x = y ∨ R y x)

include hirr htrans in
private theorem pos_lt_pos {a b : α} (h : R a b) : pos R a < pos R b := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨a, by simp [h], by simp [hirr a]⟩
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact htrans c a b ⟨hc, h⟩

omit [DecidablePred P] in
include hirr htrans htot in
private theorem lt_iff_pos {a b : α} (ha : P a) (hb : P b) : R a b ↔ pos R a < pos R b := by
  refine ⟨pos_lt_pos hirr htrans, fun h => ?_⟩
  rcases htot a b ⟨ha, hb⟩ with h' | rfl | h'
  · exact h'
  · exact absurd h (lt_irrefl _)
  · exact absurd (pos_lt_pos hirr htrans h') (lt_asymm h)

omit [DecidablePred P] in
include hirr htrans htot in
private theorem pos_inj {a b : α} (ha : P a) (hb : P b) (h : pos R a = pos R b) : a = b := by
  rcases htot a b ⟨ha, hb⟩ with h' | h' | h'
  · exact absurd h (pos_lt_pos hirr htrans h').ne
  · exact h'
  · exact absurd h (pos_lt_pos hirr htrans h').ne'

include htyped hirr in
private theorem pos_lt_card {a : α} (ha : P a) : pos R a < (Finset.univ.filter P).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨a, by simp [ha], by simp [hirr a]⟩
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact (htyped c a hc).1

/-- The elements satisfying `P`, numbered by their positions along `R`. -/
noncomputable def posEquiv : {a // P a} ≃ Fin (Finset.univ.filter P).card :=
  Equiv.ofBijective (fun a => ⟨pos R a.1, pos_lt_card htyped hirr a.2⟩) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b h => Subtype.ext (pos_inj hirr htrans htot a.2 b.2 ?_), ?_⟩
    · exact congrArg Fin.val h
    · simp [Fintype.card_subtype]

include htyped hirr htrans htot in
private theorem pos_posEquiv_symm (i : Fin (Finset.univ.filter P).card) :
    pos R ((posEquiv htyped hirr htrans htot).symm i).1 = i := by
  have := (posEquiv htyped hirr htrans htot).apply_symm_apply i
  exact congrArg Fin.val this

end Position

/-! ### The decoding -/

section Decoder

variable {q : Problem.Param} (S : FinPresentation (L q))

/-- `row(a)` in a presented structure. -/
def rowB (a : Fin S.card) : Bool := S.relBool (rowSym q) ![a]
/-- `rowLt(a, b)` in a presented structure. -/
def rowLtB (a b : Fin S.card) : Bool := S.relBool (rowLtSym q) ![a, b]
/-- `colLt(a, b)` in a presented structure. -/
def colLtB (a b : Fin S.card) : Bool := S.relBool (colLtSym q) ![a, b]
/-- `cell(a, b)` in a presented structure. -/
def cellB (a b : Fin S.card) : Bool := S.relBool (cellSym q) ![a, b]
/-- `one(a, b)` in a presented structure. -/
def oneB (a b : Fin S.card) : Bool := S.relBool (oneSym q) ![a, b]

/-- The well-formedness condition `WF` on a presented structure, written with its tables. -/
def WFB : Prop :=
  (∀ x y, cellB S x y = true → rowB S x = true ∧ ¬rowB S y = true) ∧
  (∀ x y, rowB S x = true ∧ ¬rowB S y = true → cellB S x y = true) ∧
  (∀ x y, oneB S x y = true → cellB S x y = true) ∧
  (∀ x y, rowLtB S x y = true → rowB S x = true ∧ rowB S y = true) ∧
  (∀ x, ¬rowLtB S x x = true) ∧
  (∀ x y z, rowLtB S x y = true ∧ rowLtB S y z = true → rowLtB S x z = true) ∧
  (∀ x y, rowB S x = true ∧ rowB S y = true →
    rowLtB S x y = true ∨ x = y ∨ rowLtB S y x = true) ∧
  (∀ x y, colLtB S x y = true → ¬rowB S x = true ∧ ¬rowB S y = true) ∧
  (∀ x, ¬colLtB S x x = true) ∧
  (∀ x y z, colLtB S x y = true ∧ colLtB S y z = true → colLtB S x z = true) ∧
  (∀ x y, ¬rowB S x = true ∧ ¬rowB S y = true →
    colLtB S x y = true ∨ x = y ∨ colLtB S y x = true) ∧
  (∀ x, ¬rowB S x = true → ∃ y, rowB S y = true)

set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 200000 in
instance : Decidable (WFB S) := by
  unfold WFB
  infer_instance

private theorem wfb_iff : WFB S ↔ WF q (Fin S.card) := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

/-- The number of rows of a presented structure. -/
def nRows : ℕ := (Finset.univ.filter fun a => rowB S a = true).card
/-- The number of columns of a presented structure. -/
def nCols : ℕ := (Finset.univ.filter fun a => ¬rowB S a = true).card
/-- The index of a row: the number of rows before it. -/
def rowPos (a : Fin S.card) : ℕ := pos (fun x y => rowLtB S x y = true) a
/-- The index of a column: the number of columns before it. -/
def colPos (a : Fin S.card) : ℕ := pos (fun x y => colLtB S x y = true) a

/-- The entry of the row of index `i` in the column of index `j`. -/
def decEntry (i j : ℕ) : Bool :=
  decide (∃ a b : Fin S.card, rowB S a = true ∧ rowPos S a = i ∧ ¬rowB S b = true ∧
    colPos S b = j ∧ oneB S a b = true)

/-- The matrix read off a presented structure: its rows in the order `rowLt`, each row listing
its entries in the order `colLt` of the columns. -/
def decodeMat : Problem.Instance :=
  (List.range (nRows S)).map fun i => (List.range (nCols S)).map fun j => decEntry S i j

/-- The decoder: the matrix read off a well-formed presented structure, `none` on the others. -/
def decode : Option Problem.Instance :=
  if WFB S then some (decodeMat S) else none

end Decoder

/-! ### Correctness of the decoding -/

section DecoderProofs

variable {q : Problem.Param} (S : FinPresentation (L q)) (hW : WF q (Fin S.card))
include hW

/-- The rows of a well-formed presented structure, numbered along `rowLt`. -/
private noncomputable def rowEquiv : {a // rowB S a = true} ≃ Fin (nRows S) :=
  @posEquiv _ _ (fun a => rowB S a = true) (fun _ => inferInstance)
    (fun x y => rowLtB S x y = true) (fun _ _ => inferInstance)
    hW.rowLt_typed hW.rowLt_irrefl hW.rowLt_trans hW.rowLt_total

/-- The columns of a well-formed presented structure, numbered along `colLt`. -/
private noncomputable def colEquiv : {a // ¬rowB S a = true} ≃ Fin (nCols S) :=
  @posEquiv _ _ (fun a => ¬rowB S a = true) (fun _ => inferInstance)
    (fun x y => colLtB S x y = true) (fun _ _ => inferInstance)
    hW.colLt_typed hW.colLt_irrefl hW.colLt_trans hW.colLt_total

/-- The layout of a well-formed presented structure as a matrix. -/
private noncomputable def layout : Fin (nRows S) ⊕ Fin (nCols S) ≃ Fin S.card :=
  (Equiv.sumCongr (rowEquiv S hW).symm (colEquiv S hW).symm).trans
    (Equiv.sumCompl fun a => rowB S a = true)

private theorem layout_inl (i : Fin (nRows S)) :
    layout S hW (.inl i) = ((rowEquiv S hW).symm i).1 := rfl

private theorem layout_inr (j : Fin (nCols S)) :
    layout S hW (.inr j) = ((colEquiv S hW).symm j).1 := rfl

private theorem rowPos_layout (i : Fin (nRows S)) : rowPos S (layout S hW (.inl i)) = i :=
  pos_posEquiv_symm (P := fun a => rowB S a = true) (R := fun x y => rowLtB S x y = true)
    hW.rowLt_typed hW.rowLt_irrefl hW.rowLt_trans hW.rowLt_total i

private theorem colPos_layout (j : Fin (nCols S)) : colPos S (layout S hW (.inr j)) = j :=
  pos_posEquiv_symm (P := fun a => ¬rowB S a = true) (R := fun x y => colLtB S x y = true)
    hW.colLt_typed hW.colLt_irrefl hW.colLt_trans hW.colLt_total j

private theorem layout_row (x : Fin (nRows S) ⊕ Fin (nCols S)) :
    IsRow q (layout S hW x) ↔ x.isLeft = true := by
  cases x with
  | inl i => exact iff_of_true ((rowEquiv S hW).symm i).2 rfl
  | inr j => exact iff_of_false ((colEquiv S hW).symm j).2 (by simp)

private theorem layout_rowLt (i i' : Fin (nRows S)) :
    RowLt q (layout S hW (.inl i)) (layout S hW (.inl i')) ↔ i < i' := by
  rw [Fin.lt_def, ← rowPos_layout S hW i, ← rowPos_layout S hW i']
  exact lt_iff_pos (P := fun a => rowB S a = true) (R := fun x y => rowLtB S x y = true)
    hW.rowLt_irrefl hW.rowLt_trans hW.rowLt_total ((rowEquiv S hW).symm i).2
    ((rowEquiv S hW).symm i').2

private theorem layout_colLt (j j' : Fin (nCols S)) :
    ColLt q (layout S hW (.inr j)) (layout S hW (.inr j')) ↔ j < j' := by
  rw [Fin.lt_def, ← colPos_layout S hW j, ← colPos_layout S hW j']
  exact lt_iff_pos (P := fun a => ¬rowB S a = true) (R := fun x y => colLtB S x y = true)
    hW.colLt_irrefl hW.colLt_trans hW.colLt_total ((colEquiv S hW).symm j).2
    ((colEquiv S hW).symm j').2

omit hW in
private theorem entry_decodeMat {i j : ℕ} (hi : i < nRows S) (hj : j < nCols S) :
    entry (decodeMat S) i j = decEntry S i j := by
  unfold entry
  have h1 : (rows (decodeMat S)).getD i [] =
      (List.range (nCols S)).map fun j => decEntry S i j := by
    rw [List.getD_eq_getElem _ _ (by simp [rows, decodeMat, hi])]
    simp [rows, decodeMat]
  rw [h1, List.getD_eq_getElem _ _ (by simp [hj])]
  simp

private theorem layout_one (i : Fin (nRows S)) (j : Fin (nCols S)) :
    One q (layout S hW (.inl i)) (layout S hW (.inr j)) ↔ entry (decodeMat S) i j = true := by
  rw [entry_decodeMat S i.2 j.2, decEntry, decide_eq_true_iff]
  constructor
  · intro h
    exact ⟨_, _, ((rowEquiv S hW).symm i).2, rowPos_layout S hW i, ((colEquiv S hW).symm j).2,
      colPos_layout S hW j, h⟩
  · rintro ⟨a, b, ha, hpa, hb, hpb, h⟩
    have hra : a = layout S hW (.inl i) :=
      pos_inj (P := fun a => rowB S a = true) (R := fun x y => rowLtB S x y = true)
        hW.rowLt_irrefl hW.rowLt_trans hW.rowLt_total ha ((rowEquiv S hW).symm i).2
        (hpa.trans (rowPos_layout S hW i).symm)
    have hcb : b = layout S hW (.inr j) :=
      pos_inj (P := fun a => ¬rowB S a = true) (R := fun x y => colLtB S x y = true)
        hW.colLt_irrefl hW.colLt_trans hW.colLt_total hb ((colEquiv S hW).symm j).2
        (hpb.trans (colPos_layout S hW j).symm)
    rw [← hra, ← hcb]
    exact h

private theorem nCols_eq_zero (h : nRows S = 0) : nCols S = 0 := by
  unfold nCols
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro a _ ha
  obtain ⟨b, hb⟩ := hW.row_of_col a ha
  have : b ∈ Finset.univ.filter fun a => rowB S a = true :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
  unfold nRows at h
  rw [Finset.card_eq_zero] at h
  rw [h] at this
  simp at this

private theorem numCols_decodeMat : Problem.numCols (decodeMat S) = nCols S := by
  unfold Problem.numCols
  change ((rows (decodeMat S)).headD []).length = _
  rcases Nat.eq_zero_or_pos (nRows S) with h | h
  · rw [nCols_eq_zero S hW h]
    simp [rows, decodeMat, h]
  · obtain ⟨n', hn'⟩ := Nat.exists_eq_add_of_lt h
    simp [rows, decodeMat, hn', List.range_succ_eq_map]

private theorem wellFormed_decodeMat : Problem.WellFormed (decodeMat S) = true := by
  show (rows (decodeMat S)).all (fun row => row.length == Problem.numCols (decodeMat S)) = true
  rw [List.all_eq_true, numCols_decodeMat S hW]
  intro r hr
  simp only [rows, decodeMat, List.mem_map, List.mem_range] at hr
  obtain ⟨i, -, rfl⟩ := hr
  simp

private theorem count_decodeMat :
    countFin q (A := Fin S.card) = Problem.count q (decodeMat S) :=
  countFin_eq_count (decodeMat S) (wellFormed_decodeMat S hW) (by simp [rows, decodeMat])
    (numCols_decodeMat S hW) (layout S hW) (layout_row S hW) (layout_one S hW)
    (layout_colLt S hW) (layout_rowLt S hW)

end DecoderProofs

/-- The well-formed structures, as a decision problem: the models of `wfSentence`. -/
noncomputable def wellFormed (q : Problem.Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

/-- **The decoding**: a well-formed presented structure is read back as the matrix whose rows,
in the order `rowLt`, list their entries in the order `colLt` of the columns; it has the count
of the structure. -/
def decoding (q : Problem.Param) :
    CountDecoding (L q) (wellFormed q) (Problem.count q) (problem q) where
  dec := decode
  sound := fun S M hM => by
    unfold decode at hM
    split at hM
    · next h =>
      have hW := (wfb_iff S).mp h
      obtain rfl := Option.some.inj hM
      change _ = countOf q (Fin S.card)
      unfold countOf
      rw [dite_eq_left (Finite.of_fintype _)]
      rw [show Fintype.ofFinite (Fin S.card) = Fin.fintype S.card from Subsingleton.elim _ _]
      exact (count_decodeMat S hW).symm
    · exact absurd hM (by simp)
  total := fun S _ hW => by
    have h : WFB S := (wfb_iff S).mpr ((realize_wfSentence q (Fin S.card)).mp hW)
    unfold decode
    rw [ite_eq_left h]
    rfl

end Spec

/-- **Theorem 16** (Standke, Tziavelis, Gatterbauer, Kimelfeld): for each of the ranking
functions `r^asc_Max`, `r^dsc_Max`, `r_Sum`, `r_Lex` and the maximum displacement `e_md`, the
problem `EXP⟨r, e_md⟩` on 0/1 matrices with the uniform distribution on `{0,1}^m`, restricted
to well-formed structures, is `#P`-hard under one-call reductions. -/
def MainStatement : Prop :=
  ∀ q, DescriptiveComplexity.SharpP.OneCallHard ((Spec.problem q).restrict (Spec.wfSentence q))
