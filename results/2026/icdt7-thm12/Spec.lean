import Problem
import DescriptiveComplexity.Counting.Encoding
import DescriptiveComplexity.Counting.Restrict
import DescriptiveComplexity.Counting.Class
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Vocabulary

/-!
# `EXP⟨r, e^k_top⟩` on finite structures

The problems of `Problem.lean` (Theorem 12 of Standke, Tziavelis, Gatterbauer, Kimelfeld,
*The Importance of Parameters in Ranking Functions*), stated over finite relational
structures with the `DescriptiveComplexity` library.

An instance is a structure with three sorts of elements, marked by unary relations:
the columns of the matrix (`col`), its rows (`row`), and the elements of a marked set whose
size is the number `k` (`kmark`). The entries equal to `1` are the pairs of the binary
relation `one(row, column)`; the rows are ordered by the strict linear order `rowLt` (the
tie-breaking order, that is, the row numbering) and the columns by the strict linear order
`colLt` (the order of the columns, read by `r_Lex`); the row `i` of the effect is the unique
element marked by `sel`.

The counting problem `problem q` counts the subsets `U` of the columns (a subset is a weight
vector `u ∈ {0, 1}^m`, the columns of `U` having weight `1`) such that the selected row is at
position at most `|kmark|` in the ranking of the rows of `M ∘ u` by the ranking function `q`.
-/

namespace FirstOrder.Language

/-- The vocabulary of a `{0, 1}` matrix with a selected row and a number `k` in unary. -/
fo_language rankMatrix with rm where
  /-- `col(a)`: `a` is a column. -/
  col : 1
  /-- `row(a)`: `a` is a row. -/
  row : 1
  /-- `kmark(a)`: `a` is one of the `k` marked elements, the unary writing of `k`. -/
  kmark : 1
  /-- `sel(a)`: `a` is the row `i` of the effect. -/
  sel : 1
  /-- `one(r, c)`: the entry of row `r` in column `c` is `1`. -/
  one : 2
  /-- `rowLt(r, r')`: row `r` comes before row `r'` in the row numbering. -/
  rowLt : 2
  /-- `colLt(c, c')`: column `c` comes before column `c'`. -/
  colLt : 2

end FirstOrder.Language

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

/-- The vocabulary of the problem: the same for the four ranking functions. -/
abbrev L (_q : Problem.Param) : Language := Language.rankMatrix

instance (q : Problem.Param) : (L q).IsRelational := fun _ => (inferInstance : IsEmpty Empty)

/-! ### Reading a structure -/

section Read

variable {A : Type} [Language.rankMatrix.Structure A]

/-- `a` is a column. -/
def IsCol (a : A) : Prop := RelMap rmCol ![a]
/-- `a` is a row. -/
def IsRow (a : A) : Prop := RelMap rmRow ![a]
/-- `a` is a marked element (the unary writing of `k`). -/
def IsK (a : A) : Prop := RelMap rmKmark ![a]
/-- `a` is the selected row. -/
def IsSel (a : A) : Prop := RelMap rmSel ![a]
/-- The entry of row `r` in column `c` is `1`. -/
def One (r c : A) : Prop := RelMap rmOne ![r, c]
/-- Row `r` comes before row `r'` in the row numbering. -/
def RowLt (r r' : A) : Prop := RelMap rmRowLt ![r, r']
/-- Column `c` comes before column `c'`. -/
def ColLt (c c' : A) : Prop := RelMap rmColLt ![c, c']

/-- The entry of row `r` in column `c` of the weighted matrix `M ∘ u` is `1`, where the
columns of weight `1` are those of `U`. -/
def WOne (U : Set A) (r c : A) : Prop := One r c ∧ c ∈ U

/-- Row `r` of the weighted matrix has an entry `1`: its maximum is `1` (otherwise it is `0`,
or the maximum of an empty row when there is no column). -/
def HasOne (U : Set A) (r : A) : Prop := ∃ c, IsCol c ∧ WOne U r c

/-- The sum of row `r` of the weighted matrix: its number of entries `1`. -/
noncomputable def rowSumN (U : Set A) (r : A) : ℕ := Nat.card {c : A // IsCol c ∧ WOne U r c}

/-- Row `r` of the weighted matrix is lexicographically smaller than row `r'`: at the first
column where they differ, `r` has `0` and `r'` has `1`. -/
def LexLtS (U : Set A) (r r' : A) : Prop :=
  ∃ c, IsCol c ∧ (∀ c', IsCol c' → ColLt c' c → (WOne U r c' ↔ WOne U r' c')) ∧
    ¬WOne U r c ∧ WOne U r' c

/-- Rows `r` and `r'` of the weighted matrix are equal. -/
def SameRow (U : Set A) (r r' : A) : Prop := ∀ c, IsCol c → (WOne U r c ↔ WOne U r' c)

/-- `Prec q U b a`: in the ranking of the rows of the weighted matrix by the ranking function
`q`, row `b` comes before row `a`; ties are broken by the row order. -/
def Prec : Problem.Param → Set A → A → A → Prop
  | .maxAsc, U, b, a => (¬HasOne U b ∧ HasOne U a) ∨ ((HasOne U b ↔ HasOne U a) ∧ RowLt b a)
  | .maxDsc, U, b, a => (HasOne U b ∧ ¬HasOne U a) ∨ ((HasOne U b ↔ HasOne U a) ∧ RowLt b a)
  | .sum, U, b, a => rowSumN U b < rowSumN U a ∨ (rowSumN U b = rowSumN U a ∧ RowLt b a)
  | .lex, U, b, a => LexLtS U b a ∨ (SameRow U b a ∧ RowLt b a)

/-- The position of row `a` in the ranking: one plus the number of rows before it. -/
noncomputable def pos (q : Problem.Param) (U : Set A) (a : A) : ℕ :=
  Nat.card {b : A // IsRow b ∧ Prec q U b a} + 1

/-- The weight vector `U` puts the selected row at position at most `k`, `k` being the number
of marked elements. -/
def Good (q : Problem.Param) (U : Set A) : Prop :=
  ∃ s, IsSel s ∧ pos q U s ≤ Nat.card {x : A // IsK x}

/-- The count: the number of sets of columns `U` (weight vectors `u ∈ {0, 1}^m`) that put the
selected row at position at most `k`. -/
noncomputable def countOn (q : Problem.Param) (A : Type) [Language.rankMatrix.Structure A] : ℕ :=
  Nat.card {U : Set A // (∀ c ∈ U, IsCol c) ∧ Good q U}

end Read

/-! ### Invariance under isomorphism -/

section Iso

variable {A B : Type} [Language.rankMatrix.Structure A] [Language.rankMatrix.Structure B]
  (e : A ≃[Language.rankMatrix] B)

private theorem comp1 (a : A) : (e ∘ ![a]) = ![e a] := by
  ext i; fin_cases i; rfl

private theorem comp2 (a b : A) : (e ∘ ![a, b]) = ![e a, e b] := by
  ext i; fin_cases i <;> rfl

private theorem rel1 (R : Language.rankMatrix.Relations 1) (a : A) :
    RelMap R ![e a] ↔ RelMap R ![a] := by
  rw [← comp1 e a]; exact e.map_rel R _

private theorem rel2 (R : Language.rankMatrix.Relations 2) (a b : A) :
    RelMap R ![e a, e b] ↔ RelMap R ![a, b] := by
  rw [← comp2 e a b]; exact e.map_rel R _

private theorem wOne_e (U : Set B) (r c : A) :
    WOne U (e r) (e c) ↔ WOne (e ⁻¹' U) r c := by
  simp only [WOne, One, rel2 e, Set.mem_preimage]

private theorem exists_e {p : B → Prop} : (∃ b, p b) ↔ ∃ a, p (e a) :=
  ⟨fun ⟨b, h⟩ => ⟨e.symm b, by simpa using h⟩, fun ⟨a, h⟩ => ⟨e a, h⟩⟩

private theorem forall_e {p : B → Prop} : (∀ b, p b) ↔ ∀ a, p (e a) :=
  ⟨fun h a => h (e a), fun h b => by simpa using h (e.symm b)⟩

private theorem card_e {p : B → Prop} {p' : A → Prop} (h : ∀ a, p (e a) ↔ p' a) :
    Nat.card {b // p b} = Nat.card {a // p' a} :=
  Nat.card_congr (e.toEquiv.subtypeEquiv (fun a => (h a).symm)).symm

private theorem hasOne_e (U : Set B) (r : A) : HasOne U (e r) ↔ HasOne (e ⁻¹' U) r := by
  simp only [HasOne, IsCol]
  rw [exists_e e]
  simp only [rel1 e, wOne_e e]

private theorem rowSumN_e (U : Set B) (r : A) : rowSumN U (e r) = rowSumN (e ⁻¹' U) r := by
  unfold rowSumN
  exact card_e e (fun c => by simp only [IsCol, rel1 e, wOne_e e])

private theorem lexLtS_e (U : Set B) (r r' : A) :
    LexLtS U (e r) (e r') ↔ LexLtS (e ⁻¹' U) r r' := by
  simp only [LexLtS, IsCol, ColLt]
  rw [exists_e e]
  simp only [rel1 e, wOne_e e]
  refine exists_congr fun c => and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  rw [forall_e e]
  simp only [rel1 e, rel2 e, wOne_e e]

private theorem sameRow_e (U : Set B) (r r' : A) :
    SameRow U (e r) (e r') ↔ SameRow (e ⁻¹' U) r r' := by
  simp only [SameRow, IsCol]
  rw [forall_e e]
  simp only [rel1 e, wOne_e e]

private theorem prec_e (q : Problem.Param) (U : Set B) (b a : A) :
    Prec q U (e b) (e a) ↔ Prec q (e ⁻¹' U) b a := by
  cases q <;>
    simp only [Prec, hasOne_e e, rowSumN_e e, lexLtS_e e, sameRow_e e, RowLt, rel2 e]

private theorem pos_e (q : Problem.Param) (U : Set B) (a : A) :
    pos q U (e a) = pos q (e ⁻¹' U) a := by
  unfold pos
  rw [card_e e (p := fun b => IsRow b ∧ Prec q U b (e a))
    (p' := fun b => IsRow b ∧ Prec q (e ⁻¹' U) b a)
    (fun b => by simp only [prec_e e, IsRow, rel1 e])]

private theorem good_e (q : Problem.Param) (U : Set B) : Good q U ↔ Good q (e ⁻¹' U) := by
  unfold Good
  rw [exists_e e, card_e e (p' := IsK) (fun a => by simp only [IsK, rel1 e])]
  simp only [IsSel, rel1 e, pos_e e]

/-- Sets of elements, along an isomorphism: the preimage. -/
private def setEquiv : Set B ≃ Set A where
  toFun U := e ⁻¹' U
  invFun V := e.symm ⁻¹' V
  left_inv U := by ext b; simp
  right_inv V := by ext a; simp

theorem countOn_iso (q : Problem.Param) (e : A ≃[Language.rankMatrix] B) :
    countOn q A = countOn q B := by
  unfold countOn
  refine Nat.card_congr (Equiv.subtypeEquiv (setEquiv e) fun V => ?_).symm
  change _ ↔ (∀ c ∈ e ⁻¹' V, IsCol c) ∧ Good q (e ⁻¹' V)
  rw [← good_e e]
  refine and_congr ⟨fun h c hc => ?_, fun h b hb => ?_⟩ Iff.rfl
  · have := h (e c) hc
    simpa only [IsCol, rel1 e] using this
  · have := h (e.symm b) (by simpa using hb)
    have h2 := (rel1 e rmCol (e.symm b)).mpr this
    simpa only [IsCol, Language.Equiv.apply_symm_apply] using h2

end Iso

/-- **The counting problem** for the ranking function `q`: the number of weight vectors
`u ∈ {0, 1}^m` (sets of columns) such that the selected row is at position at most `k` in the
ranking of the weighted matrix by `q`, `k` being the number of marked elements. -/
noncomputable def problem (q : Problem.Param) : CountingProblem (L q) where
  Count := fun A _ => countOn q A
  iso_invariant := fun e => countOn_iso q e

/-! ### Concrete structures -/

/-- The data of a concrete structure: `m` columns, `n` rows with their entries, `kk` marked
elements, `junk` elements of no sort, and the index (from `0`) of the selected row. -/
structure Data where
  /-- The number of columns. -/
  m : ℕ
  /-- The number of rows. -/
  n : ℕ
  /-- The number of marked elements. -/
  kk : ℕ
  /-- The number of elements of no sort. -/
  junk : ℕ
  /-- The entries: `true` is `1`. -/
  ent : Fin n → Fin m → Bool
  /-- The index of the selected row, counted from `0`. -/
  sel : ℕ

namespace Data

/-- The universe: columns, then rows, then marked elements, then elements of no sort. -/
abbrev Univ (D : Data) : Type := Fin D.m ⊕ Fin D.n ⊕ Fin D.kk ⊕ Fin D.junk

/-- The column `j`. -/
def colE {D : Data} (j : Fin D.m) : D.Univ := Sum.inl j
/-- The row `a`. -/
def rowE {D : Data} (a : Fin D.n) : D.Univ := Sum.inr (Sum.inl a)
/-- The marked element `t`. -/
def kE {D : Data} (t : Fin D.kk) : D.Univ := Sum.inr (Sum.inr (Sum.inl t))
/-- The element `z` of no sort. -/
def junkE {D : Data} (z : Fin D.junk) : D.Univ := Sum.inr (Sum.inr (Sum.inr z))

/-- The relations, as computations. -/
def relBool (D : Data) : ∀ {k}, Language.rankMatrix.Relations k → (Fin k → D.Univ) → Bool
  | _, .col, x => match x 0 with
    | Sum.inl _ => true
    | _ => false
  | _, .row, x => match x 0 with
    | Sum.inr (Sum.inl _) => true
    | _ => false
  | _, .kmark, x => match x 0 with
    | Sum.inr (Sum.inr (Sum.inl _)) => true
    | _ => false
  | _, .sel, x => match x 0 with
    | Sum.inr (Sum.inl a) => decide (a.val = D.sel)
    | _ => false
  | _, .one, x => match x 0, x 1 with
    | Sum.inr (Sum.inl a), Sum.inl j => D.ent a j
    | _, _ => false
  | _, .rowLt, x => match x 0, x 1 with
    | Sum.inr (Sum.inl a), Sum.inr (Sum.inl b) => decide (a < b)
    | _, _ => false
  | _, .colLt, x => match x 0, x 1 with
    | Sum.inl i, Sum.inl j => decide (i < j)
    | _, _ => false

/-- The structure on the universe. -/
instance str (D : Data) : Language.rankMatrix.Structure D.Univ where
  funMap f := isEmptyElim f
  RelMap R x := D.relBool R x = true

/-- The matrix, with rational entries `0` and `1`. -/
def matrix (D : Data) : Fin D.n → Fin D.m → ℚ := fun a j => if D.ent a j then 1 else 0

variable {D : Data}

theorem relMap_iff' {k} (R : Language.rankMatrix.Relations k) (x : Fin k → D.Univ) :
    RelMap R x ↔ D.relBool R x = true := Iff.rfl

/-- The set of columns of weight `1` under the weight vector `u`. -/
def setOf (u : Fin D.m → Bool) : Set D.Univ := {x | ∃ j, x = colE j ∧ u j = true}

/-- The entry of row `b` in column `j` of the weighted matrix is `1`. -/
def P (u : Fin D.m → Bool) (b : Fin D.n) (j : Fin D.m) : Prop := D.ent b j = true ∧ u j = true

instance (u : Fin D.m → Bool) (b : Fin D.n) : DecidablePred (P u b) := fun _ => by
  unfold P; infer_instance

private theorem colE_inj {j j' : Fin D.m} : (colE j : D.Univ) = colE j' ↔ j = j' :=
  ⟨fun h => Sum.inl_injective h, fun h => h ▸ rfl⟩

private theorem mem_setOf (u : Fin D.m → Bool) (x : D.Univ) :
    x ∈ setOf u ↔ ∃ j, x = colE j ∧ u j = true := Iff.rfl

private theorem colE_mem_setOf (u : Fin D.m → Bool) (j : Fin D.m) :
    (colE j : D.Univ) ∈ setOf u ↔ u j = true := by
  rw [mem_setOf]
  exact ⟨fun ⟨j', h, hu⟩ => colE_inj.mp h ▸ hu, fun h => ⟨j, rfl, h⟩⟩

private theorem wOne_row_col (u : Fin D.m → Bool) (b : Fin D.n) (j : Fin D.m) :
    WOne (setOf u) (rowE b : D.Univ) (colE j) ↔ P u b j := by
  rw [WOne, colE_mem_setOf]
  simp [One, relMap_iff', relBool, colE, rowE, P]

private theorem exists_col {p : D.Univ → Prop} : (∃ c, IsCol c ∧ p c) ↔ ∃ j, p (colE j) := by
  constructor
  · rintro ⟨c, hc, h⟩
    rcases c with j | a | t | z
    · exact ⟨j, h⟩
    all_goals simp [IsCol, relMap_iff', relBool] at hc
  · rintro ⟨j, h⟩
    exact ⟨colE j, by simp [IsCol, relMap_iff', relBool, colE], h⟩

private theorem forall_col {p : D.Univ → Prop} : (∀ c, IsCol c → p c) ↔ ∀ j, p (colE j) := by
  constructor
  · intro h j
    exact h (colE j) (by simp [IsCol, relMap_iff', relBool, colE])
  · intro h c hc
    rcases c with j | a | t | z
    · exact h j
    all_goals simp [IsCol, relMap_iff', relBool] at hc

open Classical in
private theorem card_col (p : D.Univ → Prop) :
    Nat.card {c : D.Univ // IsCol c ∧ p c} = (Finset.univ.filter fun j => p (colE j)).card := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine (Nat.card_congr (Equiv.ofBijective
    (fun j : {j // p (colE j)} => (⟨colE j.1, by simp [IsCol, relMap_iff', relBool, colE], j.2⟩ :
      {c : D.Univ // IsCol c ∧ p c})) ⟨fun j j' h => ?_, fun c => ?_⟩)).symm
  · exact Subtype.ext (colE_inj.mp (congrArg Subtype.val h))
  · obtain ⟨c, hc, h⟩ := c
    rcases c with j | a | t | z
    · exact ⟨⟨j, h⟩, rfl⟩
    all_goals simp [IsCol, relMap_iff', relBool] at hc

open Classical in
private theorem card_row (p : D.Univ → Prop) :
    Nat.card {c : D.Univ // IsRow c ∧ p c} = (Finset.univ.filter fun a => p (rowE a)).card := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine (Nat.card_congr (Equiv.ofBijective
    (fun a : {a // p (rowE a)} => (⟨rowE a.1, by simp [IsRow, relMap_iff', relBool, rowE], a.2⟩ :
      {c : D.Univ // IsRow c ∧ p c})) ⟨fun a a' h => ?_, fun c => ?_⟩)).symm
  · exact Subtype.ext (Sum.inl_injective (Sum.inr_injective (congrArg Subtype.val h)))
  · obtain ⟨c, hc, h⟩ := c
    rcases c with j | a | t | z
    · simp [IsRow, relMap_iff', relBool] at hc
    · exact ⟨⟨a, h⟩, rfl⟩
    all_goals simp [IsRow, relMap_iff', relBool] at hc

private theorem card_k : Nat.card {x : D.Univ // IsK x} = D.kk := by
  rw [← Fintype.card_fin D.kk, ← Nat.card_eq_fintype_card]
  refine (Nat.card_congr (Equiv.ofBijective
    (fun t : Fin D.kk => (⟨kE t, by simp [IsK, relMap_iff', relBool, kE]⟩ :
      {x : D.Univ // IsK x})) ⟨fun t t' h => ?_, fun c => ?_⟩)).symm
  · exact Sum.inl_injective (Sum.inr_injective (Sum.inr_injective (congrArg Subtype.val h)))
  · obtain ⟨c, hc⟩ := c
    rcases c with j | a | t | z
    · simp [IsK, relMap_iff', relBool] at hc
    · simp [IsK, relMap_iff', relBool] at hc
    · exact ⟨t, rfl⟩
    · simp [IsK, relMap_iff', relBool] at hc

private theorem hasOne_set (u : Fin D.m → Bool) (b : Fin D.n) :
    HasOne (setOf u) (rowE b : D.Univ) ↔ ∃ j, P u b j := by
  rw [HasOne, exists_col]
  simp only [wOne_row_col]

open Classical in
private theorem rowSumN_set (u : Fin D.m → Bool) (b : Fin D.n) :
    rowSumN (setOf u) (rowE b : D.Univ) = (Finset.univ.filter (P u b)).card := by
  rw [rowSumN, card_col]
  simp only [wOne_row_col]

private theorem colLt_colE (j' j : Fin D.m) : ColLt (colE j' : D.Univ) (colE j) ↔ j' < j := by
  simp [ColLt, relMap_iff', relBool, colE]

private theorem lexLtS_set (u : Fin D.m → Bool) (b a : Fin D.n) :
    LexLtS (setOf u) (rowE b : D.Univ) (rowE a) ↔
      ∃ j, (∀ j', j' < j → (P u b j' ↔ P u a j')) ∧ ¬P u b j ∧ P u a j := by
  rw [LexLtS, exists_col]
  refine exists_congr fun j => ?_
  rw [forall_col]
  simp only [wOne_row_col, colLt_colE]

private theorem sameRow_set (u : Fin D.m → Bool) (b a : Fin D.n) :
    SameRow (setOf u) (rowE b : D.Univ) (rowE a) ↔ ∀ j, (P u b j ↔ P u a j) := by
  rw [SameRow, forall_col]
  simp only [wOne_row_col]

private theorem rowLt_rowE (b a : Fin D.n) : RowLt (rowE b : D.Univ) (rowE a) ↔ b < a := by
  simp [RowLt, relMap_iff', relBool, rowE]

/-! The rational side. -/

private theorem weighted_eq (u : Fin D.m → Bool) (b : Fin D.n) :
    Problem.weighted D.matrix (Problem.weightVec u) b = fun j => if P u b j then 1 else 0 := by
  funext j
  simp only [Problem.weighted, matrix, Problem.weightVec, P]
  by_cases h1 : D.ent b j = true <;> by_cases h2 : u j = true <;> simp [h1, h2]

private theorem ind_eq_ind (p p' : Prop) [Decidable p] [Decidable p'] :
    ((if p then 1 else 0 : ℚ) = if p' then 1 else 0) ↔ (p ↔ p') := by
  by_cases h : p <;> by_cases h' : p' <;> simp [h, h']

private theorem ind_lt_ind (p p' : Prop) [Decidable p] [Decidable p'] :
    ((if p then 1 else 0 : ℚ) < if p' then 1 else 0) ↔ (¬p ∧ p') := by
  by_cases h : p <;> by_cases h' : p' <;> simp [h, h']

private theorem rowMax_ind {m : ℕ} (Q : Fin m → Prop) [DecidablePred Q] :
    Problem.rowMax (fun j => if Q j then (1 : ℚ) else 0) =
      if (∃ j, Q j) then ((1 : ℚ) : WithBot ℚ) else if m = 0 then ⊥ else ((0 : ℚ) : WithBot ℚ) := by
  unfold Problem.rowMax
  by_cases h : ∃ j, Q j
  · simp only [h, ite_true]
    obtain ⟨j, hj⟩ := h
    refine le_antisymm (Finset.sup_le fun j' _ => ?_) ?_
    · by_cases hq : Q j' <;> simp [hq]
    · have := Finset.le_sup (f := fun j => (((if Q j then (1 : ℚ) else 0) : ℚ) : WithBot ℚ))
        (Finset.mem_univ j)
      simpa [hj] using this
  · simp only [h, ite_false]
    push Not at h
    have hf : (fun j => (((if Q j then (1 : ℚ) else 0) : ℚ) : WithBot ℚ)) =
        fun _ => ((0 : ℚ) : WithBot ℚ) := by
      funext j; simp [h j]
    rw [hf]
    by_cases hm : m = 0
    · subst hm
      simp
    · simp only [hm, ite_false]
      have : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
      exact Finset.sup_const this _

private theorem rowMax_cmp {m : ℕ} (Q Q' : Fin m → Prop) [DecidablePred Q] [DecidablePred Q'] :
    (Problem.rowMax (fun j => if Q j then (1 : ℚ) else 0) <
        Problem.rowMax (fun j => if Q' j then (1 : ℚ) else 0) ↔ ¬(∃ j, Q j) ∧ ∃ j, Q' j) ∧
    (Problem.rowMax (fun j => if Q j then (1 : ℚ) else 0) =
        Problem.rowMax (fun j => if Q' j then (1 : ℚ) else 0) ↔ ((∃ j, Q j) ↔ ∃ j, Q' j)) := by
  rw [rowMax_ind, rowMax_ind]
  by_cases hm : m = 0
  · subst hm
    simp
  · by_cases h : ∃ j, Q j <;> by_cases h' : ∃ j, Q' j <;> simp [h, h', hm]

private theorem rowSum_ind {m : ℕ} (Q : Fin m → Prop) [DecidablePred Q] :
    Problem.rowSum (fun j => if Q j then (1 : ℚ) else 0) = ((Finset.univ.filter Q).card : ℚ) := by
  unfold Problem.rowSum
  rw [Finset.sum_boole]

private theorem prec_set (q : Problem.Param) (u : Fin D.m → Bool) (b a : Fin D.n) :
    Prec q (setOf u) (rowE b : D.Univ) (rowE a) ↔
      Problem.precedes q (Problem.weighted D.matrix (Problem.weightVec u)) b a := by
  cases q
  · simp only [Prec, Problem.precedes, hasOne_set, rowLt_rowE, weighted_eq,
      (rowMax_cmp (P u b) (P u a)).1, (rowMax_cmp (P u b) (P u a)).2]
  · simp only [Prec, Problem.precedes, hasOne_set, rowLt_rowE, weighted_eq, gt_iff_lt,
      (rowMax_cmp (P u a) (P u b)).1, (rowMax_cmp (P u b) (P u a)).2]
    tauto
  · classical
    simp only [Prec, Problem.precedes, rowSumN_set, rowLt_rowE, weighted_eq, rowSum_ind,
      Nat.cast_lt, Nat.cast_inj]
  · simp only [Prec, Problem.precedes, lexLtS_set, sameRow_set, rowLt_rowE, weighted_eq,
      Problem.lexLt, ind_eq_ind, ind_lt_ind, funext_iff]

private theorem pos_set (q : Problem.Param) (u : Fin D.m → Bool) (a : Fin D.n) :
    pos q (setOf u) (rowE a : D.Univ) =
      Problem.rankPos q (Problem.weighted D.matrix (Problem.weightVec u)) a := by
  classical
  rw [pos, card_row, Problem.rankPos]
  congr 2
  exact Finset.filter_congr fun b _ => prec_set q u b a

private theorem isSel_iff (hs : D.sel < D.n) (x : D.Univ) :
    IsSel x ↔ x = rowE ⟨D.sel, hs⟩ := by
  rcases x with j | a | t | z
  · simp [IsSel, relMap_iff', relBool, rowE]
  · simp [IsSel, relMap_iff', relBool, rowE, Fin.ext_iff]
  · simp [IsSel, relMap_iff', relBool, rowE]
  · simp [IsSel, relMap_iff', relBool, rowE]

private theorem good_set (q : Problem.Param) (hs : D.sel < D.n) (u : Fin D.m → Bool) :
    Good q (setOf u : Set D.Univ) ↔
      Problem.rankPos q (Problem.weighted D.matrix (Problem.weightVec u)) ⟨D.sel, hs⟩ ≤ D.kk := by
  rw [Good, card_k]
  constructor
  · rintro ⟨s, hs', h⟩
    rw [isSel_iff hs] at hs'
    subst hs'
    rwa [pos_set] at h
  · intro h
    exact ⟨rowE ⟨D.sel, hs⟩, (isSel_iff hs _).mpr rfl, by rwa [pos_set]⟩

private theorem setOf_isCol (u : Fin D.m → Bool) : ∀ c ∈ (setOf u : Set D.Univ), IsCol c := by
  rintro c ⟨j, rfl, _⟩
  simp [IsCol, relMap_iff', relBool, colE]

open Classical in
private theorem setOf_decide (U : Set D.Univ) (hU : ∀ c ∈ U, IsCol c) :
    setOf (fun j => decide (colE j ∈ U)) = U := by
  ext x
  rw [mem_setOf]
  constructor
  · rintro ⟨j, rfl, h⟩
    simpa using h
  · intro hx
    have hc := hU x hx
    rcases x with j | a | t | z
    · exact ⟨j, rfl, decide_eq_true_iff.mpr hx⟩
    all_goals simp [IsCol, relMap_iff', relBool] at hc

/-- **The count of a concrete structure**: the number of weight vectors `u ∈ {0, 1}^m` that
put the selected row at position at most `kk` in the ranking of `M ∘ u`. -/
theorem countOn_eq (q : Problem.Param) (hs : D.sel < D.n) :
    countOn q D.Univ = (Finset.univ.filter fun u : Fin D.m → Bool =>
      Problem.rankPos q (Problem.weighted D.matrix (Problem.weightVec u)) ⟨D.sel, hs⟩ ≤ D.kk).card := by
  classical
  rw [countOn, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    { toFun := fun U => ⟨fun j => decide (colE j ∈ U.1), ?_⟩
      invFun := fun u => ⟨setOf u.1, setOf_isCol u.1, (good_set q hs u.1).mpr u.2⟩
      left_inv := fun U => Subtype.ext (setOf_decide U.1 U.2.1)
      right_inv := fun u => Subtype.ext (funext fun j => ?_) }
  · rw [← good_set q hs, setOf_decide U.1 U.2.1]
    exact U.2.2
  · simp only
    rw [Bool.eq_iff_iff, decide_eq_true_iff, colE_mem_setOf]


section Constructors

@[simp] theorem isCol_colE (j : Fin D.m) : IsCol (colE j : D.Univ) := by
  simp [IsCol, relMap_iff', relBool, colE]
@[simp] theorem not_isCol_rowE (a : Fin D.n) : ¬IsCol (rowE a : D.Univ) := by
  simp [IsCol, relMap_iff', relBool, rowE]
@[simp] theorem not_isCol_kE (t : Fin D.kk) : ¬IsCol (kE t : D.Univ) := by
  simp [IsCol, relMap_iff', relBool, kE]
@[simp] theorem not_isRow_colE (j : Fin D.m) : ¬IsRow (colE j : D.Univ) := by
  simp [IsRow, relMap_iff', relBool, colE]
@[simp] theorem isRow_rowE (a : Fin D.n) : IsRow (rowE a : D.Univ) := by
  simp [IsRow, relMap_iff', relBool, rowE]
@[simp] theorem not_isRow_kE (t : Fin D.kk) : ¬IsRow (kE t : D.Univ) := by
  simp [IsRow, relMap_iff', relBool, kE]
@[simp] theorem not_isK_colE (j : Fin D.m) : ¬IsK (colE j : D.Univ) := by
  simp [IsK, relMap_iff', relBool, colE]
@[simp] theorem not_isK_rowE (a : Fin D.n) : ¬IsK (rowE a : D.Univ) := by
  simp [IsK, relMap_iff', relBool, rowE]
@[simp] theorem isK_kE (t : Fin D.kk) : IsK (kE t : D.Univ) := by
  simp [IsK, relMap_iff', relBool, kE]
@[simp] theorem not_isSel_colE (j : Fin D.m) : ¬IsSel (colE j : D.Univ) := by
  simp [IsSel, relMap_iff', relBool, colE]
@[simp] theorem isSel_rowE (a : Fin D.n) : IsSel (rowE a : D.Univ) ↔ a.val = D.sel := by
  simp [IsSel, relMap_iff', relBool, rowE]
@[simp] theorem not_isSel_kE (t : Fin D.kk) : ¬IsSel (kE t : D.Univ) := by
  simp [IsSel, relMap_iff', relBool, kE]
@[simp] theorem one_rowE_colE (a : Fin D.n) (j : Fin D.m) :
    One (rowE a : D.Univ) (colE j) ↔ D.ent a j = true := by
  simp [One, relMap_iff', relBool, rowE, colE]
theorem not_one_left {x y : D.Univ} (hx : ¬IsRow x) : ¬One x y := by
  rcases x with j | a | t | z <;> rcases y with j' | a' | t' | z' <;>
    simp [One, IsRow, relMap_iff', relBool] at hx ⊢
theorem not_one_right {x y : D.Univ} (hy : ¬IsCol y) : ¬One x y := by
  rcases x with j | a | t | z <;> rcases y with j' | a' | t' | z' <;>
    simp [One, IsCol, relMap_iff', relBool] at hy ⊢
@[simp] theorem rowLt_rowE_rowE (a b : Fin D.n) : RowLt (rowE a : D.Univ) (rowE b) ↔ a < b := by
  simp [RowLt, relMap_iff', relBool, rowE]
theorem not_rowLt_left {x y : D.Univ} (hx : ¬IsRow x) : ¬RowLt x y := by
  rcases x with j | a | t | z <;> rcases y with j' | a' | t' | z' <;>
    simp [RowLt, IsRow, relMap_iff', relBool] at hx ⊢
theorem not_rowLt_right {x y : D.Univ} (hy : ¬IsRow y) : ¬RowLt x y := by
  rcases x with j | a | t | z <;> rcases y with j' | a' | t' | z' <;>
    simp [RowLt, IsRow, relMap_iff', relBool] at hy ⊢
@[simp] theorem colLt_colE_colE (j j' : Fin D.m) : ColLt (colE j : D.Univ) (colE j') ↔ j < j' := by
  simp [ColLt, relMap_iff', relBool, colE]
theorem not_colLt_left {x y : D.Univ} (hx : ¬IsCol x) : ¬ColLt x y := by
  rcases x with j | a | t | z <;> rcases y with j' | a' | t' | z' <;>
    simp [ColLt, IsCol, relMap_iff', relBool] at hx ⊢
theorem not_colLt_right {x y : D.Univ} (hy : ¬IsCol y) : ¬ColLt x y := by
  rcases x with j | a | t | z <;> rcases y with j' | a' | t' | z' <;>
    simp [ColLt, IsCol, relMap_iff', relBool] at hy ⊢

end Constructors

end Data

/-! ### Well-formedness -/

/-- The well-formedness conditions: every element is of exactly one sort; entries relate a row
to a column; `rowLt` is a strict linear order of the rows and `colLt` one of the columns; and
exactly one element is selected, a row. -/
def WF (A : Type) [Language.rankMatrix.Structure A] : Prop :=
  (∀ x : A, (IsCol x ∧ ¬IsRow x ∧ ¬IsK x) ∨ (¬IsCol x ∧ IsRow x ∧ ¬IsK x) ∨
    (¬IsCol x ∧ ¬IsRow x ∧ IsK x)) ∧
  (∀ x y : A, One x y → IsRow x ∧ IsCol y) ∧
  (∀ x y : A, RowLt x y → IsRow x ∧ IsRow y) ∧
  (∀ x : A, ¬RowLt x x) ∧
  (∀ x y z : A, RowLt x y → RowLt y z → RowLt x z) ∧
  (∀ x y : A, IsRow x → IsRow y → RowLt x y ∨ x = y ∨ RowLt y x) ∧
  (∀ x y : A, ColLt x y → IsCol x ∧ IsCol y) ∧
  (∀ x : A, ¬ColLt x x) ∧
  (∀ x y z : A, ColLt x y → ColLt y z → ColLt x z) ∧
  (∀ x y : A, IsCol x → IsCol y → ColLt x y ∨ x = y ∨ ColLt y x) ∧
  (∃ x : A, IsSel x ∧ IsRow x ∧ ∀ y : A, IsSel y → y = x)

/-- Every element is of exactly one sort. -/
noncomputable def wfSorts : Language.rankMatrix.Sentence :=
  fo% ∀ x, (rmCol(x) ∧ ¬ rmRow(x) ∧ ¬ rmKmark(x)) ∨ (¬ rmCol(x) ∧ rmRow(x) ∧ ¬ rmKmark(x)) ∨
    (¬ rmCol(x) ∧ ¬ rmRow(x) ∧ rmKmark(x))

/-- Entries relate a row to a column. -/
noncomputable def wfOne : Language.rankMatrix.Sentence :=
  fo% ∀ x y, rmOne(x, y) → rmRow(x) ∧ rmCol(y)

/-- `rowLt` relates rows. -/
noncomputable def wfRowDom : Language.rankMatrix.Sentence :=
  fo% ∀ x y, rmRowLt(x, y) → rmRow(x) ∧ rmRow(y)

/-- `rowLt` is irreflexive. -/
noncomputable def wfRowIrrefl : Language.rankMatrix.Sentence :=
  fo% ∀ x, ¬ rmRowLt(x, x)

/-- `rowLt` is transitive. -/
noncomputable def wfRowTrans : Language.rankMatrix.Sentence :=
  fo% ∀ x y z, rmRowLt(x, y) → rmRowLt(y, z) → rmRowLt(x, z)

/-- `rowLt` is total on the rows. -/
noncomputable def wfRowTotal : Language.rankMatrix.Sentence :=
  fo% ∀ x y, rmRow(x) → rmRow(y) → rmRowLt(x, y) ∨ x ≐ y ∨ rmRowLt(y, x)

/-- `colLt` relates columns. -/
noncomputable def wfColDom : Language.rankMatrix.Sentence :=
  fo% ∀ x y, rmColLt(x, y) → rmCol(x) ∧ rmCol(y)

/-- `colLt` is irreflexive. -/
noncomputable def wfColIrrefl : Language.rankMatrix.Sentence :=
  fo% ∀ x, ¬ rmColLt(x, x)

/-- `colLt` is transitive. -/
noncomputable def wfColTrans : Language.rankMatrix.Sentence :=
  fo% ∀ x y z, rmColLt(x, y) → rmColLt(y, z) → rmColLt(x, z)

/-- `colLt` is total on the columns. -/
noncomputable def wfColTotal : Language.rankMatrix.Sentence :=
  fo% ∀ x y, rmCol(x) → rmCol(y) → rmColLt(x, y) ∨ x ≐ y ∨ rmColLt(y, x)

/-- Exactly one element is selected, and it is a row. -/
noncomputable def wfSel : Language.rankMatrix.Sentence :=
  fo% ∃ x, rmSel(x) ∧ rmRow(x) ∧ ∀ y, rmSel(y) → y ≐ x

/-- **The well-formedness sentence**, the same for the four ranking functions. -/
noncomputable def wfSentence (_q : Problem.Param) : (L _q).Sentence :=
  wfSorts ⊓ wfOne ⊓ wfRowDom ⊓ wfRowIrrefl ⊓ wfRowTrans ⊓ wfRowTotal ⊓ wfColDom ⊓
    wfColIrrefl ⊓ wfColTrans ⊓ wfColTotal ⊓ wfSel

/-- The well-formed structures, as a decision problem. -/
noncomputable def wellFormed (q : Problem.Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

section Realize

variable {A : Type} [Language.rankMatrix.Structure A]

set_option linter.unusedSimpArgs false

private theorem realize_wfSorts : A ⊨ wfSorts ↔ ∀ x : A, (IsCol x ∧ ¬IsRow x ∧ ¬IsK x) ∨
    (¬IsCol x ∧ IsRow x ∧ ¬IsK x) ∨ (¬IsCol x ∧ ¬IsRow x ∧ IsK x) := by
  simp only [wfSorts, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_inf, Formula.realize_sup, Formula.realize_not, Formula.realize_imp,
    Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_equal, Term.realize_var,
    Sum.elim_inr]
  exact ⟨fun h x => h ![x], fun h i => h (i 0)⟩

private theorem realize_wfOne : A ⊨ wfOne ↔ ∀ x y : A, One x y → IsRow x ∧ IsCol y := by
  simp only [wfOne, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_inf, Formula.realize_sup, Formula.realize_not, Formula.realize_imp,
    Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_equal, Term.realize_var,
    Sum.elim_inr]
  exact ⟨fun h x y => h ![x, y], fun h i => h (i 0) (i 1)⟩

private theorem realize_wfRowDom : A ⊨ wfRowDom ↔ ∀ x y : A, RowLt x y → IsRow x ∧ IsRow y := by
  simp only [wfRowDom, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_inf, Formula.realize_sup, Formula.realize_not, Formula.realize_imp,
    Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_equal, Term.realize_var,
    Sum.elim_inr]
  exact ⟨fun h x y => h ![x, y], fun h i => h (i 0) (i 1)⟩

private theorem realize_wfRowIrrefl : A ⊨ wfRowIrrefl ↔ ∀ x : A, ¬RowLt x x := by
  simp only [wfRowIrrefl, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_inf, Formula.realize_sup, Formula.realize_not, Formula.realize_imp,
    Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_equal, Term.realize_var,
    Sum.elim_inr]
  exact ⟨fun h x => h ![x], fun h i => h (i 0)⟩

private theorem realize_wfRowTrans :
    A ⊨ wfRowTrans ↔ ∀ x y z : A, RowLt x y → RowLt y z → RowLt x z := by
  simp only [wfRowTrans, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_inf, Formula.realize_sup, Formula.realize_not, Formula.realize_imp,
    Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_equal, Term.realize_var,
    Sum.elim_inr]
  exact ⟨fun h x y z => h ![x, y, z], fun h i => h (i 0) (i 1) (i 2)⟩

private theorem realize_wfRowTotal :
    A ⊨ wfRowTotal ↔ ∀ x y : A, IsRow x → IsRow y → RowLt x y ∨ x = y ∨ RowLt y x := by
  simp only [wfRowTotal, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_inf, Formula.realize_sup, Formula.realize_not, Formula.realize_imp,
    Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_equal, Term.realize_var,
    Sum.elim_inr]
  exact ⟨fun h x y => h ![x, y], fun h i => h (i 0) (i 1)⟩

private theorem realize_wfColDom : A ⊨ wfColDom ↔ ∀ x y : A, ColLt x y → IsCol x ∧ IsCol y := by
  simp only [wfColDom, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_inf, Formula.realize_sup, Formula.realize_not, Formula.realize_imp,
    Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_equal, Term.realize_var,
    Sum.elim_inr]
  exact ⟨fun h x y => h ![x, y], fun h i => h (i 0) (i 1)⟩

private theorem realize_wfColIrrefl : A ⊨ wfColIrrefl ↔ ∀ x : A, ¬ColLt x x := by
  simp only [wfColIrrefl, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_inf, Formula.realize_sup, Formula.realize_not, Formula.realize_imp,
    Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_equal, Term.realize_var,
    Sum.elim_inr]
  exact ⟨fun h x => h ![x], fun h i => h (i 0)⟩

private theorem realize_wfColTrans :
    A ⊨ wfColTrans ↔ ∀ x y z : A, ColLt x y → ColLt y z → ColLt x z := by
  simp only [wfColTrans, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_inf, Formula.realize_sup, Formula.realize_not, Formula.realize_imp,
    Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_equal, Term.realize_var,
    Sum.elim_inr]
  exact ⟨fun h x y z => h ![x, y, z], fun h i => h (i 0) (i 1) (i 2)⟩

private theorem realize_wfColTotal :
    A ⊨ wfColTotal ↔ ∀ x y : A, IsCol x → IsCol y → ColLt x y ∨ x = y ∨ ColLt y x := by
  simp only [wfColTotal, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_inf, Formula.realize_sup, Formula.realize_not, Formula.realize_imp,
    Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_equal, Term.realize_var,
    Sum.elim_inr]
  exact ⟨fun h x y => h ![x, y], fun h i => h (i 0) (i 1)⟩

private theorem realize_wfSel :
    A ⊨ wfSel ↔ ∃ x : A, IsSel x ∧ IsRow x ∧ ∀ y : A, IsSel y → y = x := by
  simp only [wfSel, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_inf, Formula.realize_sup, Formula.realize_not, Formula.realize_imp,
    Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_equal, Term.realize_var,
    Sum.elim_inr, Sum.elim_inl]
  exact ⟨fun ⟨i, h1, h2, h3⟩ => ⟨i 0, h1, h2, fun y hy => h3 ![y] hy⟩,
    fun ⟨x, h1, h2, h3⟩ => ⟨![x], h1, h2, fun j hj => h3 (j 0) hj⟩⟩

/-- The well-formedness sentence expresses `WF`. -/
theorem realize_wfSentence (q : Problem.Param) : A ⊨ wfSentence q ↔ WF A := by
  simp only [wfSentence, Sentence.realize_inf, realize_wfSorts, realize_wfOne, realize_wfRowDom,
    realize_wfRowIrrefl, realize_wfRowTrans, realize_wfRowTotal, realize_wfColDom,
    realize_wfColIrrefl, realize_wfColTrans, realize_wfColTotal, realize_wfSel, WF]
  tauto

end Realize

namespace Data

variable {D : Data}

/-- A concrete structure with no element of no sort and a selected row is well formed. -/
theorem wf_of (hj : D.junk = 0) (hs : D.sel < D.n) : WF D.Univ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (j | a | t | z)
    · simp [IsCol, IsRow, IsK, relMap_iff', relBool]
    · simp [IsCol, IsRow, IsK, relMap_iff', relBool]
    · simp [IsCol, IsRow, IsK, relMap_iff', relBool]
    · exact absurd z.2 (by omega)
  · rintro (j | a | t | z) (j' | a' | t' | z') <;> simp [One, IsRow, IsCol, relMap_iff', relBool]
  · rintro (j | a | t | z) (j' | a' | t' | z') <;> simp [RowLt, IsRow, relMap_iff', relBool]
  · rintro (j | a | t | z) <;> simp [RowLt, relMap_iff', relBool]
  · rintro (j | a | t | z) (j' | a' | t' | z') (j'' | a'' | t'' | z'') <;>
      simp [RowLt, relMap_iff', relBool]
    exact lt_trans
  · rintro (j | a | t | z) (j' | a' | t' | z') <;> simp [RowLt, IsRow, relMap_iff', relBool]
    exact lt_trichotomy a a'
  · rintro (j | a | t | z) (j' | a' | t' | z') <;> simp [ColLt, IsCol, relMap_iff', relBool]
  · rintro (j | a | t | z) <;> simp [ColLt, relMap_iff', relBool]
  · rintro (j | a | t | z) (j' | a' | t' | z') (j'' | a'' | t'' | z'') <;>
      simp [ColLt, relMap_iff', relBool]
    exact lt_trans
  · rintro (j | a | t | z) (j' | a' | t' | z') <;> simp [ColLt, IsCol, relMap_iff', relBool]
    exact lt_trichotomy j j'
  · refine ⟨rowE ⟨D.sel, hs⟩, ?_, ?_, ?_⟩
    · simp [IsSel, relMap_iff', relBool, rowE]
    · simp [IsRow, relMap_iff', relBool, rowE]
    · rintro (j | a | t | z) h <;> simp [IsSel, relMap_iff', relBool] at h
      simp [rowE, ← h]

/-- A concrete structure with an element of no sort is not well formed. -/
theorem not_wf_of (hj : 0 < D.junk) : ¬WF D.Univ := by
  intro h
  rcases h.1 (junkE ⟨0, hj⟩) with h' | h' | h' <;>
    simp [IsCol, IsRow, IsK, relMap_iff', relBool, junkE] at h'

end Data

/-! ### The encoding -/

/-- The concrete structure of an instance, with `kk` marked elements and `junk` elements of no
sort: the columns, the rows with their entries, and the row `i` selected. -/
def dataOf (I : Problem.Instance) (kk junk : ℕ) : Data where
  m := I.numCols
  n := I.rows.length
  kk := kk
  junk := junk
  ent := fun a j => (I.rows.get a).getD j.val false
  sel := I.row - 1

/-- The number `k`, capped at the size of the instance. -/
def capK (I : Problem.Instance) : ℕ := min I.k (Problem.size I)

/-- The number of elements of no sort: none for a well-formed instance, one more than the size
otherwise. -/
def junkOf (I : Problem.Instance) : ℕ :=
  if Problem.WellFormed I then 0 else Problem.size I + 1

/-- The concrete structure encoding an instance. -/
def encData (I : Problem.Instance) : Data := dataOf I (capK I) (junkOf I)

private theorem length_le_sum (l : List (List Bool)) :
    l.length ≤ (l.map fun t => t.length + 1).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

private theorem sum_of_wf (l : List (List Bool)) (m : ℕ) (h : ∀ t ∈ l, t.length = m) :
    (l.map fun t => t.length + 1).sum = l.length * (m + 1) := by
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    rw [ih (fun t' ht' => h t' (List.mem_cons_of_mem _ ht')), h t List.mem_cons_self]
    ring

private theorem size_le_self (x : ℕ) : Nat.size x ≤ x :=
  Nat.size_le.mpr Nat.lt_two_pow_self

private theorem card_encData (I : Problem.Instance) :
    Nat.card (encData I).Univ = I.numCols + I.rows.length + capK I + junkOf I := by
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, encData, dataOf]
  ring

/-- **The encoding** of an instance: its columns, its rows, `min k size` marked elements, and,
when the instance is not well formed, `size + 1` elements of no sort. -/
def encoding (q : Problem.Param) : Encoding (L q) Problem.Instance where
  size := Problem.size
  Univ I := (encData I).Univ
  deceq _ := inferInstance
  fintype _ := inferInstance
  relBool I := (encData I).relBool
  card_le := Encoding.linear_bound (c := 4) fun I => by
    rw [card_encData]
    have h1 := length_le_sum I.rows
    have h2 : capK I ≤ Problem.size I := min_le_right _ _
    have h3 : junkOf I ≤ Problem.size I + 1 := by unfold junkOf; split_ifs <;> omega
    unfold Problem.size at *
    omega
  le_card := by
    refine ⟨2, 2, fun I => ?_⟩
    rw [card_encData]
    by_cases hw : Problem.WellFormed I
    · have hj : junkOf I = 0 := by simp [junkOf, hw]
      have hsum := sum_of_wf I.rows I.numCols hw.1
      have hi : Nat.size I.row ≤ I.rows.length := (size_le_self _).trans hw.2.2
      have hk : Nat.size I.k ≤ capK I :=
        le_min (size_le_self _) (by unfold Problem.size; omega)
      set c := I.numCols + I.rows.length + capK I + junkOf I with hc
      have hmul : I.rows.length * (I.numCols + 1) ≤ (c + 1) * (c + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      unfold Problem.size
      rw [hsum]
      nlinarith
    · have hj : junkOf I = Problem.size I + 1 := by simp [junkOf, hw]
      have h2 := Nat.le_self_pow (n := 2) (by norm_num)
        (I.numCols + I.rows.length + capK I + junkOf I + 1)
      omega

theorem encoding_size (q : Problem.Param) : (encoding q).size = Problem.size := rfl

private theorem rankPos_le {n m : ℕ} (r : Problem.Param) (M : Fin n → Fin m → ℚ) (a : Fin n) :
    Problem.rankPos r M a ≤ n + 1 := by
  unfold Problem.rankPos
  have := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun b => Problem.precedes r M b a)
  rw [Finset.card_univ, Fintype.card_fin] at this
  omega

/-- On a well-formed instance, the count is the count of its concrete structure, for any number
of marked elements that agrees with `k` on the possible positions. -/
theorem count_eq (q : Problem.Param) (I : Problem.Instance) (h : Problem.WellFormed I)
    (kk junk : ℕ) (hk : ∀ p, p ≤ I.rows.length + 1 → (p ≤ I.k ↔ p ≤ kk)) :
    Problem.count q I = countOn q (dataOf I kk junk).Univ := by
  have hs : (dataOf I kk junk).sel < (dataOf I kk junk).n := by
    change I.row - 1 < I.rows.length
    have := h.2
    omega
  rw [Data.countOn_eq q hs]
  unfold Problem.count
  simp only [h, dite_true]
  congr 1
  exact Finset.filter_congr fun u _ => hk _ (rankPos_le _ _ _)

/-- **Faithfulness**: the count of the restricted problem on the encoding of an instance is the
count of the instance. -/
theorem faithful (q : Problem.Param) :
    (encoding q).CountFaithful (Problem.count q) ((problem q).restrict (wfSentence q)) := by
  intro I
  change Problem.count q I = @CountingProblem.Count _ _ ((problem q).restrict (wfSentence q))
    (encData I).Univ (Data.str _)
  by_cases h : Problem.WellFormed I
  · have hj : (encData I).junk = 0 := by simp [encData, dataOf, junkOf, h]
    have hs : (encData I).sel < (encData I).n := by
      change I.row - 1 < I.rows.length
      have := h.2
      omega
    have hw : WF (encData I).Univ := Data.wf_of hj hs
    rw [CountingProblem.restrict_of_realize _ _ _ ((realize_wfSentence q).mpr hw)]
    refine count_eq q I h _ _ fun p hp => ?_
    have h1 : 0 < Nat.size I.row := Nat.size_pos.mpr (by have := h.2.1; omega)
    have h2 := length_le_sum I.rows
    have h3 : p ≤ Problem.size I := by unfold Problem.size; omega
    change p ≤ I.k ↔ p ≤ min I.k (Problem.size I)
    omega
  · have hj : 0 < (encData I).junk := by simp [encData, dataOf, junkOf, h]
    rw [CountingProblem.restrict_of_not_realize _ _ _
      (fun hr => Data.not_wf_of hj ((realize_wfSentence q).mp hr))]
    simp [Problem.count, h]

/-! ### Ranks along a strict order -/

section Rank

variable {N : ℕ} (Pr : Fin N → Prop) [DecidablePred Pr] (R : Fin N → Fin N → Prop) [DecidableRel R]

/-- The rank of `x` among the elements satisfying `Pr`: the number of them below `x`. -/
def rank (x : Fin N) : ℕ := (Finset.univ.filter fun y => Pr y ∧ R y x).card

variable {Pr R}

private theorem rank_lt_of (htr : ∀ x y z, R x y → R y z → R x z) (hirr : ∀ x, ¬R x x)
    {x y : Fin N} (hx : Pr x) (hxy : R x y) : rank Pr R x < rank Pr R y := by
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr ⟨x, ?_, ?_⟩)
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact ⟨hz.1, htr _ _ _ hz.2 hxy⟩
  · simp [hx, hxy]
  · simp [hirr x]

private theorem rank_lt_iff (htr : ∀ x y z, R x y → R y z → R x z) (hirr : ∀ x, ¬R x x)
    (htot : ∀ x y, Pr x → Pr y → R x y ∨ x = y ∨ R y x)
    {x y : Fin N} (hx : Pr x) (hy : Pr y) : rank Pr R x < rank Pr R y ↔ R x y := by
  refine ⟨fun h => ?_, rank_lt_of htr hirr hx⟩
  rcases htot x y hx hy with h' | rfl | h'
  · exact h'
  · exact absurd h (lt_irrefl _)
  · exact absurd (rank_lt_of htr hirr hy h') (by omega)

private theorem rank_inj (htr : ∀ x y z, R x y → R y z → R x z) (hirr : ∀ x, ¬R x x)
    (htot : ∀ x y, Pr x → Pr y → R x y ∨ x = y ∨ R y x)
    {x y : Fin N} (hx : Pr x) (hy : Pr y) (h : rank Pr R x = rank Pr R y) : x = y := by
  rcases htot x y hx hy with h' | h' | h'
  · exact absurd (rank_lt_of htr hirr hx h') (by omega)
  · exact h'
  · exact absurd (rank_lt_of htr hirr hy h') (by omega)

private theorem rank_lt_card (hirr : ∀ x, ¬R x x) {x : Fin N} (hx : Pr x) :
    rank Pr R x < (Finset.univ.filter Pr).card := by
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr ⟨x, ?_, ?_⟩)
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact hz.1
  · simp [hx]
  · simp [hirr x]

end Rank

/-! ### The decoder -/

section Decoder

variable (S : FinPresentation Language.rankMatrix)

/-- `col`, as a computation. -/
def colB (x : Fin S.card) : Bool := S.relBool rmCol ![x]
/-- `row`, as a computation. -/
def rowB (x : Fin S.card) : Bool := S.relBool rmRow ![x]
/-- `kmark`, as a computation. -/
def kB (x : Fin S.card) : Bool := S.relBool rmKmark ![x]
/-- `sel`, as a computation. -/
def selB (x : Fin S.card) : Bool := S.relBool rmSel ![x]
/-- `one`, as a computation. -/
def oneB (x y : Fin S.card) : Bool := S.relBool rmOne ![x, y]
/-- `rowLt`, as a computation. -/
def rowLtB (x y : Fin S.card) : Bool := S.relBool rmRowLt ![x, y]
/-- `colLt`, as a computation. -/
def colLtB (x y : Fin S.card) : Bool := S.relBool rmColLt ![x, y]

/-- The number of columns. -/
def nCols : ℕ := (Finset.univ.filter fun x => colB S x = true).card
/-- The number of rows. -/
def nRows : ℕ := (Finset.univ.filter fun x => rowB S x = true).card
/-- The number of marked elements. -/
def nK : ℕ := (Finset.univ.filter fun x => kB S x = true).card

/-- The index (from `0`) of a row in the row order. -/
def rRank (x : Fin S.card) : ℕ := rank (fun y => rowB S y = true) (fun y z => rowLtB S y z = true) x
/-- The index (from `0`) of a column in the column order. -/
def cRank (x : Fin S.card) : ℕ := rank (fun y => colB S y = true) (fun y z => colLtB S y z = true) x

/-- The entry of the row of index `a` in the column of index `j`. -/
def entB (a j : ℕ) : Bool :=
  decide (∃ x y : Fin S.card, rowB S x = true ∧ rRank S x = a ∧ colB S y = true ∧
    cRank S y = j ∧ oneB S x y = true)

/-- The index (from `0`) of the selected row: the number of rows before it. -/
def selIdx : ℕ :=
  (Finset.univ.filter fun y => rowB S y = true ∧
    ∃ s, selB S s = true ∧ rowLtB S y s = true).card

/-- The instance a presented structure presents: its columns and rows in their orders, the
selected row, and `k` the number of marked elements. -/
def decodeInst : Problem.Instance where
  numCols := nCols S
  rows := List.ofFn fun a : Fin (nRows S) => List.ofFn fun j : Fin (nCols S) => entB S a j
  row := selIdx S + 1
  k := nK S

instance (S : FinPresentation Language.rankMatrix) {n : ℕ} (R : Language.rankMatrix.Relations n)
    (x : Fin n → Fin S.card) : Decidable (RelMap R x) :=
  inferInstanceAs (Decidable (S.relBool R x = true))

set_option synthInstance.maxSize 4096 in
instance decidableWF : Decidable (WF (Fin S.card)) := by
  unfold WF IsCol IsRow IsK IsSel One RowLt ColLt
  infer_instance

/-- **The decoder**: the presented instance when the structure is well formed, `none`
otherwise. -/
def decode : Option Problem.Instance :=
  if WF (Fin S.card) then some (decodeInst S) else none

/-- The concrete structure of the decoded instance, with all the marked elements. -/
def decData : Data := dataOf (decodeInst S) (nK S) 0

/-- The index of a marked element in the order of the presentation. -/
def kRank (x : Fin S.card) : ℕ := rank (fun y => kB S y = true) (fun y z => y < z) x

end Decoder

/-! ### Soundness of the decoder -/

private theorem vec1_eq {α : Type} (x : Fin 1 → α) : x = ![x 0] := by
  ext i; fin_cases i; rfl

private theorem vec2_eq {α : Type} (x : Fin 2 → α) : x = ![x 0, x 1] := by
  ext i; fin_cases i <;> rfl

private theorem comp_vec1 {α β : Type} (f : α → β) (a : α) : f ∘ ![a] = ![f a] := by
  ext i; fin_cases i; rfl

private theorem comp_vec2 {α β : Type} (f : α → β) (a b : α) : f ∘ ![a, b] = ![f a, f b] := by
  ext i; fin_cases i <;> rfl

section Sound

variable {S : FinPresentation Language.rankMatrix} (hw : WF (Fin S.card))

include hw

private theorem col_not_row {x : Fin S.card} (h : IsCol x) : ¬IsRow x := by
  rcases hw.1 x with h' | h' | h' <;> tauto
private theorem col_not_k {x : Fin S.card} (h : IsCol x) : ¬IsK x := by
  rcases hw.1 x with h' | h' | h' <;> tauto
private theorem row_not_k {x : Fin S.card} (h : IsRow x) : ¬IsK x := by
  rcases hw.1 x with h' | h' | h' <;> tauto
private theorem k_of {x : Fin S.card} (h1 : ¬IsCol x) (h2 : ¬IsRow x) : IsK x := by
  rcases hw.1 x with h' | h' | h' <;> tauto

private theorem rRank_lt_iff {x y : Fin S.card} (hx : IsRow x) (hy : IsRow y) :
    rRank S x < rRank S y ↔ RowLt x y :=
  rank_lt_iff (Pr := fun y => rowB S y = true) (R := fun y z => rowLtB S y z = true)
    hw.2.2.2.2.1 hw.2.2.2.1 hw.2.2.2.2.2.1 hx hy

private theorem rRank_inj {x y : Fin S.card} (hx : IsRow x) (hy : IsRow y)
    (h : rRank S x = rRank S y) : x = y :=
  rank_inj (Pr := fun y => rowB S y = true) (R := fun y z => rowLtB S y z = true)
    hw.2.2.2.2.1 hw.2.2.2.1 hw.2.2.2.2.2.1 hx hy h

private theorem cRank_lt_iff {x y : Fin S.card} (hx : IsCol x) (hy : IsCol y) :
    cRank S x < cRank S y ↔ ColLt x y :=
  rank_lt_iff (Pr := fun y => colB S y = true) (R := fun y z => colLtB S y z = true)
    hw.2.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.2.2.1 hx hy

private theorem cRank_inj {x y : Fin S.card} (hx : IsCol x) (hy : IsCol y)
    (h : cRank S x = cRank S y) : x = y :=
  rank_inj (Pr := fun y => colB S y = true) (R := fun y z => colLtB S y z = true)
    hw.2.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.2.2.1 hx hy h

omit hw in
private theorem rRank_lt {x : Fin S.card} (hirr : ∀ x : Fin S.card, ¬RowLt x x) (hx : IsRow x) :
    rRank S x < nRows S :=
  rank_lt_card (Pr := fun y => rowB S y = true) (R := fun y z => rowLtB S y z = true) hirr hx

omit hw in
private theorem cRank_lt {x : Fin S.card} (hirr : ∀ x : Fin S.card, ¬ColLt x x) (hx : IsCol x) :
    cRank S x < nCols S :=
  rank_lt_card (Pr := fun y => colB S y = true) (R := fun y z => colLtB S y z = true) hirr hx

omit hw in
private theorem decData_n : (decData S).n = nRows S := by
  simp [decData, dataOf, decodeInst]

omit hw in
private theorem kRank_lt {x : Fin S.card} (hx : IsK x) : kRank S x < nK S :=
  rank_lt_card (Pr := fun y => kB S y = true) (R := fun y z => y < z) (fun x => lt_irrefl x) hx

omit hw in
private theorem kRank_inj {x y : Fin S.card} (hx : IsK x) (hy : IsK y)
    (h : kRank S x = kRank S y) : x = y :=
  rank_inj (Pr := fun y => kB S y = true) (R := fun y z => y < z) (fun _ _ _ => lt_trans)
    (fun x => lt_irrefl x) (fun x y _ _ => lt_trichotomy x y) hx hy h

open Classical in
/-- The identification of a well-formed presented structure with the concrete structure of the
decoded instance: each element goes to its index among the elements of its sort. -/
noncomputable def phi (x : Fin S.card) : (decData S).Univ :=
  if hc : IsCol x then Data.colE (D := decData S) ⟨cRank S x, cRank_lt hw.2.2.2.2.2.2.2.1 hc⟩
  else if hr : IsRow x then
    Data.rowE (D := decData S) ⟨rRank S x, by rw [decData_n]; exact rRank_lt hw.2.2.2.1 hr⟩
  else Data.kE (D := decData S) ⟨kRank S x, kRank_lt (k_of hw hc hr)⟩

private theorem phi_col {x : Fin S.card} (hc : IsCol x) :
    phi hw x = Data.colE (D := decData S) ⟨cRank S x, cRank_lt hw.2.2.2.2.2.2.2.1 hc⟩ := by
  simp [phi, hc]

private theorem phi_row {x : Fin S.card} (hr : IsRow x) :
    phi hw x = Data.rowE (D := decData S)
      ⟨rRank S x, by rw [decData_n]; exact rRank_lt hw.2.2.2.1 hr⟩ := by
  have hc : ¬IsCol x := fun hc => col_not_row hw hc hr
  simp [phi, hc, hr]

private theorem phi_k {x : Fin S.card} (hk : IsK x) :
    phi hw x = Data.kE (D := decData S) ⟨kRank S x, kRank_lt hk⟩ := by
  have hc : ¬IsCol x := fun hc => col_not_k hw hc hk
  have hr : ¬IsRow x := fun hr => row_not_k hw hr hk
  simp [phi, hc, hr]

/-- Every element is of one of the three sorts. -/
private theorem sort_cases (x : Fin S.card) : IsCol x ∨ IsRow x ∨ IsK x := by
  rcases hw.1 x with h | h | h <;> tauto

private theorem isCol_phi (x : Fin S.card) : IsCol (phi hw x) ↔ IsCol x := by
  rcases sort_cases hw x with h | h | h
  · rw [phi_col hw h]; simp [h]
  · rw [phi_row hw h]; simp
    exact fun hc => col_not_row hw hc h
  · rw [phi_k hw h]; simp
    exact fun hc => col_not_k hw hc h

private theorem isRow_phi (x : Fin S.card) : IsRow (phi hw x) ↔ IsRow x := by
  rcases sort_cases hw x with h | h | h
  · rw [phi_col hw h]; simp [col_not_row hw h]
  · rw [phi_row hw h]; simp [h]
  · rw [phi_k hw h]; simp
    exact fun hr => row_not_k hw hr h

private theorem isK_phi (x : Fin S.card) : IsK (phi hw x) ↔ IsK x := by
  rcases sort_cases hw x with h | h | h
  · rw [phi_col hw h]; simp [col_not_k hw h]
  · rw [phi_row hw h]; simp [row_not_k hw h]
  · rw [phi_k hw h]; simp [h]

omit hw in
private theorem decData_ent (a : Fin (decData S).n) (j : Fin (decData S).m) :
    (decData S).ent a j = entB S a j := by
  have hj : (j : ℕ) < nCols S := j.2
  simp [decData, dataOf, decodeInst, hj]

omit hw in
private theorem decData_sel : (decData S).sel = selIdx S := by
  simp [decData, dataOf, decodeInst]

omit hw in
private theorem selIdx_eq {s₀ : Fin S.card} (hs : IsSel s₀) (hu : ∀ y, IsSel y → y = s₀) :
    selIdx S = rRank S s₀ := by
  unfold selIdx rRank rank
  congr 1
  refine Finset.filter_congr fun y _ => and_congr Iff.rfl ⟨?_, fun h => ⟨s₀, hs, h⟩⟩
  rintro ⟨s, hs', h⟩
  rw [← hu s hs']
  exact h

private theorem isSel_phi (x : Fin S.card) : IsSel (phi hw x) ↔ IsSel x := by
  obtain ⟨s₀, hs, hsr, hu⟩ := hw.2.2.2.2.2.2.2.2.2.2
  rcases sort_cases hw x with h | h | h
  · rw [phi_col hw h]
    simp only [Data.not_isSel_colE, false_iff]
    intro hx
    exact col_not_row hw h (hu x hx ▸ hsr)
  · rw [phi_row hw h, Data.isSel_rowE, decData_sel, selIdx_eq hs hu]
    constructor
    · intro he
      rw [rRank_inj hw h hsr he]
      exact hs
    · intro hx
      change rRank S x = rRank S s₀
      rw [hu x hx]
  · rw [phi_k hw h]
    simp only [Data.not_isSel_kE, false_iff]
    intro hx
    exact row_not_k hw (hu x hx ▸ hsr) h

private theorem one_phi (x y : Fin S.card) : One (phi hw x) (phi hw y) ↔ One x y := by
  by_cases hx : IsRow x
  · by_cases hy : IsCol y
    · rw [phi_row hw hx, phi_col hw hy, Data.one_rowE_colE, decData_ent]
      simp only [entB, decide_eq_true_eq]
      constructor
      · rintro ⟨x', y', hx', hxe, hy', hye, h⟩
        rw [← rRank_inj hw hx' hx hxe, ← cRank_inj hw hy' hy hye]
        exact h
      · intro h
        exact ⟨x, y, hx, rfl, hy, rfl, h⟩
    · exact iff_of_false (Data.not_one_right ((isCol_phi hw y).not.mpr hy))
        (fun h => hy (hw.2.1 x y h).2)
  · exact iff_of_false (Data.not_one_left ((isRow_phi hw x).not.mpr hx))
      (fun h => hx (hw.2.1 x y h).1)

private theorem rowLt_phi (x y : Fin S.card) : RowLt (phi hw x) (phi hw y) ↔ RowLt x y := by
  by_cases hx : IsRow x
  · by_cases hy : IsRow y
    · rw [phi_row hw hx, phi_row hw hy, Data.rowLt_rowE_rowE]
      exact Fin.mk_lt_mk.trans (rRank_lt_iff hw hx hy)
    · exact iff_of_false (Data.not_rowLt_right ((isRow_phi hw y).not.mpr hy))
        (fun h => hy (hw.2.2.1 x y h).2)
  · exact iff_of_false (Data.not_rowLt_left ((isRow_phi hw x).not.mpr hx))
      (fun h => hx (hw.2.2.1 x y h).1)

private theorem colLt_phi (x y : Fin S.card) : ColLt (phi hw x) (phi hw y) ↔ ColLt x y := by
  by_cases hx : IsCol x
  · by_cases hy : IsCol y
    · rw [phi_col hw hx, phi_col hw hy, Data.colLt_colE_colE]
      exact Fin.mk_lt_mk.trans (cRank_lt_iff hw hx hy)
    · exact iff_of_false (Data.not_colLt_right ((isCol_phi hw y).not.mpr hy))
        (fun h => hy (hw.2.2.2.2.2.2.1 x y h).2)
  · exact iff_of_false (Data.not_colLt_left ((isCol_phi hw x).not.mpr hx))
      (fun h => hx (hw.2.2.2.2.2.2.1 x y h).1)

private theorem phi_injective : Function.Injective (phi hw) := by
  intro x y he
  rcases sort_cases hw x with hx | hx | hx <;> rcases sort_cases hw y with hy | hy | hy
  · rw [phi_col hw hx, phi_col hw hy] at he
    exact cRank_inj hw hx hy (Fin.mk.inj (Sum.inl_injective he))
  · rw [phi_col hw hx, phi_row hw hy] at he; exact absurd he Sum.inl_ne_inr
  · rw [phi_col hw hx, phi_k hw hy] at he; exact absurd he Sum.inl_ne_inr
  · rw [phi_row hw hx, phi_col hw hy] at he; exact absurd he Sum.inr_ne_inl
  · rw [phi_row hw hx, phi_row hw hy] at he
    exact rRank_inj hw hx hy (Fin.mk.inj (Sum.inl_injective (Sum.inr_injective he)))
  · rw [phi_row hw hx, phi_k hw hy] at he
    exact absurd (Sum.inr_injective he) Sum.inl_ne_inr
  · rw [phi_k hw hx, phi_col hw hy] at he; exact absurd he Sum.inr_ne_inl
  · rw [phi_k hw hx, phi_row hw hy] at he
    exact absurd (Sum.inr_injective he) Sum.inr_ne_inl
  · rw [phi_k hw hx, phi_k hw hy] at he
    exact kRank_inj hx hy
      (Fin.mk.inj (Sum.inl_injective (Sum.inr_injective (Sum.inr_injective he))))

private theorem card_eq : Fintype.card (Fin S.card) = Fintype.card (decData S).Univ := by
  rw [Fintype.card_fin, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  change S.card = nCols S + ((decData S).n + (nK S + 0))
  rw [decData_n, nCols, nRows, nK, Finset.card_filter, Finset.card_filter, Finset.card_filter,
    add_zero, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have h1 : (∑ _x : Fin S.card, 1) = S.card := by simp
  refine h1.symm.trans (Finset.sum_congr rfl fun x _ => ?_)
  rcases hw.1 x with h | h | h <;>
    simp only [IsCol, IsRow, IsK, FinPresentation.relMap_iff] at h <;>
    simp [colB, rowB, kB, h]

/-- The identification of a well-formed presented structure with the concrete structure of the
decoded instance, as an isomorphism. -/
noncomputable def phiIso : Fin S.card ≃[Language.rankMatrix] (decData S).Univ where
  toEquiv := Equiv.ofBijective (phi hw)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨phi_injective hw, card_eq hw⟩)
  map_fun' := fun f => isEmptyElim f
  map_rel' := fun {n} R x => by
    cases R
    · rw [vec1_eq x, comp_vec1]; exact isCol_phi hw (x 0)
    · rw [vec1_eq x, comp_vec1]; exact isRow_phi hw (x 0)
    · rw [vec1_eq x, comp_vec1]; exact isK_phi hw (x 0)
    · rw [vec1_eq x, comp_vec1]; exact isSel_phi hw (x 0)
    · rw [vec2_eq x, comp_vec2]; exact one_phi hw (x 0) (x 1)
    · rw [vec2_eq x, comp_vec2]; exact rowLt_phi hw (x 0) (x 1)
    · rw [vec2_eq x, comp_vec2]; exact colLt_phi hw (x 0) (x 1)

/-- The decoded instance of a well-formed structure is well formed. -/
private theorem decodeInst_wf : Problem.WellFormed (decodeInst S) := by
  obtain ⟨s₀, hs, hsr, hu⟩ := hw.2.2.2.2.2.2.2.2.2.2
  refine ⟨?_, by simp [decodeInst], ?_⟩
  · intro t ht
    simp only [decodeInst, List.mem_ofFn] at ht
    obtain ⟨a, rfl⟩ := ht
    simp [decodeInst]
  · simp only [decodeInst, List.length_ofFn]
    rw [selIdx_eq hs hu]
    exact rRank_lt hw.2.2.2.1 hsr

end Sound

/-- A decoded instance has the count of the structure it is decoded from. -/
theorem decode_sound (q : Problem.Param) (S : FinPresentation Language.rankMatrix)
    (I : Problem.Instance) (hI : I ∈ decode S) : Problem.count q I = problem q (Fin S.card) := by
  unfold decode at hI
  split_ifs at hI with hw
  · obtain rfl := Option.some.inj hI
    rw [count_eq q _ (decodeInst_wf hw) (nK S) 0 (fun _ _ => Iff.rfl)]
    exact (countOn_iso q (phiIso hw)).symm
  · exact absurd hI (by simp)

/-- **The decoding** of well-formed structures into instances, with the same count. -/
def decoding (q : Problem.Param) :
    CountDecoding (L q) (wellFormed q) (Problem.count q) (problem q) where
  dec := decode
  sound := decode_sound q
  total := fun S _ hW => by
    have hw : WF (Fin S.card) := (realize_wfSentence q).mp hW
    simp [decode, hw]

end Spec

/-- **Theorem 12** (in the form common to its claims): for each of the four ranking functions,
with `k` part of the input, `{0, 1}` entries and the uniform distribution on `{0, 1}^m`, the
problem `EXP⟨r, e^k_top⟩`, through the count that determines its value, is `#P`-hard under
one-call reductions on well-formed instances. -/
def MainStatement : Prop :=
  ∀ q, DescriptiveComplexity.SharpP.OneCallHard ((Spec.problem q).restrict (Spec.wfSentence q))
