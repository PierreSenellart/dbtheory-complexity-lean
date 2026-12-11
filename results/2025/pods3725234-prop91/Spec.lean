import Problem
import DescriptiveComplexity.Hierarchy
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Vocabulary
import DescriptiveComplexity.Numbers.Unary

/-!
# `p`-BMCF on finite structures

This file states Proposition 9.1 of the paper (“`p`-BMCF is NP-complete, for every `p ≥ 0`”)
with the `DescriptiveComplexity` library: a relational vocabulary of Boolean matrices with a
budget, the problem `p`-BMCF on its finite structures, the first-order well-formedness
condition, a size-honest computable encoding of the concrete instances of `Problem.lean`
(faithful for the restriction of the problem to well-formed structures), and a computable
decoding of structures back to concrete instances.

A structure has *row* elements, *column* elements, and further (*spare*) elements. The entry of
the matrix in row `r` and column `c` is `1` when `one(r, c)` holds. The integer `ℓ` is the number
of `budget` elements minus the number of `neg` elements (so it is written in unary). The
relations `cell` and `inRange` record, in the encoding of a concrete instance, which entries a
row actually has and which column indices lie below the declared number of columns `n`; the
well-formedness sentence requires both to be total, i.e., the matrix to be rectangular with
exactly `n` columns. See `Spec.NOTES.md` for the encoding and its choices.
-/

namespace FirstOrder.Language

/-- The relational language of Boolean matrices with a budget. -/
fo_language bmcf with bm where
  /-- `row a`: `a` is a row of the matrix. -/
  row : 1
  /-- `col a`: `a` is a column of the matrix. -/
  col : 1
  /-- `cell r c`: row `r` has an entry in column `c`. -/
  cell : 2
  /-- `one r c`: the entry of row `r` in column `c` is `1`. -/
  one : 2
  /-- `inRange c`: the column `c` has an index below the declared number of columns. -/
  inRange : 1
  /-- `budget a`: `a` is one of the units counted positively in the integer `ℓ`. -/
  budget : 1
  /-- `neg a`: `a` is one of the units counted negatively in the integer `ℓ`. -/
  neg : 1

end FirstOrder.Language

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

/-- The vocabulary, the same for every value of `p`. -/
abbrev L (_q : Problem.Param) : FirstOrder.Language.{0, 0} := Language.bmcf

instance (q : Problem.Param) : (L q).IsRelational :=
  inferInstanceAs Language.bmcf.IsRelational

fo_predicates Language.bmcf bm

/-! ### The problem on structures -/

section Semantics

variable {A : Type} [Language.bmcf.Structure A]

/-- The set of rows. -/
def Rows (A : Type) [Language.bmcf.Structure A] : Set A := {x | BMRow x}

/-- The set of columns. -/
def Cols (A : Type) [Language.bmcf.Structure A] : Set A := {x | BMCol x}

/-- The integer `ℓ`: the number of `budget` elements minus the number of `neg` elements. -/
noncomputable def ellVal (A : Type) [Language.bmcf.Structure A] : ℤ :=
  ({x : A | BMBudget x}.ncard : ℤ) - ({x : A | BMNeg x}.ncard : ℤ)

/-- After flipping the columns of `T`, the entry of row `r` in column `c` is `1`: exactly one
of “the original entry is `1`” and “column `c` is flipped” holds. -/
def FlippedOne (T : Set A) (r c : A) : Prop := Xor (BMOne r c) (c ∈ T)

/-- The weight of row `r` after flipping the columns of `T`: the number of columns where its
flipped entry is `1`. -/
noncomputable def weight (T : Set A) (r : A) : ℕ :=
  {c : A | BMCol c ∧ FlippedOne T r c}.ncard

/-- The rows whose weight, after flipping the columns of `T`, is at most `|T| - 1`
(written `weight + 1 ≤ |T|`). -/
def lightRows (T : Set A) : Set A := {r : A | BMRow r ∧ weight T r + 1 ≤ T.ncard}

/-- `p`-BMCF on a structure: the universe is finite, `ℓ` is at most the number `n` of columns,
and there is a set `T` of columns with `|T| ≤ ℓ` such that, after flipping the columns of `T`,
at least `m - p` of the `m` rows have weight at most `|T| - 1` (written
`m ≤ #light rows + p`). -/
def Holds (p : ℕ) (A : Type) [Language.bmcf.Structure A] : Prop :=
  Finite A ∧ ellVal A ≤ ((Cols A).ncard : ℤ) ∧
    ∃ T : Set A, T ⊆ Cols A ∧ (T.ncard : ℤ) ≤ ellVal A ∧
      (Rows A).ncard ≤ (lightRows T).ncard + p

end Semantics

section Invariance

variable {A B : Type} [Language.bmcf.Structure A] [Language.bmcf.Structure B]

private theorem holds_of_equiv (p : ℕ) (e : A ≃[Language.bmcf] B) (h : Holds p A) :
    Holds p B := by
  obtain ⟨hfin, hle, T, hTC, hTl, hcount⟩ := h
  set u : B ≃ A := e.toEquiv.symm with hu
  have he : ∀ b : B, e (u b) = b := fun b => e.toEquiv.apply_symm_apply b
  have h1 : ∀ (r : Language.bmcf.Relations 1) (b : B), RelMap r ![b] ↔ RelMap r ![u b] :=
    fun r b => by simpa [he] using (relMap_equiv₁ e r (u b)).symm
  have h2 : ∀ (r : Language.bmcf.Relations 2) (b c : B),
      RelMap r ![b, c] ↔ RelMap r ![u b, u c] :=
    fun r b c => by simpa [he] using (relMap_equiv₂ e r (u b) (u c)).symm
  have hcols : (Cols B).ncard = (Cols A).ncard :=
    ncard_setOf_equiv u (KB := BMCol) (KA := BMCol) (h1 bmCol)
  have hrows : (Rows B).ncard = (Rows A).ncard :=
    ncard_setOf_equiv u (KB := BMRow) (KA := BMRow) (h1 bmRow)
  have hell : ellVal B = ellVal A := by
    unfold ellVal
    rw [ncard_setOf_equiv u (KB := BMBudget) (KA := BMBudget) (h1 bmBudget),
      ncard_setOf_equiv u (KB := BMNeg) (KA := BMNeg) (h1 bmNeg)]
  let T' : Set B := {b | u b ∈ T}
  have hT' : T'.ncard = T.ncard := by
    have := ncard_setOf_equiv u (KB := fun b => u b ∈ T) (KA := fun a => a ∈ T)
      (fun _ => Iff.rfl)
    simpa [T'] using this
  have hw : ∀ b : B, weight T' b = weight T (u b) := fun b =>
    ncard_setOf_equiv u (fun c => and_congr (h1 bmCol c)
      (by
        have h := h2 bmOne b c
        change Xor (RelMap bmOne ![b, c]) (u c ∈ T) ↔ Xor (RelMap bmOne ![u b, u c]) (u c ∈ T)
        rw [h]))
  have hlight : (lightRows T').ncard = (lightRows T).ncard :=
    ncard_setOf_equiv u (fun b => and_congr (h1 bmRow b) (by rw [hw, hT']))
  refine ⟨Finite.of_equiv A u.symm, by rw [hell, hcols]; exact hle, T', ?_, ?_, ?_⟩
  · intro b hb
    exact (h1 bmCol b).mpr (hTC hb)
  · rw [hT', hell]
    exact hTl
  · rw [hrows, hlight]
    exact hcount

private theorem holds_iff_of_equiv (p : ℕ) (e : A ≃[Language.bmcf] B) :
    Holds p A ↔ Holds p B :=
  ⟨holds_of_equiv p e, holds_of_equiv p e.symm⟩

end Invariance

/-- `p`-BMCF (Section 9.3 of the paper), as a decision problem on structures of the vocabulary:
see `Spec.Holds`. -/
def problem (q : Problem.Param) : DecisionProblem (L q) where
  Holds := fun A inst => @Holds q A inst
  iso_invariant := fun e => holds_iff_of_equiv q e

/-! ### Well-formedness -/

/-- Well-formedness, spelled out: the row and column sorts are disjoint, `cell`, `one` and
`inRange` are typed by them, the `budget` and `neg` elements are neither rows nor columns, every
row has an entry in every column (the matrix is rectangular), every column is in range (the
matrix has exactly as many columns as declared), and `ℓ` is either a natural number (no `neg`
element) or `-1` (no `budget` element and a single `neg` element). -/
def WF (A : Type) [Language.bmcf.Structure A] : Prop :=
  (∀ x : A, ¬(BMRow x ∧ BMCol x)) ∧
  (∀ x y : A, BMCell x y → BMRow x ∧ BMCol y) ∧
  (∀ x y : A, BMOne x y → BMRow x ∧ BMCol y) ∧
  (∀ x : A, BMInRange x → BMCol x) ∧
  (∀ x : A, BMBudget x → ¬BMRow x ∧ ¬BMCol x) ∧
  (∀ x : A, BMNeg x → ¬BMRow x ∧ ¬BMCol x) ∧
  (∀ x y : A, BMRow x → BMCol y → BMCell x y) ∧
  (∀ x : A, BMCol x → BMInRange x) ∧
  (∀ x y : A, ¬(BMBudget x ∧ BMNeg y)) ∧
  (∀ x y : A, BMNeg x → BMNeg y → x = y)

/-- The well-formedness sentence: the first-order rendering of `Spec.WF`. -/
noncomputable def wfSentence (q : Problem.Param) : (L q).Sentence :=
  fo% (∀ x, ¬(bmRow(x) ∧ bmCol(x))) ∧
    (∀ x y, bmCell(x, y) → bmRow(x) ∧ bmCol(y)) ∧
    (∀ x y, bmOne(x, y) → bmRow(x) ∧ bmCol(y)) ∧
    (∀ x, bmInRange(x) → bmCol(x)) ∧
    (∀ x, bmBudget(x) → ¬bmRow(x) ∧ ¬bmCol(x)) ∧
    (∀ x, bmNeg(x) → ¬bmRow(x) ∧ ¬bmCol(x)) ∧
    (∀ x y, bmRow(x) → bmCol(y) → bmCell(x, y)) ∧
    (∀ x, bmCol(x) → bmInRange(x)) ∧
    (∀ x y, ¬(bmBudget(x) ∧ bmNeg(y))) ∧
    (∀ x y, bmNeg(x) → bmNeg(y) → x ≐ y)

/-- The well-formed structures: those satisfying `Spec.wfSentence`. -/
noncomputable def wellFormed (q : Problem.Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

private theorem realize_wfSentence (q : Problem.Param) (A : Type)
    [Language.bmcf.Structure A] : A ⊨ wfSentence q ↔ WF A := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_rel₁, Formula.realize_rel₂,
    Formula.realize_not, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr, WF, BMRow, BMCol, BMCell, BMOne, BMInRange,
    BMBudget, BMNeg]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    exact ⟨fun x => h1 fun _ => x, fun x y => h2 ![x, y], fun x y => h3 ![x, y],
      fun x => h4 fun _ => x, fun x => h5 fun _ => x, fun x => h6 fun _ => x,
      fun x y => h7 ![x, y], fun x => h8 fun _ => x, fun x y => h9 ![x, y],
      fun x y => h10 ![x, y]⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    exact ⟨fun i => h1 (i 0), fun i => h2 (i 0) (i 1), fun i => h3 (i 0) (i 1),
      fun i => h4 (i 0), fun i => h5 (i 0), fun i => h6 (i 0), fun i => h7 (i 0) (i 1),
      fun i => h8 (i 0), fun i => h9 (i 0) (i 1), fun i => h10 (i 0) (i 1)⟩

/-! ### Structures presenting a concrete instance -/

section Bridge

open Finset

private theorem length_filter_eq_card {α : Type*} (l : List α) (f : α → Bool) :
    (l.filter f).length = (univ.filter fun i : Fin l.length => f l[i] = true).card := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [Finset.card_filter] at ih ⊢
    change _ = ∑ i : Fin (l.length + 1), if f (x :: l)[(i : ℕ)] = true then 1 else 0
    rw [Fin.sum_univ_succ]
    have h : ∀ i : Fin l.length, (x :: l)[((Fin.succ i : Fin (l.length + 1)) : ℕ)] = l[i] :=
      fun i => by simp
    simp only [h]
    have h0 : (x :: l)[((0 : Fin (l.length + 1)) : ℕ)] = x := by simp
    rw [h0, ← ih, List.filter_cons]
    split <;> simp [Nat.add_comm]

private theorem ncard_setOf_range {A α : Type} [Fintype α] (f : α → A)
    (hf : Function.Injective f) (R P : A → Prop) (hR : ∀ x, R x ↔ x ∈ Set.range f)
    (Q : α → Prop) [DecidablePred Q] (hQ : ∀ a, P (f a) ↔ Q a) :
    {x | R x ∧ P x}.ncard = (univ.filter Q).card := by
  have h : {x | R x ∧ P x} = f '' ↑(univ.filter Q) := by
    ext x
    simp only [Set.mem_ofPred_eq, hR, coe_filter, mem_univ, true_and, Set.mem_image]
    constructor
    · rintro ⟨⟨a, rfl⟩, hp⟩
      exact ⟨a, (hQ a).mp hp, rfl⟩
    · rintro ⟨a, hq, rfl⟩
      exact ⟨⟨a, rfl⟩, (hQ a).mpr hq⟩
  rw [h, Set.ncard_image_of_injective _ hf, Set.ncard_coe_finset]

private theorem bne_decide_iff (b : Bool) (P : Prop) [Decidable P] :
    ((b != decide P) = true) ↔ Xor (b = true) P := by
  cases b <;> by_cases hP : P <;> simp [hP, xor_iff_iff_not]

variable {A : Type} [Language.bmcf.Structure A]

/-- A finite structure whose rows are enumerated (injectively) by `fr`, whose columns are
enumerated by `fc`, and whose entries are those of the list of rows `rows` (each of length
`N`), is a yes-instance of `p`-BMCF exactly when the concrete instance with `N` columns, the
rows `rows`, and the integer `ℓ` of the structure, is. -/
private theorem holds_iff_isYes (p : ℕ) [Finite A] (rows : List (List Bool)) (N : ℕ)
    (fr : Fin rows.length → A) (fc : Fin N → A) (hfr : Function.Injective fr)
    (hfc : Function.Injective fc) (hR : ∀ x, BMRow x ↔ x ∈ Set.range fr)
    (hC : ∀ x, BMCol x ↔ x ∈ Set.range fc) (hlen : ∀ r ∈ rows, r.length = N)
    (hone : ∀ i j, BMOne (fr i) (fc j) ↔ rows[i].getD j false = true) :
    Holds p A ↔ Problem.IsYes p ⟨N, rows, ellVal A⟩ := by
  classical
  have hRn : (Rows A).ncard = rows.length := by
    have := ncard_setOf_range fr hfr BMRow (fun _ => True) hR (fun _ => True) (fun _ => Iff.rfl)
    simpa [Rows] using this
  have hCn : (Cols A).ncard = N := by
    have := ncard_setOf_range fc hfc BMCol (fun _ => True) hC (fun _ => True) (fun _ => Iff.rfl)
    simpa [Cols] using this
  have hT : ∀ T : Finset (Fin N), (fc '' ↑T).ncard = T.card := fun T => by
    rw [Set.ncard_image_of_injective _ hfc, Set.ncard_coe_finset]
  have hw : ∀ (T : Finset (Fin N)) (i : Fin rows.length),
      weight (fc '' ↑T) (fr i) = Problem.flippedWeight T rows[i] := fun T i => by
    unfold weight Problem.flippedWeight
    refine ncard_setOf_range fc hfc BMCol _ hC _ fun j => ?_
    rw [FlippedOne, hone, hfc.mem_set_image, Finset.mem_coe, bne_decide_iff]
  have hlight : ∀ T : Finset (Fin N),
      (lightRows (fc '' ↑T)).ncard = Problem.numLightRows T rows := fun T => by
    unfold lightRows Problem.numLightRows
    rw [length_filter_eq_card]
    refine ncard_setOf_range fr hfr BMRow _ hR _ fun i => ?_
    rw [hw, hT, decide_eq_true_eq]
  simp only [Holds, Problem.IsYes, Problem.Instance.WellFormed, hCn, hRn]
  constructor
  · rintro ⟨-, hle, T, hTC, hTl, hcnt⟩
    let T0 : Finset (Fin N) := univ.filter fun j => fc j ∈ T
    have hT0 : fc '' ↑T0 = T := by
      ext x
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact (Finset.mem_filter.mp hj).2
      · intro hx
        obtain ⟨j, rfl⟩ := (hC x).mp (hTC hx)
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
    rw [← hT0] at hTl hcnt
    rw [hT] at hTl
    rw [hlight] at hcnt
    exact ⟨hlen, hle, T0, hTl, hcnt⟩
  · rintro ⟨-, hle, T, hTl, hcnt⟩
    refine ⟨inferInstance, hle, fc '' ↑T, ?_, ?_, ?_⟩
    · rintro x ⟨j, -, rfl⟩
      exact (hC _).mpr ⟨j, rfl⟩
    · rw [hT]
      exact hTl
    · rw [hlight]
      exact hcnt

end Bridge

/-! ### The encoding -/

/-- The length of the longest row (`0` when there is no row). -/
def maxLen (rows : List (List Bool)) : ℕ := (rows.map List.length).foldr max 0

/-- The declared number of columns `n`, capped by the size of the instance. -/
def capCols (I : Problem.Instance) : ℕ := min I.numCols (Problem.size I)

/-- The number of column elements of the encoding: enough for every entry of every row, and
for the capped number of columns. -/
def numColsEnc (I : Problem.Instance) : ℕ := max (maxLen I.rows) (capCols I)

/-- The number of `budget` elements of the encoding: `0` when `ℓ < 0`, `min ℓ n'` when
`0 ≤ ℓ ≤ n`, and `n' + 1` when `ℓ > n`, where `n'` is the capped number of columns
`Spec.capCols`. -/
def budgetEnc (I : Problem.Instance) : ℕ :=
  if I.ell < 0 then 0
  else if I.ell ≤ (I.numCols : ℤ) then min I.ell.toNat (capCols I) else capCols I + 1

/-- The number of spare elements: one per bit of `n` and of `ℓ` in `Problem.size`, plus the
`budget` elements. -/
def numSpare (I : Problem.Instance) : ℕ :=
  Nat.size I.numCols + Problem.intBits I.ell + budgetEnc I

/-- The universe of the encoding of an instance: the rows, the columns, and the spare
elements. -/
abbrev Univ (I : Problem.Instance) : Type :=
  Fin I.rows.length ⊕ Fin (numColsEnc I) ⊕ Fin (numSpare I)

/-- The encoder: row `i` is `Sum.inl i`, column `j` is `Sum.inr (Sum.inl j)`, and the spare
elements are `Sum.inr (Sum.inr k)`. Row `i` has an entry in column `j` when `j` is below its
length, the entry being `1` when the `j`-th Boolean of the row is `true`; column `j` is in
range when `j < n`; the spare elements `k < budgetEnc I` are `budget` elements, and the spare
element `0` is a `neg` element when `ℓ < 0`. -/
def encRel (I : Problem.Instance) {n : ℕ} (R : Language.bmcf.Relations n) :
    (Fin n → Univ I) → Bool :=
  match n, R with
  | _, .row => fun x => match x 0 with
    | .inl _ => true
    | _ => false
  | _, .col => fun x => match x 0 with
    | .inr (.inl _) => true
    | _ => false
  | _, .cell => fun x => match x 0, x 1 with
    | .inl i, .inr (.inl j) => decide (j.val < I.rows[i].length)
    | _, _ => false
  | _, .one => fun x => match x 0, x 1 with
    | .inl i, .inr (.inl j) => I.rows[i].getD j.val false
    | _, _ => false
  | _, .inRange => fun x => match x 0 with
    | .inr (.inl j) => decide (j.val < I.numCols)
    | _ => false
  | _, .budget => fun x => match x 0 with
    | .inr (.inr k) => decide (k.val < budgetEnc I)
    | _ => false
  | _, .neg => fun x => match x 0 with
    | .inr (.inr k) => decide (I.ell < 0 ∧ k.val = 0)
    | _ => false

private theorem le_maxLen (rows : List (List Bool)) : ∀ r ∈ rows, r.length ≤ maxLen rows := by
  induction rows with
  | nil => simp
  | cons x l ih =>
    intro r hr
    simp only [maxLen, List.map_cons, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp hr with rfl | hr
    · exact le_max_left _ _
    · exact le_trans (ih r hr) (le_max_right _ _)

private theorem maxLen_le_sum (rows : List (List Bool)) :
    maxLen rows ≤ (rows.map List.length).sum := by
  induction rows with
  | nil => simp [maxLen]
  | cons x l ih =>
    simp only [maxLen, List.map_cons, List.foldr_cons, List.sum_cons] at ih ⊢
    omega

private theorem sum_le_mul_maxLen (rows : List (List Bool)) :
    (rows.map List.length).sum ≤ rows.length * maxLen rows := by
  have h := List.sum_le_length_nsmul (rows.map List.length) (maxLen rows) (by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    exact le_maxLen rows r hr)
  simpa using h

private theorem budgetEnc_le (I : Problem.Instance) : budgetEnc I ≤ capCols I + 1 := by
  unfold budgetEnc
  split
  · omega
  · split <;> omega

private theorem card_univ (I : Problem.Instance) :
    Nat.card (Univ I) = I.rows.length + numColsEnc I + numSpare I := by
  simp [Nat.card_eq_fintype_card, Fintype.card_sum, Nat.add_assoc]

/-- The encoding of concrete instances by structures of the vocabulary (see `Spec.encRel`),
with the size of `Problem.lean`. -/
def encoding (_q : Problem.Param) : Encoding (L _q) Problem.Instance where
  size := Problem.size
  Univ := Univ
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun I {_} R => encRel I R
  card_le := Encoding.linear_bound (c := 3) fun I => by
    rw [card_univ]
    have h1 := maxLen_le_sum I.rows
    have h2 := budgetEnc_le I
    have h3 : capCols I ≤ Problem.size I := min_le_right _ _
    have h4 : numColsEnc I ≤ Problem.size I := by
      unfold numColsEnc
      unfold Problem.size at h3 ⊢
      omega
    unfold numSpare
    unfold Problem.size at h3 h4 ⊢
    omega
  le_card := ⟨1, 2, fun I => by
    rw [card_univ]
    have h1 := sum_le_mul_maxLen I.rows
    have h2 : maxLen I.rows ≤ numColsEnc I := le_max_left _ _
    have h3 : I.rows.length * maxLen I.rows ≤
        (I.rows.length + numColsEnc I + numSpare I) *
          (I.rows.length + numColsEnc I + numSpare I) :=
      Nat.mul_le_mul (by omega) (by omega)
    unfold numSpare at h3 ⊢
    unfold Problem.size
    nlinarith⟩

theorem encoding_size (q : Problem.Param) : (encoding q).size = Problem.size := rfl

/-! ### Faithfulness -/

section Faithful

/-- The structure the encoder puts on `Spec.Univ I` (the same for every `p`). -/
abbrev univStr (I : Problem.Instance) : Language.bmcf.Structure (Univ I) where
  funMap f := isEmptyElim f
  RelMap R x := encRel I R x = true

attribute [local instance] univStr

variable (I : Problem.Instance)

private theorem univ_relMap {n : ℕ} (R : Language.bmcf.Relations n) (x : Fin n → Univ I) :
    RelMap R x ↔ encRel I R x = true := Iff.rfl

private theorem enc_row (x : Univ I) : BMRow x ↔ x ∈ Set.range Sum.inl := by
  rcases x with i | j | k <;> simp [BMRow, univ_relMap, encRel]

private theorem enc_col (x : Univ I) :
    BMCol x ↔ x ∈ Set.range (fun j : Fin (numColsEnc I) => (Sum.inr (Sum.inl j) : Univ I)) := by
  rcases x with i | j | k <;> simp [BMCol, univ_relMap, encRel]

private theorem enc_one (i : Fin I.rows.length) (j : Fin (numColsEnc I)) :
    BMOne (Sum.inl i : Univ I) (Sum.inr (Sum.inl j)) ↔ I.rows[i].getD j false = true := by
  simp [BMOne, univ_relMap, encRel]

private theorem enc_cell (i : Fin I.rows.length) (j : Fin (numColsEnc I)) :
    BMCell (Sum.inl i : Univ I) (Sum.inr (Sum.inl j)) ↔ j.val < I.rows[i].length := by
  simp [BMCell, univ_relMap, encRel]

private theorem enc_inRange (j : Fin (numColsEnc I)) :
    BMInRange (Sum.inr (Sum.inl j) : Univ I) ↔ j.val < I.numCols := by
  simp [BMInRange, univ_relMap, encRel]

private theorem enc_budget_ncard : {x : Univ I | BMBudget x}.ncard = budgetEnc I := by
  have hle : budgetEnc I ≤ numSpare I := by unfold numSpare; omega
  have h := ncard_setOf_range
    (fun k : Fin (budgetEnc I) => (Sum.inr (Sum.inr (Fin.castLE hle k)) : Univ I))
    (fun a b hab => by simpa using hab) BMBudget (fun _ => True) ?_ (fun _ => True)
    (fun _ => Iff.rfl)
  · simpa using h
  · intro x
    rcases x with i | j | k
    · simp [BMBudget, univ_relMap, encRel]
    · simp [BMBudget, univ_relMap, encRel]
    · simp only [BMBudget, univ_relMap, encRel, Matrix.cons_val_zero, decide_eq_true_eq,
        Set.mem_range, Sum.inr.injEq]
      constructor
      · intro hk
        exact ⟨⟨k, hk⟩, rfl⟩
      · rintro ⟨y, rfl⟩
        exact y.2

private theorem enc_neg_ncard :
    {x : Univ I | BMNeg x}.ncard = if I.ell < 0 then 1 else 0 := by
  split_ifs with h
  · have h0 : 0 < numSpare I := by unfold numSpare Problem.intBits; omega
    have hs : {x : Univ I | BMNeg x} = {Sum.inr (Sum.inr ⟨0, h0⟩)} := by
      ext x
      rcases x with i | j | k <;> simp [BMNeg, univ_relMap, encRel, h, Fin.ext_iff]
    rw [hs, Set.ncard_singleton]
  · have hs : {x : Univ I | BMNeg x} = ∅ := by
      ext x
      rcases x with i | j | k <;> simp [BMNeg, univ_relMap, encRel, h]
    rw [hs, Set.ncard_empty]

private theorem enc_ellVal :
    ellVal (Univ I) = if I.ell < 0 then -1 else (budgetEnc I : ℤ) := by
  unfold ellVal
  rw [enc_budget_ncard, enc_neg_ncard]
  unfold budgetEnc
  split_ifs <;> simp

private theorem maxLen_le {rows : List (List Bool)} {k : ℕ} (h : ∀ r ∈ rows, r.length ≤ k) :
    maxLen rows ≤ k := by
  induction rows with
  | nil => simp [maxLen]
  | cons x l ih =>
    simp only [maxLen, List.map_cons, List.foldr_cons] at ih ⊢
    exact max_le (h x (by simp)) (ih fun r hr => h r (by simp [hr]))

private theorem length_lt_size {r : List Bool} (hr : r ∈ I.rows) : r.length < Problem.size I := by
  have h1 := le_maxLen I.rows r hr
  have h2 := maxLen_le_sum I.rows
  unfold Problem.size Problem.intBits
  omega

private theorem budgetEnc_of_neg (h : I.ell < 0) : budgetEnc I = 0 := by
  simp [budgetEnc, h]

private theorem wf_lengths (hwf : I.WellFormed) :
    (∀ r ∈ I.rows, r.length = numColsEnc I) ∧ numColsEnc I ≤ I.numCols := by
  rcases I.rows.eq_nil_or_concat' with hnil | ⟨l, r0, hr0⟩
  · refine ⟨by simp [hnil], ?_⟩
    simp only [numColsEnc, capCols, hnil, maxLen, List.map_nil, List.foldr_nil]
    omega
  · have hr0m : r0 ∈ I.rows := by simp [hr0]
    have hn : numColsEnc I = I.numCols := by
      have h1 : maxLen I.rows = I.numCols :=
        le_antisymm (maxLen_le fun r hr => (hwf r hr).le)
          ((hwf r0 hr0m).symm ▸ le_maxLen I.rows r0 hr0m)
      have h2 := length_lt_size I hr0m
      rw [hwf r0 hr0m] at h2
      simp only [numColsEnc, capCols, h1]
      omega
    exact ⟨fun r hr => (hwf r hr).trans hn.symm, hn.le⟩

private theorem wf_enc (hlen : ∀ r ∈ I.rows, r.length = numColsEnc I)
    (hcn : numColsEnc I ≤ I.numCols) : WF (Univ I) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rcases x with i | j | k <;> simp [BMRow, BMCol, univ_relMap, encRel]
  · intro x y
    rcases x with i | j | k <;> rcases y with i' | j' | k' <;>
      simp [BMRow, BMCol, BMCell, univ_relMap, encRel]
  · intro x y
    rcases x with i | j | k <;> rcases y with i' | j' | k' <;>
      simp [BMRow, BMCol, BMOne, univ_relMap, encRel]
  · intro x
    rcases x with i | j | k <;> simp [BMInRange, BMCol, univ_relMap, encRel]
  · intro x
    rcases x with i | j | k <;> simp [BMBudget, BMRow, BMCol, univ_relMap, encRel]
  · intro x
    rcases x with i | j | k <;> simp [BMNeg, BMRow, BMCol, univ_relMap, encRel]
  · intro x y hx hy
    rcases x with i | j | k <;> rcases y with i' | j' | k' <;>
      simp [BMRow, BMCol, BMCell, univ_relMap, encRel] at hx hy ⊢
    have h : I.rows[(i : ℕ)].length = numColsEnc I := hlen _ (by simp)
    rw [h]
    exact j'.2
  · intro x hx
    rcases x with i | j | k <;> simp [BMCol, BMInRange, univ_relMap, encRel] at hx ⊢
    omega
  · intro x y ⟨hx, hy⟩
    rcases x with i | j | k <;> rcases y with i' | j' | k' <;>
      simp [BMBudget, BMNeg, univ_relMap, encRel] at hx hy
    rw [budgetEnc_of_neg I hy.1] at hx
    exact Nat.not_lt_zero _ hx
  · intro x y hx hy
    rcases x with i | j | k <;> rcases y with i' | j' | k' <;>
      simp [BMNeg, univ_relMap, encRel] at hx hy ⊢
    exact Fin.ext (hx.2.trans hy.2.symm)

private theorem wellFormed_of_wf (h : WF (Univ I)) : I.WellFormed := by
  obtain ⟨-, -, -, -, -, -, hrect, hrange, -, -⟩ := h
  have hcn : numColsEnc I ≤ I.numCols := by
    rcases Nat.eq_zero_or_pos (numColsEnc I) with h0 | h0
    · omega
    · have := hrange (Sum.inr (Sum.inl ⟨numColsEnc I - 1, by omega⟩))
      simp [BMCol, BMInRange, univ_relMap, encRel] at this
      omega
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
  have hle : I.rows[i].length ≤ numColsEnc I :=
    le_trans (le_maxLen I.rows _ hr) (le_max_left _ _)
  have hge : numColsEnc I ≤ I.rows[i].length := by
    rcases Nat.eq_zero_or_pos (numColsEnc I) with h0 | h0
    · omega
    · have := hrect (Sum.inl ⟨i, hi⟩) (Sum.inr (Sum.inl ⟨numColsEnc I - 1, by omega⟩))
      simp [BMRow, BMCol, BMCell, univ_relMap, encRel] at this
      omega
  have hsize := length_lt_size I hr
  have hcap : capCols I ≤ numColsEnc I := le_max_right _ _
  unfold capCols at hcap
  omega

private theorem isYes_nil (p n : ℕ) (ℓ : ℤ) :
    Problem.IsYes p ⟨n, [], ℓ⟩ ↔ 0 ≤ ℓ ∧ ℓ ≤ n := by
  constructor
  · rintro ⟨-, hle, T, hT, -⟩
    exact ⟨le_trans (by positivity) hT, hle⟩
  · rintro ⟨h0, hle⟩
    exact ⟨by simp [Problem.Instance.WellFormed], hle, ∅, by simpa using h0, by simp⟩

private theorem not_isYes_of_neg (p n : ℕ) (rows : List (List Bool)) {ℓ : ℤ} (h : ℓ < 0) :
    ¬Problem.IsYes p ⟨n, rows, ℓ⟩ := by
  rintro ⟨-, -, T, hT, -⟩
  have : (0 : ℤ) ≤ T.card := by positivity
  simp only at hT
  omega

private theorem not_isYes_of_gt (p n : ℕ) (rows : List (List Bool)) {ℓ : ℤ} (h : (n : ℤ) < ℓ) :
    ¬Problem.IsYes p ⟨n, rows, ℓ⟩ := by
  rintro ⟨-, hle, -⟩
  simp only at hle
  omega

private theorem isYes_enc (p : ℕ) (hwf : I.WellFormed) :
    Problem.IsYes p I ↔
      Problem.IsYes p ⟨numColsEnc I, I.rows, if I.ell < 0 then -1 else (budgetEnc I : ℤ)⟩ := by
  obtain ⟨hlen, hcn⟩ := wf_lengths I hwf
  rcases I.rows.eq_nil_or_concat' with hnil | ⟨l, r0, hr0⟩
  · obtain ⟨n, rows, ℓ⟩ := I
    simp only at hnil
    subst hnil
    rw [isYes_nil, isYes_nil]
    simp only [numColsEnc, budgetEnc, capCols, maxLen, List.map_nil, List.foldr_nil] at hcn ⊢
    split_ifs with h1 h2 <;> omega
  · have hr0m : r0 ∈ I.rows := by simp [hr0]
    have hn : numColsEnc I = I.numCols := le_antisymm hcn (by
      rw [← hwf r0 hr0m, hlen r0 hr0m])
    have hsize := length_lt_size I hr0m
    rw [hwf r0 hr0m] at hsize
    have hcap : capCols I = I.numCols := by unfold capCols; omega
    obtain ⟨n, rows, ℓ⟩ := I
    simp only at hn hcap hsize ⊢
    rw [hn]
    by_cases h1 : ℓ < 0
    · simp only [h1, ite_true]
      exact iff_of_false (not_isYes_of_neg _ _ _ h1) (not_isYes_of_neg _ _ _ (by norm_num))
    · simp only [h1, ite_false]
      by_cases h2 : ℓ ≤ n
      · have : (budgetEnc ⟨n, rows, ℓ⟩ : ℤ) = ℓ := by
          simp only [budgetEnc, h1, h2, ite_false, ite_true, hcap]
          omega
        rw [this]
      · have : (budgetEnc ⟨n, rows, ℓ⟩ : ℤ) = n + 1 := by
          simp only [budgetEnc, h1, h2, ite_false, hcap]
          push_cast
          ring
        rw [this]
        exact iff_of_false (not_isYes_of_gt _ _ _ (by omega)) (not_isYes_of_gt _ _ _ (by omega))

end Faithful

/-- The encoding is faithful: an instance is a yes-instance of `p`-BMCF exactly when its
encoding is well formed and a yes-instance of `Spec.problem`. -/
theorem faithful (q : Problem.Param) :
    (encoding q).Faithful (Problem.IsYes q) (wellFormed q ⊓ problem q) := by
  intro I
  let _ := univStr I
  change Problem.IsYes q I ↔ (Univ I ⊨ wfSentence q) ∧ Holds q (Univ I)
  rw [realize_wfSentence]
  by_cases hwf : I.WellFormed
  · obtain ⟨hlen, hcn⟩ := wf_lengths I hwf
    have hW := wf_enc I hlen hcn
    rw [holds_iff_isYes q I.rows (numColsEnc I) Sum.inl (fun j => Sum.inr (Sum.inl j))
      Sum.inl_injective (fun a b h => by simpa using h) (enc_row I) (enc_col I) hlen
      (enc_one I), enc_ellVal]
    exact (isYes_enc I q hwf).trans ⟨fun h => ⟨hW, h⟩, And.right⟩
  · exact iff_of_false (fun h => hwf h.1) (fun h => hwf (wellFormed_of_wf I h.1))

/-! ### The decoding -/

section Decoder

variable (S : FinPresentation Language.bmcf)

/-- The row elements of a presented structure, in increasing order. -/
def decRowIdx : List (Fin S.card) :=
  (List.finRange S.card).filter fun x => S.relBool bmRow ![x]

/-- The column elements of a presented structure, in increasing order. -/
def decColIdx : List (Fin S.card) :=
  (List.finRange S.card).filter fun x => S.relBool bmCol ![x]

/-- The rows of the decoded matrix: for each row element, its `one` entries along the column
elements. -/
def decRows : List (List Bool) :=
  (decRowIdx S).map fun r => (decColIdx S).map fun c => S.relBool bmOne ![r, c]

/-- The decoded integer `ℓ`: the number of `budget` elements minus the number of `neg`
elements. -/
def decEll : ℤ :=
  ((Finset.univ.filter fun x => S.relBool bmBudget ![x] = true).card : ℤ) -
    ((Finset.univ.filter fun x => S.relBool bmNeg ![x] = true).card : ℤ)

/-- The decoder: the instance whose number of columns is the number of column elements, whose
rows are read off `one` along the row and column elements (each in increasing order), and
whose `ℓ` is the number of `budget` elements minus the number of `neg` elements. -/
def decode : Option Problem.Instance :=
  some ⟨(decColIdx S).length, decRows S, decEll S⟩

private theorem mem_decRowIdx (x : Fin S.card) : x ∈ decRowIdx S ↔ BMRow x := by
  simp [decRowIdx, BMRow]

private theorem mem_decColIdx (x : Fin S.card) : x ∈ decColIdx S ↔ BMCol x := by
  simp [decColIdx, BMCol]

private theorem nodup_decRowIdx : (decRowIdx S).Nodup :=
  (List.nodup_finRange _).filter _

private theorem nodup_decColIdx : (decColIdx S).Nodup :=
  (List.nodup_finRange _).filter _

private theorem ncard_filter_fin (P : Fin S.card → Bool) :
    {x : Fin S.card | P x = true}.ncard = (Finset.univ.filter fun x => P x = true).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp

private theorem decode_sound (q : Problem.Param) (i : Problem.Instance) (hi : i ∈ decode S) :
    Problem.IsYes q i ↔ problem q (Fin S.card) := by
  rw [decode, Option.mem_def, Option.some.injEq] at hi
  subst hi
  have hlenR : (decRows S).length = (decRowIdx S).length := by simp [decRows]
  have hell : ellVal (Fin S.card) = decEll S := by
    unfold ellVal decEll
    rw [← ncard_filter_fin, ← ncard_filter_fin]
    rfl
  have key := holds_iff_isYes (A := Fin S.card) q (decRows S) (decColIdx S).length
    (fun i => (decRowIdx S)[i.val]'(hlenR ▸ i.2)) (fun j => (decColIdx S)[j.val]'j.2)
    (fun a b h => Fin.ext ((nodup_decRowIdx S).getElem_inj_iff.mp h))
    (fun a b h => Fin.ext ((nodup_decColIdx S).getElem_inj_iff.mp h))
    (fun x => by
      rw [← mem_decRowIdx, List.mem_iff_getElem]
      constructor
      · rintro ⟨n, hn, rfl⟩
        exact ⟨⟨n, hlenR ▸ hn⟩, rfl⟩
      · rintro ⟨⟨n, hn⟩, rfl⟩
        exact ⟨n, _, rfl⟩)
    (fun x => by
      rw [← mem_decColIdx, List.mem_iff_getElem]
      constructor
      · rintro ⟨n, hn, rfl⟩
        exact ⟨⟨n, hn⟩, rfl⟩
      · rintro ⟨⟨n, hn⟩, rfl⟩
        exact ⟨n, _, rfl⟩)
    (fun r hr => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hr
      simp)
    (fun i j => by
      have h1 : (decRows S)[i] = (decColIdx S).map
          (fun c => S.relBool bmOne ![(decRowIdx S)[i.val]'(hlenR ▸ i.2), c]) := by
        exact List.getElem_map _
      rw [h1, List.getD_eq_getElem _ _ (by simp), List.getElem_map]
      simp [BMOne])
  rw [hell] at key
  exact key.symm

/-- The computable decoding of structures into concrete instances (it decodes every
presented structure, well formed or not). -/
def decoding (q : Problem.Param) :
    Decoding (L q) (wellFormed q) (Problem.IsYes q) (problem q) where
  dec := decode
  sound := fun S => decode_sound S q
  total := fun _ _ _ => rfl

end Decoder

end Spec

/-- Proposition 9.1 of the paper: for every `p ≥ 0`, `p`-BMCF, restricted to well-formed
structures, is NP-complete. -/
def MainStatement : Prop :=
  ∀ q, DescriptiveComplexity.NP.Complete (Spec.wellFormed q ⊓ Spec.problem q)
