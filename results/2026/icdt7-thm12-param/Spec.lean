import Problem
import DescriptiveComplexity.Vocabulary
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Counting.Class
import DescriptiveComplexity.Counting.Encoding
import DescriptiveComplexity.Counting.Restrict

/-!
# `EXP⟨r, e^k_top⟩` with `k` fixed, on `{0,1}`-matrices, as a counting problem on structures

The problems of `Problem.lean` (Theorem 12 of Standke, Tziavelis, Gatterbauer, Kimelfeld,
ICDT 2026, first claim, `k` a parameter), stated with the library: a vocabulary, a counting
problem on finite structures, a first-order well-formedness sentence, a faithful encoding of
the concrete instances, a computable decoding of the well-formed structures, and the claim
`MainStatement`.

A matrix `M ∈ {0,1}^{n×m}` with a row number `i` is the structure whose universe is the
disjoint union of the `n` rows and the `m` columns, with

* `row a`, `col a`: `a` is a row, a column;
* `rowLt a b`: rows `a` and `b`, `a` of smaller index than `b`;
* `colLt a b`: columns `a` and `b`, `a` to the left of `b`;
* `one a c`: the entry of `M` at row `a` and column `c` is `1`;
* `upto a`: the row `a` is one of the rows `1, …, i`; the row number `i` is the size of this
  marked set (a unary encoding).

The uniform distribution on `{0, 1}^m` is determined by the columns and is not stored. An
ill-formed instance (rows of different lengths, or a row number outside `{1, …, n}`, whose
count is `0`) is encoded with `Problem.size x` extra elements that are neither rows nor
columns, so that its structure is not well-formed.

The problem on structures (`problem`) is the count `∑_{u ∈ {0,1}^m} (1 + e^k_top(i, r(M ∘ u)))`
read directly off the structure; `wfSentence` cuts out the structures that represent
instances; `faithful` and `decoding` relate it to `Problem.count` in both directions.
-/

namespace FirstOrder

namespace Language

/-- The relational language of `{0,1}`-matrices with a selected row: rows and columns, their
index orders, the entries equal to `1`, and the marked set of the rows `1, …, i`. -/
fo_language rankedMatrix with rm where
  /-- `row a`: `a` is a row of the matrix. -/
  row : 1
  /-- `col a`: `a` is a column of the matrix. -/
  col : 1
  /-- `rowLt a b`: `a` and `b` are rows, and `a` has a smaller index than `b`. -/
  rowLt : 2
  /-- `colLt a b`: `a` and `b` are columns, and `a` has a smaller index than `b`. -/
  colLt : 2
  /-- `one a c`: the entry at row `a` and column `c` is `1`. -/
  one : 2
  /-- `upto a`: `a` is one of the rows `1, …, i`, where `i` is the selected row number. -/
  upto : 1

end Language

end FirstOrder

open FirstOrder Language Structure DescriptiveComplexity

namespace Spec

fo_predicates Language.rankedMatrix rm

/-- The vocabulary: the same for every value of the fixed part. -/
abbrev L (_q : Problem.Param) : Language := Language.rankedMatrix

instance (q : Problem.Param) : (L q).IsRelational :=
  inferInstanceAs (Language.rankedMatrix.IsRelational)

/-! ## The problem on structures -/

section Semantics

variable {A : Type} [Language.rankedMatrix.Structure A]

/-- The columns of a structure. -/
abbrev Cols (A : Type) [Language.rankedMatrix.Structure A] : Type := {c : A // RMCol c}

/-- A weight vector `u ∈ {0, 1}^m`: a weight in `{0, 1}` (`true` for `1`) for each column. -/
abbrev Weights (A : Type) [Language.rankedMatrix.Structure A] : Type := Cols A → Bool

/-- The entry of `M ∘ u` at row `a` and column `c` is `1`: the entry of `M` is `1` and the
weight of the column is `1`. -/
def WOne (u : Weights A) (a : A) (c : Cols A) : Prop := RMOne a c.1 ∧ u c = true

/-- The order that defines the ranking function `r`, before tie-breaking, on the rows `a` and
`b` of `M ∘ u` (all entries in `{0, 1}`): `a` comes strictly before `b`.

* `r^asc_Max`: the maximum of `a` is smaller than that of `b`, that is, `a` has no `1` and `b`
  has a `1`;
* `r_Sum`: `a` has fewer `1`s than `b`;
* `r_Lex`: at the first column where the two rows differ, `a` has `0` and `b` has `1`. -/
def StrictlyBefore : Problem.RankingFunction → Weights A → A → A → Prop
  | .maxAsc, u, a, b => (¬∃ c, WOne u a c) ∧ ∃ c, WOne u b c
  | .sum, u, a, b => Nat.card {c // WOne u a c} < Nat.card {c // WOne u b c}
  | .lex, u, a, b =>
      ∃ c, ¬WOne u a c ∧ WOne u b c ∧ ∀ c', RMColLt c'.1 c.1 → (WOne u a c' ↔ WOne u b c')

/-- The row `a` precedes the row `b` in the ranking `r(M ∘ u)`: it comes strictly before it, or
the two are tied and `a` has the smaller index. -/
def Precedes (r : Problem.RankingFunction) (u : Weights A) (a b : A) : Prop :=
  StrictlyBefore r u a b ∨ (¬StrictlyBefore r u a b ∧ ¬StrictlyBefore r u b a ∧ RMRowLt a b)

/-- The selected row `i`: the last of the marked rows `1, …, i`. -/
def IsTarget (t : A) : Prop := RMUpto t ∧ ∀ a, RMUpto a → a = t ∨ RMRowLt a t

/-- The selected row is among the first `k` rows of the ranking `r(M ∘ u)`: fewer than `k`
rows precede it. -/
def InTop (r : Problem.RankingFunction) (k : ℕ) (u : Weights A) : Prop :=
  ∃ t, IsTarget t ∧ Nat.card {a // RMRow a ∧ Precedes r u a t} < k

variable (A) in
open Classical in
/-- The count `∑_{u ∈ {0,1}^m} (1 + e^k_top(i, r(M ∘ u)))`, with `e^k_top(i, π) =
1_{π(i) ≤ k} − 1_{π₀(i) ≤ k}` and `π₀ = r(M) = r(M ∘ (1, …, 1))`: the number of weight vectors
`u` that put the selected row among the first `k`, plus `2^m` when the selected row is not among
the first `k` of the original ranking. -/
noncomputable def count (r : Problem.RankingFunction) (k : ℕ) : ℕ :=
  Nat.card {u : Weights A // InTop r k u} +
    if InTop r k (fun _ : Cols A => true) then 0 else Nat.card (Weights A)

end Semantics

section Iso

variable {A B : Type} [Language.rankedMatrix.Structure A] [Language.rankedMatrix.Structure B]
  (e : A ≃[Language.rankedMatrix] B)

include e

theorem rmRow_iso (a : A) : RMRow a ↔ RMRow (e a) := relMap_equiv₁ e _ a
theorem rmCol_iso (a : A) : RMCol a ↔ RMCol (e a) := relMap_equiv₁ e _ a
theorem rmUpto_iso (a : A) : RMUpto a ↔ RMUpto (e a) := relMap_equiv₁ e _ a
theorem rmRowLt_iso (a b : A) : RMRowLt a b ↔ RMRowLt (e a) (e b) := relMap_equiv₂ e _ a b
theorem rmColLt_iso (a b : A) : RMColLt a b ↔ RMColLt (e a) (e b) := relMap_equiv₂ e _ a b
theorem rmOne_iso (a b : A) : RMOne a b ↔ RMOne (e a) (e b) := relMap_equiv₂ e _ a b

omit e in
/-- The columns, transported along an isomorphism. -/
def colsIso (e : A ≃[Language.rankedMatrix] B) : Cols A ≃ Cols B :=
  e.toEquiv.subtypeEquiv fun a => rmCol_iso e a

omit e in
/-- The weight vectors, transported along an isomorphism. -/
def weightsIso (e : A ≃[Language.rankedMatrix] B) : Weights A ≃ Weights B :=
  (colsIso e).arrowCongr (Equiv.refl Bool)

theorem weightsIso_apply (u : Weights A) (c : Cols A) : weightsIso e u (colsIso e c) = u c := by
  simp [weightsIso]

theorem wOne_iso (u : Weights A) (a : A) (c : Cols A) :
    WOne u a c ↔ WOne (weightsIso e u) (e a) (colsIso e c) := by
  rw [WOne, WOne, weightsIso_apply, rmOne_iso e]
  rfl

theorem exists_cols_iso (p : Cols B → Prop) : (∃ c : Cols A, p (colsIso e c)) ↔ ∃ c, p c :=
  (colsIso e).surjective.exists.symm

theorem forall_cols_iso (p : Cols B → Prop) : (∀ c : Cols A, p (colsIso e c)) ↔ ∀ c, p c :=
  (colsIso e).surjective.forall.symm

theorem strictlyBefore_iso (r : Problem.RankingFunction) (u : Weights A) (a b : A) :
    StrictlyBefore r u a b ↔ StrictlyBefore r (weightsIso e u) (e a) (e b) := by
  cases r with
  | maxAsc =>
    simp only [StrictlyBefore]
    rw [← exists_cols_iso e, ← exists_cols_iso e]
    simp only [← wOne_iso e]
  | sum =>
    simp only [StrictlyBefore]
    rw [Nat.card_congr ((colsIso e).subtypeEquiv fun c => wOne_iso e u a c),
      Nat.card_congr ((colsIso e).subtypeEquiv fun c => wOne_iso e u b c)]
  | lex =>
    simp only [StrictlyBefore]
    rw [← exists_cols_iso e]
    refine exists_congr fun c => ?_
    rw [← forall_cols_iso e]
    simp only [← wOne_iso e]
    refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun c' => ?_))
    rw [show ((colsIso e c').1 = e c'.1) from rfl, show ((colsIso e c).1 = e c.1) from rfl,
      ← rmColLt_iso e]

theorem precedes_iso (r : Problem.RankingFunction) (u : Weights A) (a b : A) :
    Precedes r u a b ↔ Precedes r (weightsIso e u) (e a) (e b) := by
  simp only [Precedes, ← strictlyBefore_iso e, ← rmRowLt_iso e]

theorem isTarget_iso (t : A) : IsTarget t ↔ IsTarget (e t) := by
  simp only [IsTarget, ← rmUpto_iso e]
  refine and_congr Iff.rfl ?_
  rw [e.toEquiv.surjective.forall]
  refine forall_congr' fun a => ?_
  change _ ↔ (RMUpto (e a) → e a = e t ∨ RMRowLt (e a) (e t))
  rw [← rmUpto_iso e, ← rmRowLt_iso e, e.injective.eq_iff]

theorem inTop_iso (r : Problem.RankingFunction) (k : ℕ) (u : Weights A) :
    InTop r k u ↔ InTop r k (weightsIso e u) := by
  simp only [InTop]
  rw [e.toEquiv.surjective.exists]
  refine exists_congr fun t => ?_
  rw [isTarget_iso e]
  refine and_congr Iff.rfl ?_
  rw [Nat.card_congr (e.toEquiv.subtypeEquiv
    (q := fun b => RMRow b ∧ Precedes r (weightsIso e u) b (e t)) fun a =>
    and_congr (rmRow_iso e a) (precedes_iso e r u a t))]
  rfl

/-- The count is invariant under isomorphism. -/
theorem count_iso (r : Problem.RankingFunction) (k : ℕ) : count A r k = count B r k := by
  unfold count
  have h1 : Nat.card {u : Weights A // InTop r k u} = Nat.card {u : Weights B // InTop r k u} :=
    Nat.card_congr ((weightsIso e).subtypeEquiv fun u => inTop_iso e r k u)
  have h2 : weightsIso e (fun _ : Cols A => true) = fun _ => true := by
    funext c; simp [weightsIso]
  have h3 := inTop_iso e r k (fun _ : Cols A => true)
  rw [h2] at h3
  rw [h1, Nat.card_congr (weightsIso e)]
  by_cases h : InTop r k (fun _ : Cols A => true)
  · simp only [h, h3.mp h, ite_true]
  · simp only [h, mt h3.mpr h, ite_false]

end Iso

/-- **The problem**: on a structure, the count `∑_{u ∈ {0,1}^m} (1 + e^k_top(i, r(M ∘ u)))` for
the ranking function `r` and the number `k` of the fixed part. -/
noncomputable def problem (q : Problem.Param) : CountingProblem (L q) where
  Count := fun A _ => count A q.ranking q.k
  iso_invariant := fun e => count_iso e _ _

/-! ## Well-formedness -/

/-- Well-formedness, as a first-order sentence: every element is a row or a column and not
both; `rowLt` relates rows only and is a strict linear order on them, and so is `colLt` on
the columns; `one` relates a row to a column; the marked set `upto` is a nonempty set of rows,
closed downwards under `rowLt` (the rows `1, …, i` for some `i ≥ 1`). -/
noncomputable def wfSentence (q : Problem.Param) : (L q).Sentence :=
  (fo% ∀ x, (rmRow(x) ∨ rmCol(x)) ∧ ¬(rmRow(x) ∧ rmCol(x))) ⊓
  ((fo% ∀ x y, rmRowLt(x, y) → rmRow(x) ∧ rmRow(y)) ⊓
  ((fo% ∀ x y, rmColLt(x, y) → rmCol(x) ∧ rmCol(y)) ⊓
  ((fo% ∀ x y, rmOne(x, y) → rmRow(x) ∧ rmCol(y)) ⊓
  ((fo% ∀ x, rmUpto(x) → rmRow(x)) ⊓
  ((fo% ∀ x, ¬rmRowLt(x, x)) ⊓
  ((fo% ∀ x y z, rmRowLt(x, y) ∧ rmRowLt(y, z) → rmRowLt(x, z)) ⊓
  ((fo% ∀ x y, rmRow(x) ∧ rmRow(y) → x ≐ y ∨ rmRowLt(x, y) ∨ rmRowLt(y, x)) ⊓
  ((fo% ∀ x, ¬rmColLt(x, x)) ⊓
  ((fo% ∀ x y z, rmColLt(x, y) ∧ rmColLt(y, z) → rmColLt(x, z)) ⊓
  ((fo% ∀ x y, rmCol(x) ∧ rmCol(y) → x ≐ y ∨ rmColLt(x, y) ∨ rmColLt(y, x)) ⊓
  ((fo% ∃ x, rmUpto(x)) ⊓
  (fo% ∀ x y, rmUpto(y) ∧ rmRowLt(x, y) → rmUpto(x)))))))))))))

/-- The structures representing instances: those satisfying `wfSentence`. -/
noncomputable def wellFormed (q : Problem.Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

/-- What `wfSentence` says, as a conjunction of statements on the structure. -/
def WF (A : Type) [Language.rankedMatrix.Structure A] : Prop :=
  (∀ a : A, (RMRow a ∨ RMCol a) ∧ ¬(RMRow a ∧ RMCol a)) ∧
  (∀ a b : A, RMRowLt a b → RMRow a ∧ RMRow b) ∧
  (∀ a b : A, RMColLt a b → RMCol a ∧ RMCol b) ∧
  (∀ a b : A, RMOne a b → RMRow a ∧ RMCol b) ∧
  (∀ a : A, RMUpto a → RMRow a) ∧
  (∀ a : A, ¬RMRowLt a a) ∧
  (∀ a b c : A, RMRowLt a b ∧ RMRowLt b c → RMRowLt a c) ∧
  (∀ a b : A, RMRow a ∧ RMRow b → a = b ∨ RMRowLt a b ∨ RMRowLt b a) ∧
  (∀ a : A, ¬RMColLt a a) ∧
  (∀ a b c : A, RMColLt a b ∧ RMColLt b c → RMColLt a c) ∧
  (∀ a b : A, RMCol a ∧ RMCol b → a = b ∨ RMColLt a b ∨ RMColLt b a) ∧
  (∃ a : A, RMUpto a) ∧
  (∀ a b : A, RMUpto b ∧ RMRowLt a b → RMUpto a)

/-- The meaning of `wfSentence`. -/
theorem realize_wfSentence (q : Problem.Param) (A : Type) [Language.rankedMatrix.Structure A] :
    A ⊨ wfSentence q ↔ WF A := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, Formula.realize_not, Formula.realize_sup,
    Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_equal, Term.realize_var,
    Sum.elim_inr]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ⟨v, h12⟩, h13⟩
    exact ⟨fun a => h1 ![a], fun a b => h2 ![a, b], fun a b => h3 ![a, b],
      fun a b => h4 ![a, b], fun a => h5 ![a], fun a => h6 ![a], fun a b c => h7 ![a, b, c],
      fun a b => h8 ![a, b], fun a => h9 ![a], fun a b c => h10 ![a, b, c],
      fun a b => h11 ![a, b], ⟨v 0, h12⟩, fun a b => h13 ![a, b]⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ⟨a, h12⟩, h13⟩
    exact ⟨fun v => h1 (v 0), fun v => h2 (v 0) (v 1), fun v => h3 (v 0) (v 1),
      fun v => h4 (v 0) (v 1), fun v => h5 (v 0), fun v => h6 (v 0),
      fun v => h7 (v 0) (v 1) (v 2), fun v => h8 (v 0) (v 1), fun v => h9 (v 0),
      fun v => h10 (v 0) (v 1) (v 2), fun v => h11 (v 0) (v 1), ⟨![a], h12⟩,
      fun v => h13 (v 0) (v 1)⟩

/-! ## The concrete count, column by column -/

section FinLevel

variable {m : ℕ}

/-- The row of rationals with entries `1` where `f` is `true` and `0` elsewhere. -/
def vec (f : Fin m → Bool) : List ℚ := List.ofFn fun c => if f c then (1 : ℚ) else 0

/-- The order that defines `r`, on two `{0,1}`-rows given by their entries `f` and `g`. -/
def SbFin : Problem.RankingFunction → (Fin m → Bool) → (Fin m → Bool) → Prop
  | .maxAsc, f, g => (∀ c, f c = false) ∧ ∃ c, g c = true
  | .sum, f, g => Fintype.card {c // f c = true} < Fintype.card {c // g c = true}
  | .lex, f, g => ∃ c, f c = false ∧ g c = true ∧ ∀ c', c' < c → f c' = g c'

theorem sum_vec (f : Fin m → Bool) : (vec f).sum = (Fintype.card {c // f c = true} : ℚ) := by
  rw [vec, List.sum_ofFn, Finset.sum_boole, Fintype.card_subtype]

theorem lex_ofFn : ∀ {m : ℕ} (f g : Fin m → ℚ),
    List.Lex (· < ·) (List.ofFn f) (List.ofFn g) ↔ ∃ c, f c < g c ∧ ∀ c', c' < c → f c' = g c'
  | 0, f, g => by simp
  | m + 1, f, g => by
    rw [List.ofFn_succ, List.ofFn_succ, List.cons_lex_cons_iff, lex_ofFn, Fin.exists_fin_succ]
    refine or_congr ?_ ?_
    · simp
    · constructor
      · rintro ⟨h0, c, hc, hlt⟩
        refine ⟨c, hc, fun c' hc' => ?_⟩
        cases c' using Fin.cases with
        | zero => exact h0
        | succ c' => exact hlt c' (Fin.succ_lt_succ_iff.mp hc')
      · rintro ⟨c, hc, hlt⟩
        exact ⟨hlt 0 (Fin.succ_pos c), c, hc, fun c' hc' => hlt c'.succ (Fin.succ_lt_succ_iff.mpr hc')⟩

theorem vec_lt_iff (a b : Bool) :
    ((if a then (1 : ℚ) else 0) < if b then 1 else 0) ↔ a = false ∧ b = true := by
  cases a <;> cases b <;> norm_num

theorem vec_eq_iff (a b : Bool) :
    ((if a then (1 : ℚ) else 0) = if b then 1 else 0) ↔ a = b := by
  cases a <;> cases b <;> norm_num

theorem mem_vec {f : Fin m → Bool} {x : ℚ} : x ∈ vec f ↔ ∃ c, (if f c then (1 : ℚ) else 0) = x :=
  List.mem_ofFn' _ _

theorem maximum_vec_le_one (f : Fin m → Bool) : (vec f).maximum ≤ ((1 : ℚ) : WithBot ℚ) := by
  refine List.maximum_le_of_forall_le fun x hx => ?_
  obtain ⟨c, rfl⟩ := mem_vec.mp hx
  split <;> norm_num

theorem maximum_vec_le_zero (f : Fin m → Bool) (hf : ∀ c, f c = false) :
    (vec f).maximum ≤ ((0 : ℚ) : WithBot ℚ) := by
  refine List.maximum_le_of_forall_le fun x hx => ?_
  obtain ⟨c, rfl⟩ := mem_vec.mp hx
  simp [hf c]

theorem le_maximum_vec (f : Fin m → Bool) (c : Fin m) :
    (((if f c then (1 : ℚ) else 0) : ℚ) : WithBot ℚ) ≤ (vec f).maximum :=
  List.le_maximum_of_mem' (mem_vec.mpr ⟨c, rfl⟩)

theorem strictlyBefore_vec (r : Problem.RankingFunction) (f g : Fin m → Bool) :
    r.strictlyBefore (vec f) (vec g) = true ↔ SbFin r f g := by
  cases r with
  | sum =>
    simp only [Problem.RankingFunction.strictlyBefore, decide_eq_true_eq, sum_vec, SbFin,
      Nat.cast_lt]
  | lex =>
    simp only [Problem.RankingFunction.strictlyBefore, decide_eq_true_eq, vec, lex_ofFn, SbFin,
      vec_lt_iff, vec_eq_iff]
    exact exists_congr fun c => and_assoc
  | maxAsc =>
    simp only [Problem.RankingFunction.strictlyBefore, decide_eq_true_eq, SbFin]
    constructor
    · intro h
      refine ⟨fun c => ?_, ?_⟩
      · by_contra hc
        have h1 := le_maximum_vec f c
        rw [Bool.not_eq_false] at hc
        simp only [hc, ite_true] at h1
        exact absurd (lt_of_le_of_lt h1 h) (not_lt.mpr (maximum_vec_le_one g))
      · by_contra hg
        have hg' : ∀ c, g c = false := fun c => by simpa using (not_exists.mp hg) c
        rcases Nat.eq_zero_or_pos m with hm | hm
        · subst hm
          simp [vec] at h
        · have h1 := le_maximum_vec f ⟨0, hm⟩
          have h2 := maximum_vec_le_zero g hg'
          have h3 : (((if f ⟨0, hm⟩ then (1 : ℚ) else 0) : ℚ) : WithBot ℚ) ≥ ((0 : ℚ) : WithBot ℚ) := by
            split <;> norm_num
          exact absurd (lt_of_lt_of_le (lt_of_le_of_lt (h3.trans h1) h) h2) (lt_irrefl _)
    · rintro ⟨hf, c, hc⟩
      have h1 := le_maximum_vec g c
      simp only [hc, ite_true] at h1
      refine lt_of_le_of_lt (maximum_vec_le_zero f hf) (lt_of_lt_of_le ?_ h1)
      exact WithBot.coe_lt_coe.mpr zero_lt_one

end FinLevel

section Ranking

variable {n m : ℕ}

/-- Precedence between the rows `j` and `i` of a `{0,1}`-matrix with entries `F`. -/
def PrecFin (r : Problem.RankingFunction) (F : Fin n → Fin m → Bool) (j i : Fin n) : Prop :=
  SbFin r (F j) (F i) ∨ (¬SbFin r (F j) (F i) ∧ ¬SbFin r (F i) (F j) ∧ j < i)

theorem length_filter_range (n : ℕ) (p : ℕ → Bool) :
    ((List.range n).filter p).length = Nat.card {j : Fin n // p j = true} := by
  rw [Nat.card_eq_fintype_card, ← List.map_coe_finRange_eq_range, List.filter_map,
    List.length_map, Fintype.card_subtype, Fin.univ_def]
  simp only [Finset.filter, Finset.card, Multiset.filter_coe, Multiset.coe_card]
  congr 1

theorem precedes_iff (r : Problem.RankingFunction) (M : Problem.QMatrix)
    (F : Fin n → Fin m → Bool) (hrow : ∀ j : Fin n, M.getD j [] = vec (F j)) (j i : Fin n) :
    Problem.precedes r M j i = true ↔ PrecFin r F j i := by
  simp only [Problem.precedes, hrow, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, PrecFin, ← strictlyBefore_vec, Bool.not_eq_true, Fin.lt_def, and_assoc]

theorem ranking_le_iff (r : Problem.RankingFunction) (M : Problem.QMatrix)
    (F : Fin n → Fin m → Bool) (hlen : M.length = n)
    (hrow : ∀ j : Fin n, M.getD j [] = vec (F j)) (i : Fin n) (k : ℕ) :
    Problem.ranking r M i ≤ k ↔ Nat.card {j : Fin n // PrecFin r F j i} < k := by
  rw [Problem.ranking, hlen, length_filter_range,
    Nat.card_congr (Equiv.subtypeEquivRight fun j => precedes_iff r M F hrow j i)]
  omega

end Ranking

section Concrete

/-- The entry of the matrix of an instance at row `j` and column `c` (indices from `0`),
`false` outside the matrix. -/
def entry (x : Problem.Instance) (j c : ℕ) : Bool := (x.matrix.getD j []).getD c false

variable {x : Problem.Instance}

theorem valid_rows (hv : x.valid = true) : ∀ row ∈ x.matrix, row.length = x.numCols := by
  intro row hrow
  simp only [Problem.Instance.valid, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hv
  exact hv.1.1 row hrow

theorem valid_row (hv : x.valid = true) : 1 ≤ x.row ∧ x.row ≤ x.numRows := by
  simp only [Problem.Instance.valid, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hv
  exact ⟨hv.1.2, hv.2⟩

theorem row_length (hv : x.valid = true) (j : Fin x.numRows) :
    (x.matrix[j.1]'j.2).length = x.numCols :=
  valid_rows hv _ (List.getElem_mem _)

theorem entry_eq (j : Fin x.numRows) (c : ℕ) (hc : c < (x.matrix[j.1]'j.2).length) :
    entry x j c = (x.matrix[j.1]'j.2)[c] := by
  rw [entry, List.getD_eq_getElem _ _ j.2, List.getD_eq_getElem _ _ hc]

theorem ite_mul_ite_bool (b c : Bool) :
    ((if b = true then (1 : ℚ) else 0) * if c = true then 1 else 0) =
      if (b && c) = true then 1 else 0 := by
  cases b <;> cases c <;> simp

theorem qmatrix_length : x.qmatrix.length = x.numRows := by
  simp [Problem.Instance.qmatrix, Problem.Instance.numRows]

theorem weighted_length (u : List ℚ) : (Problem.weighted x.qmatrix u).length = x.numRows := by
  simp [Problem.weighted, qmatrix_length]

theorem qmatrix_getD (hv : x.valid = true) (j : Fin x.numRows) :
    x.qmatrix.getD j [] = vec (fun c : Fin x.numCols => entry x j c) := by
  rw [List.getD_eq_getElem _ _ (by rw [qmatrix_length]; exact j.2)]
  simp only [Problem.Instance.qmatrix, List.getElem_map]
  apply List.ext_getElem
  · simp only [List.length_map, vec, List.length_ofFn]
    exact row_length hv j
  · intro c h1 h2
    have hc : c < (x.matrix[j.1]'j.2).length := by
      rw [row_length hv j]; simpa [vec] using h2
    simp only [List.getElem_map, vec, List.getElem_ofFn, entry_eq j c hc]
    rfl

theorem weighted_getD (hv : x.valid = true) (u : Fin x.numCols → Bool) (j : Fin x.numRows) :
    (Problem.weighted x.qmatrix (Problem.weightVector u)).getD j [] =
      vec (fun c : Fin x.numCols => entry x j c && u c) := by
  rw [List.getD_eq_getElem _ _ (by rw [weighted_length]; exact j.2)]
  simp only [Problem.weighted, Problem.Instance.qmatrix, List.getElem_map]
  apply List.ext_getElem
  · simp only [List.length_zipWith, List.length_map, vec, List.length_ofFn,
      Problem.weightVector]
    have := row_length hv j
    simp only [Problem.Instance.numCols] at this ⊢
    omega
  · intro c h1 h2
    have hc : c < (x.matrix[j.1]'j.2).length := by
      rw [row_length hv j]; simpa [vec] using h2
    simp only [List.getElem_zipWith, List.getElem_map, vec, List.getElem_ofFn,
      Problem.weightVector, entry_eq j c hc]
    rw [ite_mul_ite_bool]
    rfl

/-- The selected row is among the first `k` rows of `r(M ∘ u)`, at the level of indices. -/
def TopFin (r : Problem.RankingFunction) (k : ℕ) (x : Problem.Instance)
    (u : Fin x.numCols → Bool) (t : Fin x.numRows) : Prop :=
  Nat.card {j : Fin x.numRows // PrecFin r (fun j c => entry x j c && u c) j t} < k

open Classical in
/-- `Problem.count` on a well-formed instance, with the selected row `t = i - 1`. -/
theorem count_eq_fin (q : Problem.Param) (hv : x.valid = true) (t : Fin x.numRows)
    (ht : t.1 = x.row - 1) :
    Problem.count q x = Nat.card {u : Fin x.numCols → Bool // TopFin q.ranking q.k x u t} +
      if TopFin q.ranking q.k x (fun _ => true) t then 0 else 2 ^ x.numCols := by
  have heff : ∀ u, Problem.effect q x u = (if TopFin q.ranking q.k x u t then 1 else 0) -
      (if TopFin q.ranking q.k x (fun _ => true) t then 1 else 0) := by
    intro u
    have h1 := ranking_le_iff q.ranking _ (fun j c => entry x j c && u c) (weighted_length _)
      (fun j => weighted_getD hv u j) t q.k
    have h2 := ranking_le_iff q.ranking x.qmatrix (fun j c => entry x j c && true) qmatrix_length
      (fun j => by rw [qmatrix_getD hv]; simp only [Bool.and_true]; rfl) t q.k
    unfold Problem.effect Problem.topMembership
    rw [← ht]
    have k1 : (if Problem.ranking q.ranking (Problem.weighted x.qmatrix (Problem.weightVector u))
        t ≤ q.k then (1 : ℤ) else 0) = if TopFin q.ranking q.k x u t then 1 else 0 :=
      if_congr h1 rfl rfl
    have k2 : (if Problem.ranking q.ranking x.qmatrix t ≤ q.k then (1 : ℤ) else 0) =
        if TopFin q.ranking q.k x (fun _ => true) t then 1 else 0 :=
      if_congr h2 rfl rfl
    rw [k1, k2]
  have hnn : 0 ≤ ∑ u : Fin x.numCols → Bool, (1 + Problem.effect q x u) :=
    Finset.sum_nonneg fun u _ => Problem.one_add_effect_nonneg q x u
  rw [Problem.count]
  simp only [hv, ↓reduceIte]
  apply Int.ofNat_inj.mp
  rw [Int.toNat_of_nonneg hnn]
  simp only [heff, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_boole,
    Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  split_ifs with h <;>
    simp [h, add_comm]

end Concrete

/-! ## Structures that represent an instance -/

section Matching

/-- The structure `A` represents the well-formed instance `x`, through a numbering `σ` of its
rows and a numbering `τ` of its columns that follow the orders `rowLt` and `colLt`: the entries
equal to `1` and the marked rows `1, …, i` are those of `x`. -/
structure Matches (x : Problem.Instance) (A : Type) [Language.rankedMatrix.Structure A]
    (σ : Fin x.numRows ≃ {a : A // RMRow a}) (τ : Fin x.numCols ≃ Cols A) : Prop where
  valid : x.valid = true
  rowLt : ∀ i j, RMRowLt (σ i).1 (σ j).1 ↔ i < j
  colLt : ∀ c d, RMColLt (τ c).1 (τ d).1 ↔ c < d
  one : ∀ j c, RMOne (σ j).1 (τ c).1 ↔ entry x j c = true
  upto : ∀ a, RMUpto a ↔ ∃ j, (σ j).1 = a ∧ j.1 < x.row

variable {x : Problem.Instance} {A : Type} [Language.rankedMatrix.Structure A]
  {σ : Fin x.numRows ≃ {a : A // RMRow a}} {τ : Fin x.numCols ≃ Cols A}

theorem Matches.wOne (hm : Matches x A σ τ) (u : Weights A) (j : Fin x.numRows)
    (c : Fin x.numCols) : WOne u (σ j).1 (τ c) ↔ (entry x j c && u (τ c)) = true := by
  rw [WOne, hm.one, Bool.and_eq_true]

theorem Matches.strictlyBefore (hm : Matches x A σ τ) (r : Problem.RankingFunction)
    (u : Weights A) (j i : Fin x.numRows) :
    StrictlyBefore r u (σ j).1 (σ i).1 ↔
      SbFin r (fun c => entry x j c && u (τ c)) (fun c => entry x i c && u (τ c)) := by
  cases r with
  | maxAsc =>
    simp only [StrictlyBefore, SbFin, τ.surjective.exists, hm.wOne]
    simp
  | sum =>
    simp only [StrictlyBefore, SbFin]
    rw [Nat.card_congr (τ.subtypeEquiv (fun c => (hm.wOne u j c).symm)).symm,
      Nat.card_congr (τ.subtypeEquiv (fun c => (hm.wOne u i c).symm)).symm,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  | lex =>
    simp only [StrictlyBefore, SbFin, τ.surjective.exists, τ.surjective.forall, hm.wOne,
      hm.colLt]
    refine exists_congr fun c => ?_
    simp only [Bool.not_eq_true]
    refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun c' => ?_))
    refine imp_congr Iff.rfl ?_
    cases (entry x j c' && u (τ c')) <;> cases (entry x i c' && u (τ c')) <;> simp

theorem Matches.precedes (hm : Matches x A σ τ) (r : Problem.RankingFunction)
    (u : Weights A) (j i : Fin x.numRows) :
    Precedes r u (σ j).1 (σ i).1 ↔ PrecFin r (fun j c => entry x j c && u (τ c)) j i := by
  simp only [Precedes, PrecFin, hm.strictlyBefore, hm.rowLt]

theorem Matches.isTarget (hm : Matches x A σ τ) (t : Fin x.numRows) (ht : t.1 = x.row - 1)
    (a : A) : IsTarget a ↔ a = (σ t).1 := by
  have hrow := valid_row hm.valid
  have hσ : ∀ i j : Fin x.numRows, (σ i).1 = (σ j).1 ↔ i = j := fun i j =>
    ⟨fun h => σ.injective (Subtype.ext h), fun h => h ▸ rfl⟩
  have htu : RMUpto (σ t).1 := (hm.upto _).mpr ⟨t, rfl, by omega⟩
  constructor
  · rintro ⟨ha, hmax⟩
    obtain ⟨j, rfl, hj⟩ := (hm.upto a).mp ha
    rcases hmax _ htu with h | h
    · exact h.symm
    · rw [hm.rowLt, Fin.lt_def] at h
      omega
  · rintro rfl
    refine ⟨htu, fun b hb => ?_⟩
    obtain ⟨j, rfl, hj⟩ := (hm.upto b).mp hb
    rw [hσ, hm.rowLt]
    rcases lt_or_eq_of_le (show j ≤ t from Fin.le_def.mpr (by omega)) with h | h
    · exact Or.inr h
    · exact Or.inl h

theorem Matches.inTop (hm : Matches x A σ τ) (t : Fin x.numRows) (ht : t.1 = x.row - 1)
    (r : Problem.RankingFunction) (k : ℕ) (u : Weights A) :
    InTop r k u ↔ TopFin r k x (fun c => u (τ c)) t := by
  simp only [InTop, hm.isTarget t ht, exists_eq_left, TopFin]
  have e : {a : A // RMRow a ∧ Precedes r u a (σ t).1} ≃
      {j : Fin x.numRows // PrecFin r (fun j c => entry x j c && u (τ c)) j t} :=
    { toFun := fun a => ⟨σ.symm ⟨a.1, a.2.1⟩, by
        rw [← hm.precedes]
        simpa using a.2.2⟩
      invFun := fun j => ⟨(σ j.1).1, (σ j.1).2, (hm.precedes r u j.1 t).mpr j.2⟩
      left_inv := fun a => by simp
      right_inv := fun j => by simp }
  rw [Nat.card_congr e]

/-- A structure that represents a well-formed instance has the count of the instance. -/
theorem Matches.count_eq (hm : Matches x A σ τ) (q : Problem.Param) :
    count A q.ranking q.k = Problem.count q x := by
  have hrow := valid_row hm.valid
  let t : Fin x.numRows := ⟨x.row - 1, by omega⟩
  have ht : t.1 = x.row - 1 := rfl
  let W : Weights A ≃ (Fin x.numCols → Bool) := τ.symm.arrowCongr (Equiv.refl Bool)
  have hW : ∀ u c, W u c = u (τ c) := fun u c => by simp [W]
  have e1 : Nat.card {u : Weights A // InTop q.ranking q.k u} =
      Nat.card {u : Fin x.numCols → Bool // TopFin q.ranking q.k x u t} :=
    Nat.card_congr (W.subtypeEquiv fun u => by
      rw [hm.inTop t ht]
      exact iff_of_eq (congrArg (fun v => TopFin q.ranking q.k x v t) (funext (hW u)).symm))
  have e2 : Nat.card (Weights A) = 2 ^ x.numCols := by
    rw [Nat.card_congr W, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  rw [count_eq_fin q hm.valid t ht, count, e1, e2]
  have h0 := hm.inTop t ht q.ranking q.k (fun _ => true)
  by_cases h : TopFin q.ranking q.k x (fun _ => true) t
  · simp only [h, h0.mpr h, ↓reduceIte]
  · simp only [h, mt h0.mp h, ↓reduceIte]

end Matching

/-! ## The encoding -/

section Encoding

/-- The number of junk elements of the encoding: none for a well-formed instance, and
`Problem.size x` for an ill-formed one (rows of different lengths, or a row number outside
`{1, …, n}`), whose structure is then not well-formed. -/
def junk (x : Problem.Instance) : ℕ := if x.valid then 0 else Problem.size x

/-- The universe of the encoding: the `n` rows, the `m` columns, and the junk elements. -/
abbrev Univ (x : Problem.Instance) : Type := Fin x.numRows ⊕ Fin x.numCols ⊕ Fin (junk x)

/-- The encoder: the relations of the structure of an instance, as computations. -/
def encRel (x : Problem.Instance) {l : ℕ} (R : Language.rankedMatrix.Relations l) :
    (Fin l → Univ x) → Bool :=
  match l, R with
  | _, .row => fun v => match v 0 with
    | .inl _ => true
    | _ => false
  | _, .col => fun v => match v 0 with
    | .inr (.inl _) => true
    | _ => false
  | _, .rowLt => fun v => match v 0, v 1 with
    | .inl i, .inl j => decide (i < j)
    | _, _ => false
  | _, .colLt => fun v => match v 0, v 1 with
    | .inr (.inl c), .inr (.inl d) => decide (c < d)
    | _, _ => false
  | _, .one => fun v => match v 0, v 1 with
    | .inl i, .inr (.inl c) => entry x i c
    | _, _ => false
  | _, .upto => fun v => match v 0 with
    | .inl i => decide (i.1 < x.row)
    | _ => false

theorem sum_length_of_valid {x : Problem.Instance} (hv : x.valid = true) :
    (x.matrix.map List.length).sum = x.numRows * x.numCols := by
  rw [List.map_congr_left (valid_rows hv), List.map_const', List.sum_replicate, smul_eq_mul]
  rfl

theorem numCols_le_size (x : Problem.Instance) : x.numCols ≤ Problem.size x := by
  unfold Problem.size; omega

theorem numRows_le_size (x : Problem.Instance) : x.numRows ≤ Problem.size x := by
  unfold Problem.size; omega

/-- **The encoding** of the instances as `Language.rankedMatrix`-structures: rows and columns
as the universe, with the orders of their indices, the entries equal to `1`, and the rows
`1, …, i` as a marked set (the row number in unary); ill-formed instances get `Problem.size x`
junk elements. -/
def encoding (q : Problem.Param) : Encoding (L q) Problem.Instance where
  size := Problem.size
  Univ := Univ
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun x _ R => encRel x R
  card_le := Encoding.linear_bound (c := 3) fun x => by
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
    have h1 := numCols_le_size x
    have h2 := numRows_le_size x
    have h3 : junk x ≤ Problem.size x := by unfold junk; split <;> omega
    omega
  le_card := ⟨1, 2, fun x => by
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
    by_cases hv : x.valid = true
    · have hj : junk x = 0 := by simp [junk, hv]
      have hrow := valid_row hv
      have hs : Nat.size x.row ≤ x.row := Nat.size_le.mpr Nat.lt_two_pow_self
      rw [hj, Problem.size, sum_length_of_valid hv]
      nlinarith
    · have hj : junk x = Problem.size x := by simp [junk, hv]
      rw [hj]
      generalize Problem.size x = s
      have := Nat.le_self_pow (n := 2) (by norm_num) (x.numRows + (x.numCols + s) + 1)
      omega⟩

theorem encoding_size (q : Problem.Param) : (encoding q).size = Problem.size := rfl

variable {x : Problem.Instance}

/-- The structure of the encoding on the universe of an instance (the one that
`Encoding.str` derives from `encRel`). -/
instance encStr (x : Problem.Instance) : Language.rankedMatrix.Structure (Univ x) where
  funMap f := isEmptyElim f
  RelMap R v := encRel x R v = true

theorem encoding_str (q : Problem.Param) (x : Problem.Instance) :
    (encoding q).str x = encStr x := rfl

theorem enc_relMap {l : ℕ} (R : Language.rankedMatrix.Relations l)
    (v : Fin l → Univ x) : RelMap R v ↔ encRel x R v = true := Iff.rfl

theorem enc_row (a : Univ x) : RMRow a ↔ ∃ i, a = .inl i := by
  rcases a with i | c | z <;> simp [RMRow, enc_relMap, encRel]

theorem enc_col (a : Univ x) : RMCol a ↔ ∃ c, a = .inr (.inl c) := by
  rcases a with i | c | z <;> simp [RMCol, enc_relMap, encRel]

theorem enc_upto (a : Univ x) : RMUpto a ↔ ∃ i, a = .inl i ∧ i.1 < x.row := by
  rcases a with i | c | z <;> simp [RMUpto, enc_relMap, encRel]

theorem enc_rowLt (a b : Univ x) :
    RMRowLt a b ↔ ∃ i j, a = .inl i ∧ b = .inl j ∧ i < j := by
  rcases a with i | c | z <;> rcases b with i' | c' | z' <;> simp [RMRowLt, enc_relMap, encRel]

theorem enc_colLt (a b : Univ x) :
    RMColLt a b ↔ ∃ c d, a = .inr (.inl c) ∧ b = .inr (.inl d) ∧ c < d := by
  rcases a with i | c | z <;> rcases b with i' | c' | z' <;> simp [RMColLt, enc_relMap, encRel]

theorem enc_one (a b : Univ x) :
    RMOne a b ↔ ∃ i c, a = .inl i ∧ b = .inr (.inl c) ∧ entry x i c = true := by
  rcases a with i | c | z <;> rcases b with i' | c' | z' <;> simp [RMOne, enc_relMap, encRel]

/-- The structure of a well-formed instance is well-formed. -/
theorem enc_wf (hv : x.valid = true) : WF (Univ x) := by
  have hj : junk x = 0 := by simp [junk, hv]
  have hz : ∀ z : Fin (junk x), False := fun z => by have := z.2; omega
  have hrow := valid_row hv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (i | c | z)
    · simp [enc_row, enc_col]
    · simp [enc_row, enc_col]
    · exact (hz z).elim
  · intro a b h
    obtain ⟨i, j, rfl, rfl, -⟩ := (enc_rowLt a b).mp h
    simp [enc_row]
  · intro a b h
    obtain ⟨i, j, rfl, rfl, -⟩ := (enc_colLt a b).mp h
    simp [enc_col]
  · intro a b h
    obtain ⟨i, j, rfl, rfl, -⟩ := (enc_one a b).mp h
    simp [enc_row, enc_col]
  · intro a h
    obtain ⟨i, rfl, -⟩ := (enc_upto a).mp h
    simp [enc_row]
  · intro a h
    obtain ⟨i, j, h1, h2, h3⟩ := (enc_rowLt a a).mp h
    rw [h1] at h2
    cases h2
    exact lt_irrefl _ h3
  · rintro a b c ⟨h1, h2⟩
    obtain ⟨i, j, rfl, rfl, hij⟩ := (enc_rowLt a b).mp h1
    obtain ⟨j', k, hj', rfl, hjk⟩ := (enc_rowLt _ c).mp h2
    cases hj'
    exact (enc_rowLt _ _).mpr ⟨i, k, rfl, rfl, hij.trans hjk⟩
  · rintro a b ⟨ha, hb⟩
    obtain ⟨i, rfl⟩ := (enc_row a).mp ha
    obtain ⟨j, rfl⟩ := (enc_row b).mp hb
    simp only [enc_rowLt, Sum.inl.injEq, exists_and_left, exists_eq_left']
    rcases lt_trichotomy i j with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl (h ▸ rfl)
    · exact Or.inr (Or.inr h)
  · intro a h
    obtain ⟨i, j, h1, h2, h3⟩ := (enc_colLt a a).mp h
    rw [h1] at h2
    cases h2
    exact lt_irrefl _ h3
  · rintro a b c ⟨h1, h2⟩
    obtain ⟨i, j, rfl, rfl, hij⟩ := (enc_colLt a b).mp h1
    obtain ⟨j', k, hj', rfl, hjk⟩ := (enc_colLt _ c).mp h2
    cases hj'
    exact (enc_colLt _ _).mpr ⟨i, k, rfl, rfl, hij.trans hjk⟩
  · rintro a b ⟨ha, hb⟩
    obtain ⟨i, rfl⟩ := (enc_col a).mp ha
    obtain ⟨j, rfl⟩ := (enc_col b).mp hb
    simp only [enc_colLt, Sum.inr.injEq, Sum.inl.injEq, exists_and_left, exists_eq_left']
    rcases lt_trichotomy i j with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl (h ▸ rfl)
    · exact Or.inr (Or.inr h)
  · exact ⟨.inl ⟨0, by omega⟩, (enc_upto _).mpr ⟨_, rfl, by simp; omega⟩⟩
  · rintro a b ⟨hb, hab⟩
    obtain ⟨i, j, rfl, rfl, hij⟩ := (enc_rowLt a b).mp hab
    obtain ⟨j', hj', hlt⟩ := (enc_upto _).mp hb
    cases hj'
    exact (enc_upto _).mpr ⟨i, rfl, lt_trans (Fin.lt_def.mp hij) hlt⟩

/-- The structure of a well-formed instance represents it. -/
theorem enc_matches (hv : x.valid = true) :
    ∃ σ τ, Matches x (Univ x) σ τ := by
  let σ : Fin x.numRows ≃ {a : Univ x // RMRow a} :=
    Equiv.ofBijective (fun i => ⟨.inl i, (enc_row _).mpr ⟨i, rfl⟩⟩)
      ⟨fun i j h => by simpa using h, fun ⟨a, ha⟩ => by
        obtain ⟨i, rfl⟩ := (enc_row a).mp ha
        exact ⟨i, rfl⟩⟩
  let τ : Fin x.numCols ≃ Cols (Univ x) :=
    Equiv.ofBijective (fun c => ⟨.inr (.inl c), (enc_col _).mpr ⟨c, rfl⟩⟩)
      ⟨fun i j h => by simpa using h, fun ⟨a, ha⟩ => by
        obtain ⟨c, rfl⟩ := (enc_col a).mp ha
        exact ⟨c, rfl⟩⟩
  have hσ : ∀ i, (σ i).1 = .inl i := fun _ => rfl
  have hτ : ∀ c, (τ c).1 = .inr (.inl c) := fun _ => rfl
  refine ⟨σ, τ, hv, fun i j => ?_, fun c d => ?_, fun j c => ?_, fun a => ?_⟩
  · simp [hσ, enc_rowLt]
  · simp [hτ, enc_colLt]
  · simp [hσ, hτ, enc_one]
  · simp only [enc_upto, hσ]
    constructor
    · rintro ⟨i, rfl, h⟩
      exact ⟨i, rfl, h⟩
    · rintro ⟨i, rfl, h⟩
      exact ⟨i, rfl, h⟩

/-- The structure of an ill-formed instance is not well-formed. -/
theorem enc_not_wf (hv : ¬x.valid = true) : ¬WF (Univ x) := by
  intro h
  have hj : junk x = Problem.size x := by simp [junk, hv]
  have hpos : 0 < junk x := by rw [hj, Problem.size]; omega
  obtain ⟨h1, -⟩ := h.1 (.inr (.inr ⟨0, hpos⟩))
  simp [enc_row, enc_col] at h1

end Encoding

/-- **The encoding is faithful**: on every instance, the restriction of the problem to the
well-formed structures counts what `Problem.count` counts (`0` on ill-formed instances). -/
theorem faithful (q : Problem.Param) :
    (encoding q).CountFaithful (Problem.count q) ((problem q).restrict (wfSentence q)) := by
  intro x
  change Problem.count q x = @CountingProblem.Count _ _ ((problem q).restrict (wfSentence q))
    (Univ x) (encStr x)
  by_cases hv : x.valid = true
  · rw [CountingProblem.restrict_of_realize _ _ _ ((realize_wfSentence q _).mpr (enc_wf hv))]
    obtain ⟨σ, τ, hm⟩ := enc_matches hv
    exact (hm.count_eq q).symm
  · rw [CountingProblem.restrict_of_not_realize _ _ _
      (fun h => enc_not_wf hv ((realize_wfSentence q _).mp h))]
    simp [Problem.count, hv]

/-! ## The decoding -/

section Decoding

/-- The ranks of a strict linear order `lt` on the elements satisfying `P` number them in
order. -/
theorem rank_equiv {α : Type} [Fintype α] [DecidableEq α] (P : α → Prop) [DecidablePred P]
    (lt : α → α → Prop) [DecidableRel lt] (hsub : ∀ a b, lt a b → P a ∧ P b)
    (hirr : ∀ a, ¬lt a a) (htrans : ∀ a b c, lt a b ∧ lt b c → lt a c)
    (htot : ∀ a b, P a ∧ P b → a = b ∨ lt a b ∨ lt b a) :
    ∃ σ : Fin (Finset.univ.filter P).card ≃ {a // P a},
      (∀ i j, lt (σ i).1 (σ j).1 ↔ i < j) ∧
      ∀ (i : Fin (Finset.univ.filter P).card) (a : {a // P a}),
        σ i = a ↔ (Finset.univ.filter (lt · a.1)).card = i.1 := by
  set n := (Finset.univ.filter P).card
  let rk : α → ℕ := fun a => (Finset.univ.filter (lt · a)).card
  have hlt_n : ∀ a : {a // P a}, rk a.1 < n := by
    intro a
    refine Finset.card_lt_card ⟨fun b hb => ?_, fun h => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact (hsub _ _ hb).1
    · have : a.1 ∈ Finset.univ.filter (lt · a.1) := h (by simpa using a.2)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact hirr _ this
  have hmono : ∀ a b, lt a b → rk a < rk b := by
    intro a b hab
    refine Finset.card_lt_card ⟨fun c hc => ?_, fun h => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      exact htrans _ _ _ ⟨hc, hab⟩
    · have : a ∈ Finset.univ.filter (lt · a) := h (by simpa using hab)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact hirr _ this
  let f : {a // P a} → Fin n := fun a => ⟨rk a.1, hlt_n a⟩
  have hf_lt : ∀ a b : {a // P a}, lt a.1 b.1 ↔ f a < f b := by
    intro a b
    refine ⟨fun h => hmono _ _ h, fun h => ?_⟩
    rcases htot a.1 b.1 ⟨a.2, b.2⟩ with h' | h' | h'
    · exact absurd h (by simp [f, h'])
    · exact h'
    · exact absurd (hmono _ _ h') (not_lt.mpr (le_of_lt (Fin.lt_def.mp h)))
  have hinj : Function.Injective f := by
    intro a b h
    rcases htot a.1 b.1 ⟨a.2, b.2⟩ with h' | h' | h'
    · exact Subtype.ext h'
    · exact absurd h (ne_of_lt ((hf_lt a b).mp h'))
    · exact absurd h (ne_of_gt ((hf_lt b a).mp h'))
  have hbij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hinj, ?_⟩
    rw [Fintype.card_fin, Fintype.card_subtype]
  refine ⟨(Equiv.ofBijective f hbij).symm, fun i j => ?_, fun i a => ?_⟩
  · rw [hf_lt, Equiv.ofBijective_apply_symm_apply f hbij i,
      Equiv.ofBijective_apply_symm_apply f hbij j]
  · constructor
    · rintro rfl
      exact congrArg Fin.val (Equiv.ofBijective_apply_symm_apply f hbij i)
    · intro h
      rw [Equiv.symm_apply_eq]
      ext
      simp [f, rk, h]

/-- A downward closed set of indices is the set of the indices below its size. -/
theorem mem_iff_lt_card {n : ℕ} (U : Fin n → Prop) [DecidablePred U]
    (hdown : ∀ i j, U j → i < j → U i) (j : Fin n) :
    U j ↔ j.1 < (Finset.univ.filter U).card := by
  constructor
  · intro hj
    have : Finset.Iic j ⊆ Finset.univ.filter U := by
      intro i hi
      simp only [Finset.mem_Iic] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases lt_or_eq_of_le hi with h | h
      · exact hdown i j hj h
      · exact h ▸ hj
    have h2 := Finset.card_le_card this
    rw [Fin.card_Iic] at h2
    omega
  · intro hlt
    by_contra hj
    have : Finset.univ.filter U ⊆ Finset.Iio j := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_Iio]
      by_contra hij
      rcases lt_or_eq_of_le (not_lt.mp hij) with h | h
      · exact hj (hdown j i hi h)
      · exact hj (h ▸ hi)
    have h2 := Finset.card_le_card this
    rw [Fin.card_Iio] at h2
    omega

variable (S : FinPresentation Language.rankedMatrix)

instance decRow (a : Fin S.card) : Decidable (RMRow a) :=
  inferInstanceAs (Decidable (S.relBool _ _ = true))
instance decCol (a : Fin S.card) : Decidable (RMCol a) :=
  inferInstanceAs (Decidable (S.relBool _ _ = true))
instance decUpto (a : Fin S.card) : Decidable (RMUpto a) :=
  inferInstanceAs (Decidable (S.relBool _ _ = true))
instance decRowLt (a b : Fin S.card) : Decidable (RMRowLt a b) :=
  inferInstanceAs (Decidable (S.relBool _ _ = true))
instance decColLt (a b : Fin S.card) : Decidable (RMColLt a b) :=
  inferInstanceAs (Decidable (S.relBool _ _ = true))
instance decOne (a b : Fin S.card) : Decidable (RMOne a b) :=
  inferInstanceAs (Decidable (S.relBool _ _ = true))

instance decWF : Decidable (WF (Fin S.card)) := by
  unfold WF
  infer_instance

/-- The number of rows of a presented structure. -/
def nRows : ℕ := (Finset.univ.filter fun a : Fin S.card => RMRow a).card

/-- The number of columns of a presented structure. -/
def nCols : ℕ := (Finset.univ.filter fun a : Fin S.card => RMCol a).card

/-- The size of the marked set `upto`: the row number. -/
def nUpto : ℕ := (Finset.univ.filter fun a : Fin S.card => RMUpto a).card

/-- The index of a row: the number of rows before it. -/
def rowRank (a : Fin S.card) : ℕ := (Finset.univ.filter fun b => RMRowLt b a).card

/-- The index of a column: the number of columns before it. -/
def colRank (a : Fin S.card) : ℕ := (Finset.univ.filter fun b => RMColLt b a).card

/-- The entry at row index `j` and column index `c`: whether the row of index `j` and the
column of index `c` are related by `one`. -/
def entryB (j c : ℕ) : Bool :=
  decide (∃ a b : Fin S.card, RMRow a ∧ RMCol b ∧ rowRank S a = j ∧ colRank S b = c ∧ RMOne a b)

/-- The instance read off a presented structure: the matrix of the entries, row by row in the
order `rowLt` and column by column in the order `colLt`, and the size of `upto` as the row
number. -/
def decodeInstance : Problem.Instance where
  matrix := List.ofFn fun j : Fin (nRows S) => List.ofFn fun c : Fin (nCols S) => entryB S j c
  row := nUpto S

/-- The decoder: the instance read off a well-formed presented structure, `none` on the
others. -/
def decode : Option Problem.Instance :=
  if WF (Fin S.card) then some (decodeInstance S) else none

/-- A well-formed presented structure represents the instance read off it. -/
theorem decode_matches (h : WF (Fin S.card)) :
    ∃ σ τ, Matches (decodeInstance S) (Fin S.card) σ τ := by
  obtain ⟨hsort, hrowLt, hcolLt, hone, hupto, hrirr, hrtrans, hrtot, hcirr, hctrans, hctot,
    ⟨a0, ha0⟩, hdown⟩ := h
  obtain ⟨σ, hσlt, hσr⟩ : ∃ σ : Fin (nRows S) ≃ {a : Fin S.card // RMRow a},
      (∀ i j, RMRowLt (σ i).1 (σ j).1 ↔ i < j) ∧
      ∀ i a, σ i = a ↔ rowRank S a.1 = i.1 :=
    rank_equiv (fun a : Fin S.card => RMRow a) (fun a b => RMRowLt a b)
      hrowLt hrirr hrtrans hrtot
  obtain ⟨τ, hτlt, hτr⟩ : ∃ τ : Fin (nCols S) ≃ {a : Fin S.card // RMCol a},
      (∀ i j, RMColLt (τ i).1 (τ j).1 ↔ i < j) ∧
      ∀ i a, τ i = a ↔ colRank S a.1 = i.1 :=
    rank_equiv (fun a : Fin S.card => RMCol a) (fun a b => RMColLt a b)
      hcolLt hcirr hctrans hctot
  set y := decodeInstance S with hy
  have hn : y.numRows = nRows S := by simp [hy, decodeInstance, Problem.Instance.numRows]
  have hrows : ∀ r ∈ y.matrix, r.length = nCols S := by
    intro r hr
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hr
    simp
  have hnpos : 0 < nRows S :=
    Finset.card_pos.mpr ⟨a0, by simpa using hupto a0 ha0⟩
  have hm : y.numCols = nCols S := by
    unfold Problem.Instance.numCols
    cases hmat : y.matrix with
    | nil =>
      have : y.matrix.length = 0 := by rw [hmat]; rfl
      rw [show y.matrix.length = y.numRows from rfl, hn] at this
      omega
    | cons r rs =>
      exact hrows r (by rw [hmat]; exact List.mem_cons_self)
  have hentry : ∀ (j : Fin y.numRows) (c : Fin y.numCols),
      entry y j c = entryB S j c := by
    intro j c
    have hj : j.1 < nRows S := hn ▸ j.2
    have hc : c.1 < nCols S := hm ▸ c.2
    simp [entry, hy, decodeInstance, List.getD_eq_getElem?_getD, hj, hc]
  let σ' : Fin y.numRows ≃ {a : Fin S.card // RMRow a} := (finCongr hn).trans σ
  let τ' : Fin y.numCols ≃ Cols (Fin S.card) := (finCongr hm).trans τ
  have hσ' : ∀ j, σ' j = σ (Fin.cast hn j) := fun _ => rfl
  have hτ' : ∀ c, τ' c = τ (Fin.cast hm c) := fun _ => rfl
  let U : Fin (nRows S) → Prop := fun j => RMUpto (σ j).1
  have hdownU : ∀ i j, U j → i < j → U i := fun i j hj hij =>
    hdown _ _ ⟨hj, (hσlt i j).mpr hij⟩
  have hcardU : nUpto S = (Finset.univ.filter U).card := by
    rw [nUpto, ← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr
      { toFun := fun a => ⟨σ.symm ⟨a.1, hupto _ a.2⟩, by simp [a.2]⟩
        invFun := fun j => ⟨(σ j.1).1, j.2⟩
        left_inv := fun a => by simp
        right_inv := fun j => Subtype.ext (by simp) }
  have hrowpos : 1 ≤ nUpto S := Finset.card_pos.mpr ⟨a0, by simpa using ha0⟩
  have hrowle : nUpto S ≤ nRows S :=
    Finset.card_le_card fun a ha => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact hupto a ha
  have hvalid : y.valid = true := by
    simp only [Problem.Instance.valid, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
      decide_eq_true_eq]
    refine ⟨⟨fun r hr => (hrows r hr).trans hm.symm, ?_⟩, ?_⟩
    · exact hrowpos
    · rw [hn]; exact hrowle
  refine ⟨σ', τ', hvalid, fun i j => ?_, fun c d => ?_, fun j c => ?_, fun a => ?_⟩
  · rw [hσ', hσ', hσlt, Fin.lt_def, Fin.lt_def]
    rfl
  · rw [hτ', hτ', hτlt, Fin.lt_def, Fin.lt_def]
    rfl
  · rw [hentry, entryB, decide_eq_true_iff]
    constructor
    · intro hab
      refine ⟨(σ' j).1, (τ' c).1, (σ' j).2, (τ' c).2, ?_, ?_, hab⟩
      · rw [hσ']
        exact (hσr (Fin.cast hn j) _).mp rfl
      · rw [hτ']
        exact (hτr (Fin.cast hm c) _).mp rfl
    · rintro ⟨a, b, ha, hb, hra, hrb, hab⟩
      have h1 : σ (Fin.cast hn j) = ⟨a, ha⟩ := (hσr _ _).mpr hra
      have h2 : τ (Fin.cast hm c) = ⟨b, hb⟩ := (hτr _ _).mpr hrb
      rw [hσ', hτ', h1, h2]
      exact hab
  · constructor
    · intro ha
      let j0 := σ.symm ⟨a, hupto a ha⟩
      have hU : U j0 := by simp [U, j0, ha]
      refine ⟨Fin.cast hn.symm j0, ?_, ?_⟩
      · rw [hσ', Fin.cast_cast, Fin.cast_eq_self]
        simp [j0]
      · have := (mem_iff_lt_card U hdownU j0).mp hU
        rw [← hcardU] at this
        exact this
    · rintro ⟨j, rfl, hj⟩
      have := (mem_iff_lt_card U hdownU (Fin.cast hn j)).mpr (by rw [← hcardU]; exact hj)
      rw [hσ']
      exact this

end Decoding

/-- **The decoding** of the well-formed structures: the instance read off a presented
structure, whose count is the count of the structure. -/
def decoding (q : Problem.Param) :
    CountDecoding (L q) (wellFormed q) (Problem.count q) (problem q) where
  dec := decode
  sound := fun S y hy => by
    unfold decode at hy
    split at hy
    · next h =>
      simp only [Option.mem_def, Option.some.injEq] at hy
      subst hy
      obtain ⟨σ, τ, hm⟩ := decode_matches S h
      exact (hm.count_eq q).symm
    · simp at hy
  total := fun S _ hW => by
    have h : WF (Fin S.card) := (realize_wfSentence q _).mp hW
    simp [decode, h]

end Spec

/-- **Theorem 12** (first claim, `k` a parameter): for every ranking function
`r ∈ {r^asc_Max, r_Sum, r_Lex}` and every `k ≥ 1`, the problem `EXP⟨r, e^k_top⟩` on
`{0,1}`-matrices with the uniform distribution on `{0,1}^m`, restricted to the well-formed
structures, is hard for `#P` under the library's one-call reductions (the paper's
`FP^#P`-hardness). -/
def MainStatement : Prop :=
  ∀ q, DescriptiveComplexity.SharpP.OneCallHard ((Spec.problem q).restrict (Spec.wfSentence q))
