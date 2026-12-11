import Spec

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The gadget matrices, abstractly

The reduction from #Knapsack (items of weights `w i`, target `T`) builds a matrix with columns
the items, a column `x` and a column `y`, and a few rows. An entry is one of `0`, `±2N`,
`±(2N+1)` or `±H`, where `N` is the weight of the item (for an item column), the target `T`
(for the column `x`) or `0` (for the column `y`), and `H` is a number larger than every other
score. This file computes `Spec.aCount` of these matrices.

Writing `s` for the weight of the set of items selected by `u`, `gx = u x` and `gy = u y`:

* rows `P, A, A'` with `P = 0`, `A = (2w, -(2T+1), H)`, `A' = (2w, -2T, -H)` serve the global
  effects: when `gy = 1` the order is that of the weights `1`, namely `A' < P < A`; when
  `gy = 0` the pair `P, A` is swapped exactly when `gx = 1 ∧ s ≤ T`, the pair `A', P` is kept
  exactly when `gx = 1 ∧ s < T`, and `A` comes first among `A, A'`;
* rows `Z₁, …, Z_z, B, P, A₂` with `Z = P = 0`, `B = (-2w, 2T+1, 0)`, `A₂ = (2w, -2T, 0)` serve
  the local effects, the row `P` being selected: its position is `z + 2 - [gx = 1 ∧ s = T]`.
-/

open Spec

namespace Cor11

/-- The magnitude of an entry: `0`, `2N`, `2N + 1` or `H`. -/
inductive Mag : Type
  | zero
  | dbl
  | dbl1
  | big
  deriving DecidableEq

/-- An entry: a sign and a magnitude. -/
structure Ent : Type where
  neg : Bool
  mag : Mag
  deriving DecidableEq

/-- The value of a magnitude, for the number `N` of the column and the big number `H`. -/
def Mag.val : Mag → ℕ → ℕ → ℕ
  | .zero, _, _ => 0
  | .dbl, N, _ => 2 * N
  | .dbl1, N, _ => 2 * N + 1
  | .big, _, H => H

/-- The value of an entry. -/
def Ent.val (e : Ent) (N H : ℕ) : ℚ :=
  if e.neg then -((e.mag.val N H : ℕ) : ℚ) else ((e.mag.val N H : ℕ) : ℚ)

/-- A row: its entries in the item columns, in the column `x` and in the column `y`. -/
structure RowSpec : Type where
  item : Ent
  x : Ent
  y : Ent

/-- The abstract matrix of a row specification. -/
def valA {ι : Type} {n : ℕ} (spec : Fin n → RowSpec) (w : ι → ℕ) (T H : ℕ) :
    Fin n → ι ⊕ Fin 2 → ℚ
  | r, .inl i => (spec r).item.val (w i) H
  | r, .inr j => if j = 0 then (spec r).x.val T H else (spec r).y.val 0 H

/-- The zero entry. -/
def zE : Ent := ⟨false, .zero⟩

/-- The zero row. -/
def rowZ : RowSpec := ⟨zE, zE, zE⟩

/-- The row `A = (2w, -(2T+1), H)`. -/
def rowA : RowSpec := ⟨⟨false, .dbl⟩, ⟨true, .dbl1⟩, ⟨false, .big⟩⟩

/-- The row `A' = (2w, -2T, -H)`. -/
def rowA' : RowSpec := ⟨⟨false, .dbl⟩, ⟨true, .dbl⟩, ⟨true, .big⟩⟩

/-- The row `B = (-2w, 2T+1, 0)`. -/
def rowB : RowSpec := ⟨⟨true, .dbl⟩, ⟨false, .dbl1⟩, zE⟩

/-- The row `A₂ = (2w, -2T, 0)`. -/
def rowA2 : RowSpec := ⟨⟨false, .dbl⟩, ⟨true, .dbl⟩, zE⟩

/-- The rows of the global effects: `P, A, A'`. -/
def ktSpec : Fin 3 → RowSpec := ![rowZ, rowA, rowA']

/-- The rows of the local effects: `z` zero rows, then `B`, `P`, `A₂`. -/
def locSpec (z : ℕ) (r : Fin (z + 3)) : RowSpec :=
  if (r : ℕ) < z then rowZ else if (r : ℕ) = z then rowB else if (r : ℕ) = z + 1 then rowZ
  else rowA2

/-! ### Scores -/

section Scores

variable {ι : Type} [Fintype ι]

/-- The weight of the items selected by `u`. -/
def selW (w : ι → ℕ) (v : ι → Fin 2) : ℕ := ∑ i, (v i : ℕ) * w i

theorem aScore_valA {n : ℕ} (spec : Fin n → RowSpec) (w : ι → ℕ) (T H : ℕ)
    (u : ι ⊕ Fin 2 → Fin 2) (r : Fin n) :
    aScore (valA spec w T H) (bitW u) r =
      (∑ i, ((u (.inl i) : ℕ) : ℚ) * (spec r).item.val (w i) H) +
        ((u (.inr 0) : ℕ) : ℚ) * (spec r).x.val T H +
          ((u (.inr 1) : ℕ) : ℚ) * (spec r).y.val 0 H := by
  rw [aScore, finsum_eq_sum_of_fintype, Fintype.sum_sum_type, Fin.sum_univ_two]
  simp [valA, bitW, add_assoc]

/-- The sum over the items, for an entry of magnitude `0` or `2N`. -/
theorem sum_item_dbl (w : ι → ℕ) (H : ℕ) (u : ι ⊕ Fin 2 → Fin 2) (neg : Bool) :
    (∑ i, ((u (.inl i) : ℕ) : ℚ) * (⟨neg, .dbl⟩ : Ent).val (w i) H) =
      (if neg then -1 else 1) * (2 * (selW w (fun i => u (.inl i)) : ℚ)) := by
  rw [selW]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases neg <;> simp [Ent.val, Mag.val] <;> ring

theorem sum_item_zero (w : ι → ℕ) (H : ℕ) (u : ι ⊕ Fin 2 → Fin 2) :
    (∑ i, ((u (.inl i) : ℕ) : ℚ) * zE.val (w i) H) = 0 := by
  simp [zE, Ent.val, Mag.val]

/-- Scores of the rows, writing `s` for the selected weight and `gx`, `gy` for the bits of
the columns `x`, `y`. -/
theorem score_rowZ {n : ℕ} (spec : Fin n → RowSpec) (w : ι → ℕ) (T H : ℕ)
    (u : ι ⊕ Fin 2 → Fin 2) (r : Fin n) (h : spec r = rowZ) :
    aScore (valA spec w T H) (bitW u) r = 0 := by
  rw [aScore_valA, h]
  simp [rowZ, zE, Ent.val, Mag.val]

theorem score_rowA {n : ℕ} (spec : Fin n → RowSpec) (w : ι → ℕ) (T H : ℕ)
    (u : ι ⊕ Fin 2 → Fin 2) (r : Fin n) (h : spec r = rowA) :
    aScore (valA spec w T H) (bitW u) r =
      2 * (selW w (fun i => u (.inl i)) : ℚ) - ((u (.inr 0) : ℕ) : ℚ) * (2 * T + 1) +
        ((u (.inr 1) : ℕ) : ℚ) * H := by
  rw [aScore_valA, h]
  simp only [rowA]
  rw [sum_item_dbl]
  simp [Ent.val, Mag.val]
  ring

theorem score_rowA' {n : ℕ} (spec : Fin n → RowSpec) (w : ι → ℕ) (T H : ℕ)
    (u : ι ⊕ Fin 2 → Fin 2) (r : Fin n) (h : spec r = rowA') :
    aScore (valA spec w T H) (bitW u) r =
      2 * (selW w (fun i => u (.inl i)) : ℚ) - ((u (.inr 0) : ℕ) : ℚ) * (2 * T) -
        ((u (.inr 1) : ℕ) : ℚ) * H := by
  rw [aScore_valA, h]
  simp only [rowA']
  rw [sum_item_dbl]
  simp [Ent.val, Mag.val]
  ring

theorem score_rowB {n : ℕ} (spec : Fin n → RowSpec) (w : ι → ℕ) (T H : ℕ)
    (u : ι ⊕ Fin 2 → Fin 2) (r : Fin n) (h : spec r = rowB) :
    aScore (valA spec w T H) (bitW u) r =
      -(2 * (selW w (fun i => u (.inl i)) : ℚ)) + ((u (.inr 0) : ℕ) : ℚ) * (2 * T + 1) := by
  rw [aScore_valA, h]
  simp only [rowB]
  rw [sum_item_dbl]
  simp [Ent.val, Mag.val, zE]

theorem score_rowA2 {n : ℕ} (spec : Fin n → RowSpec) (w : ι → ℕ) (T H : ℕ)
    (u : ι ⊕ Fin 2 → Fin 2) (r : Fin n) (h : spec r = rowA2) :
    aScore (valA spec w T H) (bitW u) r =
      2 * (selW w (fun i => u (.inl i)) : ℚ) - ((u (.inr 0) : ℕ) : ℚ) * (2 * T) := by
  rw [aScore_valA, h]
  simp only [rowA2]
  rw [sum_item_dbl]
  simp [Ent.val, Mag.val, zE]
  ring

end Scores

/-! ### Ranks from a known order -/

section Ranks

variable {C : Type}

/-- If the permutation `σ` lists the rows in the order of the ranking, the position of a row is
its index in `σ`, plus one. -/
theorem aRank_eq_of_perm {n : ℕ} (val : Fin n → C → ℚ) (w : C → ℚ) (σ : Fin n ≃ Fin n)
    (h : ∀ a b, σ a < σ b →
      aScore val w a < aScore val w b ∨ (aScore val w a = aScore val w b ∧ a < b))
    (r : Fin n) : aRank (fun a b => a < b) val w r = (σ r : ℕ) + 1 := by
  rw [aRank, add_comm]
  congr 1
  have hiff : ∀ r', (aScore val w r' < aScore val w r ∨
      (aScore val w r' = aScore val w r ∧ r' < r)) ↔ σ r' < σ r := by
    intro r'
    constructor
    · intro hb
      by_contra hn
      rcases (not_lt.mp hn).lt_or_eq with hlt | heq
      · rcases h r r' hlt with h1 | ⟨h1, h2⟩ <;> rcases hb with h3 | ⟨h3, h4⟩
        · exact lt_asymm h1 h3
        · exact (ne_of_gt h1) h3
        · exact (ne_of_gt h3) h1
        · exact lt_asymm h2 h4
      · have := σ.injective heq
        subst this
        rcases hb with h3 | ⟨-, h4⟩
        · exact lt_irrefl _ h3
        · exact lt_irrefl _ h4
    · exact h r' r
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff)]
  rw [Nat.card_congr (σ.subtypeEquiv (p := fun r' => σ r' < σ r) (q := fun j => j < σ r)
    fun _ => Iff.rfl)]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have : (Finset.univ.filter fun j : Fin n => j < σ r) = Finset.Iio (σ r) := by
    ext j; simp
  rw [this, Fin.card_Iio]

end Ranks

/-! ### Splitting the sum over the vectors `u` -/

section Split

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem sum_split {M : Type} [AddCommMonoid M] (F : (ι ⊕ Fin 2 → Fin 2) → M) :
    ∑ u, F u = ∑ v : ι → Fin 2, ∑ a : Fin 2, ∑ b : Fin 2, F (Sum.elim v ![a, b]) := by
  rw [← (Equiv.sumArrowEquivProdArrow ι (Fin 2) (Fin 2)).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← (piFinTwoEquiv fun _ => Fin 2).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1

/-- The number of sets of items of weight exactly `T`. -/
noncomputable def solCount (w : ι → ℕ) (T : ℕ) : ℕ :=
  Fintype.card {v : ι → Fin 2 // selW w v = T}

theorem sum_ite_sol (w : ι → ℕ) (T : ℕ) (a b : ℕ) :
    ∑ v : ι → Fin 2, (a + if selW w v = T then b else 0) =
      a * 2 ^ Fintype.card ι + b * solCount w T := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, smul_eq_mul, mul_comm, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
    solCount, Fintype.card_subtype]
  ring

end Split

end Cor11
