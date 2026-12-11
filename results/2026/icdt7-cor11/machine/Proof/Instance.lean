import Proof.Ranking

namespace Proof

open Finset Problem

variable (ψ : Cslib.Logic.PL.CNF ℕ)

/-- The instance with `K` copies of row `A`, then row `B`, and row number `row`. -/
def inst (K row : ℕ) : Problem.Instance := ⟨matrixOf K ψ, row⟩

variable {K : ℕ} (hK : 1 ≤ K) (row : ℕ)
include hK

omit hK in
theorem numRows_inst : numRows (inst ψ K row) = K + 1 := by
  simp [numRows, inst, matrixOf]

theorem numCols_inst : numCols (inst ψ K row) = (nums ψ).length + 3 := by
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  simp [numCols, inst, matrixOf, List.replicate_succ, rowA]

theorem wellFormed_inst : wellFormed (inst ψ K row) = true := by
  unfold wellFormed
  rw [numCols_inst ψ hK row]
  simp [inst, matrixOf, rowA, rowB, toEntry]

omit hK in
theorem ratOf_getD (r : List ℕ) (j : ℕ) :
    ratOf ((r.map toEntry).getD j (0, 1)) = ((r.getD j 0 : ℕ) : ℚ) := by
  have h : ((0 : ℤ), (1 : ℤ)) = toEntry 0 := by simp [toEntry]
  rw [h, List.getD_map]
  simp [ratOf, toEntry]

theorem score_A {a : ℕ} (ha : a < K) (w : ℕ → ℚ) : score (inst ψ K row) w a = SA ψ w := by
  unfold score SA lin entry
  rw [numCols_inst ψ hK row]
  refine sum_congr rfl fun j _ => ?_
  congr 1
  have : (inst ψ K row).matrix.getD a [] = (rowA ψ).map toEntry := by
    simp only [inst, matrixOf]
    rw [List.getD_append _ _ _ _ (by simpa using ha), List.getD_eq_getElem?_getD,
      List.getElem?_replicate]
    simp [ha]
  rw [this, ratOf_getD]

theorem score_B (w : ℕ → ℚ) : score (inst ψ K row) w K = SB ψ w := by
  unfold score SB lin entry
  rw [numCols_inst ψ hK row]
  refine sum_congr rfl fun j _ => ?_
  congr 1
  have : (inst ψ K row).matrix.getD K [] = (rowB ψ).map toEntry := by
    simp only [inst, matrixOf]
    rw [List.getD_append_right _ _ _ _ (by simp)]
    simp
  rw [this, ratOf_getD]

theorem rank_zero (w : ℕ → ℚ) :
    rank (inst ψ K row) w 0 = 1 + if SB ψ w < SA ψ w then 1 else 0 := by
  unfold rank
  rw [numRows_inst ψ (K := K) row, range_add_one, filter_insert, score_B ψ hK row, score_A ψ hK row (a := 0) (by omega)]
  have h1 : (range K).filter (fun b => score (inst ψ K row) w b < SA ψ w ∨
      (score (inst ψ K row) w b = SA ψ w ∧ b < 0)) = ∅ := by
    refine filter_false_of_mem fun b hb => ?_
    rw [score_A ψ hK row (mem_range.1 hb)]
    simp
  rw [h1]
  by_cases h : SB ψ w < SA ψ w <;> simp [h]

theorem rank_K (w : ℕ → ℚ) :
    rank (inst ψ K row) w K = 1 + if SA ψ w ≤ SB ψ w then K else 0 := by
  unfold rank
  rw [numRows_inst ψ (K := K) row, range_add_one, filter_insert, score_B ψ hK row]
  have h1 : (range K).filter (fun b => score (inst ψ K row) w b < SB ψ w ∨
      (score (inst ψ K row) w b = SB ψ w ∧ b < K)) =
      (range K).filter (fun _ => SA ψ w ≤ SB ψ w) := by
    refine filter_congr fun b hb => ?_
    rw [score_A ψ hK row (mem_range.1 hb)]
    have := mem_range.1 hb
    constructor
    · rintro (h | ⟨h, -⟩)
      · exact h.le
      · exact h.le
    · intro h
      rcases h.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, this⟩
  rw [h1]
  by_cases h : SA ψ w ≤ SB ψ w <;> simp [h]

omit hK in
theorem SA_le_SB_ones : SA ψ onesWeight ≤ SB ψ onesWeight := by
  unfold SA SB rowA rowB
  have hw : ∀ j, (0 : ℚ) ≤ onesWeight j := fun _ => by simp [onesWeight]
  rw [lin_cons, lin_cons, lin_cons, lin_cons, lin_cons, lin_cons, lin_replicate]
  have := lin_nonneg (nums ψ).length (nums ψ) (w := fun j => onesWeight (j + 1 + 1 + 1))
    (fun _ => by simp [onesWeight])
  simp only [onesWeight] at this ⊢
  push_cast
  linarith [Nat.cast_nonneg (α := ℚ) (thrE ψ)]

end Proof
