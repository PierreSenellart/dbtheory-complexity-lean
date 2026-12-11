import Proof.Global

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The local effects: position and top-`k` membership

On the rows `Z₁, …, Z_z, B, P, A₂` of `Cor11.locSpec z`, the selected row `P` has position
`z + 2 - [gx = 1 ∧ s = T]`. Hence the count of `e_pos` (with `z = 0`) is `8 · 2^ℓ - 2N` and the
count of `e^k_top` (with `z = k - 1`) is `2N`.
-/

open Spec

namespace Cor11

section Local

variable {ι : Type} [Fintype ι] {w : ι → ℕ} {T H : ℕ}

/-- The selected row `P` of `locSpec z`. -/
def rowPIdx (z : ℕ) : Fin (z + 3) := ⟨z + 1, by omega⟩

/-- The selection of the local effects: the row `P`. -/
def locSel (z : ℕ) (r : Fin (z + 3)) : Prop := (r : ℕ) = z + 1

theorem locSpec_lt (z : ℕ) (r : Fin (z + 3)) (h : (r : ℕ) < z) : locSpec z r = rowZ := by
  simp [locSpec, h]

theorem locSpec_B (z : ℕ) : locSpec z ⟨z, by omega⟩ = rowB := by
  simp [locSpec]

theorem locSpec_P (z : ℕ) : locSpec z (rowPIdx z) = rowZ := by
  simp [locSpec, rowPIdx]

theorem locSpec_A (z : ℕ) : locSpec z ⟨z + 2, by omega⟩ = rowA2 := by
  simp [locSpec]

/-- **The position of the selected row.** -/
theorem locRank (z : ℕ) (u : ι ⊕ Fin 2 → Fin 2) :
    aRank (fun a b => a < b) (valA (locSpec z) w T H) (bitW u) (rowPIdx z) =
      if u (.inr 0) = 1 ∧ selW w (fun i => u (.inl i)) = T then z + 1 else z + 2 := by
  set val := valA (locSpec z) w T H
  set s := selW w (fun i => u (.inl i))
  have hP : aScore val (bitW u) (rowPIdx z) = 0 := score_rowZ _ w T H u _ (locSpec_P z)
  have hB := score_rowB (locSpec z) w T H u ⟨z, by omega⟩ (locSpec_B z)
  have hA := score_rowA2 (locSpec z) w T H u ⟨z + 2, by omega⟩ (locSpec_A z)
  have hsn : (0 : ℚ) ≤ (s : ℚ) := by positivity
  let bef : Fin (z + 3) → Prop := fun r' => aScore val (bitW u) r' < aScore val (bitW u) (rowPIdx z) ∨
    (aScore val (bitW u) r' = aScore val (bitW u) (rowPIdx z) ∧ r' < rowPIdx z)
  classical
  have hcard : Nat.card {r' // bef r'} =
      z + (if aScore val (bitW u) ⟨z, by omega⟩ ≤ 0 then 1 else 0) +
        (if aScore val (bitW u) ⟨z + 2, by omega⟩ < 0 then 1 else 0) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    let g : ℕ → ℕ := fun j => if h : j < z + 3 then (if bef ⟨j, h⟩ then 1 else 0) else 0
    have hg : ∀ r : Fin (z + 3), (if bef r then 1 else 0) = g r := by
      intro r; simp [g, r.isLt]
    rw [Finset.sum_congr rfl fun r _ => hg r, Fin.sum_univ_eq_sum_range g,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have hlow : ∑ j ∈ Finset.range z, g j = z := by
      rw [Finset.sum_congr rfl fun j hj => ?_, Finset.sum_const, Finset.card_range, smul_eq_mul,
        mul_one]
      have hj' : j < z := Finset.mem_range.mp hj
      have hj3 : j < z + 3 := by omega
      simp only [g, hj3, dite_true]
      have h0 : aScore val (bitW u) ⟨j, hj3⟩ = 0 :=
        score_rowZ _ w T H u _ (locSpec_lt z ⟨j, hj3⟩ hj')
      rw [if_pos]
      right
      exact ⟨by rw [h0, hP], by simp [rowPIdx, Fin.lt_def]; omega⟩
    have hz : g z = if aScore val (bitW u) ⟨z, by omega⟩ ≤ 0 then 1 else 0 := by
      simp only [g, show z < z + 3 by omega, dite_true, bef, hP]
      congr 1
      apply propext
      constructor
      · rintro (h | ⟨h, -⟩)
        · exact h.le
        · exact h.le
      · intro h
        rcases h.lt_or_eq with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, by simp [rowPIdx, Fin.lt_def]⟩
    have hz1 : g (z + 1) = 0 := by
      simp only [g, show z + 1 < z + 3 by omega, dite_true, bef]
      rw [if_neg]
      rintro (h | ⟨-, h⟩)
      · exact lt_irrefl _ h
      · exact lt_irrefl _ h
    have hz2 : g (z + 2) = if aScore val (bitW u) ⟨z + 2, by omega⟩ < 0 then 1 else 0 := by
      simp only [g, show z + 2 < z + 3 by omega, dite_true, bef, hP]
      congr 1
      apply propext
      constructor
      · rintro (h | ⟨-, h⟩)
        · exact h
        · simp [rowPIdx, Fin.lt_def] at h
      · exact Or.inl
    rw [hlow, hz, hz1, hz2]
    ring
  rw [aRank, hcard, hB, hA]
  have hx2 : u (.inr 0) = 0 ∨ u (.inr 0) = 1 := by
    generalize u (.inr 0) = c; fin_cases c <;> simp
  rcases hx2 with hx | hx
  · rw [hx]
    simp only [cast_fin2_zero, zero_mul, add_zero, sub_zero]
    rw [if_pos (by linarith), if_neg (by linarith), if_neg (by simp)]
    ring
  · rw [hx]
    simp only [cast_fin2_one, one_mul]
    rcases lt_trichotomy s T with h | h | h
    · have h' : (s : ℚ) + 1 ≤ T := by exact_mod_cast h
      rw [if_neg (by linarith), if_pos (by linarith), if_neg (by simp; omega)]
      ring
    · have h' : (s : ℚ) = T := by exact_mod_cast h
      rw [if_neg (by linarith), if_neg (by linarith), if_pos (by simp [s, h])]
      ring
    · have h' : (T : ℚ) + 1 ≤ s := by exact_mod_cast h
      rw [if_pos (by linarith), if_neg (by linarith), if_neg (by simp; omega)]
      ring

variable [DecidableEq ι]

/-- **The count of the position** on the rows `B, P, A₂`. -/
theorem pos_count :
    aCount .position (fun a b : Fin 3 => a < b) (locSel 0) (valA (locSpec 0) w T H) +
      2 * solCount w T = 8 * 2 ^ Fintype.card ι := by
  have hu : ∀ u : ι ⊕ Fin 2 → Fin 2,
      (∑ᶠ r : {r : Fin 3 // locSel 0 r}, aRank (fun a b => a < b) (valA (locSpec 0) w T H)
        (bitW u) r) =
      aRank (fun a b => a < b) (valA (locSpec 0) w T H) (bitW u) (rowPIdx 0) := by
    intro u
    let _ : Unique {r : Fin 3 // locSel 0 r} :=
      ⟨⟨⟨rowPIdx 0, rfl⟩⟩, fun r => Subtype.ext (Fin.ext r.2)⟩
    rw [finsum_eq_sum_of_fintype, Fintype.sum_unique]
    rfl
  simp only [aCount, hu, locRank, finsum_eq_sum_of_fintype]
  have hsol := sum_ite_sol w T 0 2
  rw [Nat.zero_mul, Nat.zero_add] at hsol
  rw [sum_split, ← hsol, ← Finset.sum_add_distrib]
  have h8 : (8 : ℕ) * 2 ^ Fintype.card ι = ∑ _v : ι → Fin 2, 8 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul,
      mul_comm]
  rw [h8]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  by_cases h : selW w v = T <;> simp [h]

/-- **The count of top-`k` membership** on the rows `Z₁, …, Z_{k-1}, B, P, A₂`. -/
theorem topK_count (k : ℕ+) :
    aCount (.topK k) (fun a b : Fin ((k : ℕ) - 1 + 3) => a < b) (locSel ((k : ℕ) - 1))
      (valA (locSpec ((k : ℕ) - 1)) w T H) = 2 * solCount w T := by
  have hk := k.pos
  set z := (k : ℕ) - 1
  have hu : ∀ u : ι ⊕ Fin 2 → Fin 2, (∃ r, locSel z r ∧
      aRank (fun a b => a < b) (valA (locSpec z) w T H) (bitW u) r ≤ (k : ℕ)) ↔
      (u (.inr 0) = 1 ∧ selW w (fun i => u (.inl i)) = T) := by
    intro u
    constructor
    · rintro ⟨r, hr, hle⟩
      have : r = rowPIdx z := Fin.ext hr
      subst this
      rw [locRank] at hle
      by_contra hn
      rw [if_neg hn] at hle
      omega
    · intro h
      refine ⟨rowPIdx z, rfl, ?_⟩
      rw [locRank, if_pos h]
      omega
  simp only [aCount]
  rw [Nat.card_congr (Equiv.subtypeEquivRight hu), Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.card_filter, sum_split]
  have hsol := sum_ite_sol w T 0 2
  rw [Nat.zero_mul, Nat.zero_add] at hsol
  rw [← hsol]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  by_cases h : selW w v = T <;> simp [h]

end Local

end Cor11
