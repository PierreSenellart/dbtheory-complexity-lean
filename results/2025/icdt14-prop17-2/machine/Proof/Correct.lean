import Proof.Reduction

namespace Proof

open Cslib.Complexity Cslib.Logic.PL Problem

/-- Descriptor of the point with index `i`, when there are `m` clauses. -/
def pt (m i : ℕ) : ℕ × ℕ := if i < m then (0, i) else ((i - m) % 3 + 1, (i - m) / 3)

theorem pt_lt {m i : ℕ} (h : i < m) : pt m i = (0, i) := by
  simp [pt, h]

theorem pt_gad {m k t : ℕ} (ht : t < 3) : pt m (m + 3 * k + t) = (t + 1, k) := by
  unfold pt
  simp only [show ¬ (m + 3 * k + t < m) by omega, ↓reduceIte]
  ext <;> simp <;> omega

theorem pt_inj {m x y : ℕ} (h : pt m x = pt m y) : x = y := by
  unfold pt at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

theorem points_eq (φ : CNF ℕ) :
    points φ = (List.range (φ.length + 3 * φ.distinctVars.length)).map (pt φ.length) := by
  unfold points
  generalize φ.length = m
  generalize φ.distinctVars.length = n
  induction n with
  | zero =>
    simp only [List.range_zero, List.flatMap_nil, List.append_nil, Nat.mul_zero, Nat.add_zero]
    exact List.map_congr_left fun j hj => (pt_lt (List.mem_range.1 hj)).symm
  | succ n ih =>
    have h0 : pt m (m + 3 * n) = (1, n) := by simpa using @pt_gad m n 0 (by norm_num)
    have h1 : pt m (m + 3 * n + 1) = (2, n) := pt_gad (by norm_num)
    have h2 : pt m (m + 3 * n + 1 + 1) = (3, n) := pt_gad (t := 2) (by norm_num)
    rw [List.range_succ, List.flatMap_append, ← List.append_assoc, ih,
      show m + 3 * (n + 1) = m + 3 * n + 1 + 1 + 1 by ring,
      List.range_succ, List.range_succ, List.range_succ]
    simp [h0, h1, h2]

theorem numPoints_eq (φ : CNF ℕ) :
    (mainInst φ).numPoints = φ.length + 3 * φ.distinctVars.length := rfl

theorem delta_eq (φ : CNF ℕ) {x y : ℕ} (hx : x < φ.length + 3 * φ.distinctVars.length)
    (hy : y < φ.length + 3 * φ.distinctVars.length) :
    (mainInst φ).δ x y = entry φ (pt φ.length x) (pt φ.length y) := by
  simp only [Instance.δ, mainInst, points_eq, List.map_map]
  simp [List.getD_eq_getElem?_getD, hx, hy]

/-! ### The distance function -/

section Entry
variable (φ : CNF ℕ)

theorem entry_self (p : ℕ × ℕ) : entry φ p p = 0 := by simp [entry]

theorem entry_comm (p q : ℕ × ℕ) : entry φ p q = entry φ q p := by
  unfold entry
  by_cases h : p = q
  · simp [h]
  · simp only [h, Ne.symm h, ↓reduceIte, Bool.or_comm]

theorem entry_eq_zero_iff (p q : ℕ × ℕ) : entry φ p q = 0 ↔ p = q := by
  unfold entry
  by_cases h : p = q
  · simp [h]
  · simp only [h, ↓reduceIte, iff_false]
    split_ifs <;> norm_num

theorem entry_nonneg (p q : ℕ × ℕ) : 0 ≤ entry φ p q := by
  unfold entry; split_ifs <;> norm_num

theorem entry_le_two (p q : ℕ × ℕ) : entry φ p q ≤ 2 := by
  unfold entry; split_ifs <;> norm_num

theorem one_le_entry {p q : ℕ × ℕ} (h : p ≠ q) : 1 ≤ entry φ p q := by
  unfold entry; simp only [h, ↓reduceIte]; split_ifs <;> norm_num

theorem entry_le_one_iff (p q : ℕ × ℕ) :
    entry φ p q ≤ 1 ↔ p = q ∨ adjD φ p q = true ∨ adjD φ q p = true := by
  unfold entry
  by_cases h : p = q
  · simp [h]
  · simp only [h, ↓reduceIte, false_or]
    cases adjD φ p q <;> cases adjD φ q p <;> norm_num

theorem entry_triangle (p q r : ℕ × ℕ) : entry φ p r ≤ entry φ p q + entry φ q r := by
  by_cases hpr : p = r
  · subst hpr; rw [entry_self]
    exact add_nonneg (entry_nonneg _ _ _) (entry_nonneg _ _ _)
  by_cases hpq : p = q
  · subst hpq; rw [entry_self, zero_add]
  by_cases hqr : q = r
  · subst hqr; rw [entry_self, add_zero]
  have := entry_le_two φ p r
  have := one_le_entry φ hpq
  have := one_le_entry φ hqr
  linarith

end Entry

/-! ### The cells -/

theorem cells_eq (φ : CNF ℕ) : (mainInst φ).cells =
    (List.range φ.length).map (fun j => (Attr.A1, j)) ++
      (List.range φ.distinctVars.length).map (fun k => (Attr.A2, φ.length + 3 * k)) := rfl

theorem length_cells (φ : CNF ℕ) :
    (mainInst φ).cells.length = φ.length + φ.distinctVars.length := by
  simp [cells_eq]

theorem cells_getElem (φ : CNF ℕ) (i : ℕ) (hi : i < (mainInst φ).cells.length) :
    (i < φ.length ∧ (mainInst φ).cells[i] = (Attr.A1, i)) ∨
      (φ.length ≤ i ∧ (mainInst φ).cells[i] = (Attr.A2, φ.length + 3 * (i - φ.length))) := by
  simp only [cells_eq] at hi ⊢
  by_cases h : i < φ.length
  · left
    refine ⟨h, ?_⟩
    rw [List.getElem_append_left (by simpa using h)]
    simp
  · right
    refine ⟨by omega, ?_⟩
    rw [List.getElem_append_right (by simp; omega)]
    simp

theorem mem_cells (φ : CNF ℕ) (c : Attr × ℕ) : c ∈ (mainInst φ).cells ↔
    (∃ j < φ.length, c = (Attr.A1, j)) ∨
      (∃ k < φ.distinctVars.length, c = (Attr.A2, φ.length + 3 * k)) := by
  simp only [cells_eq, List.mem_append, List.mem_map, List.mem_range]
  constructor
  · rintro (⟨j, hj, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact Or.inl ⟨j, hj, rfl⟩
    · exact Or.inr ⟨k, hk, rfl⟩
  · rintro (⟨j, hj, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact Or.inl ⟨j, hj, rfl⟩
    · exact Or.inr ⟨k, hk, rfl⟩

theorem countAt_pos_iff (db : List (Attr × ℕ)) (a : Attr) (v : ℕ) :
    0 < countAt db a v ↔ ∃ c ∈ db, c.1 = a ∧ c.2 = v := by
  simp [countAt, List.countP_pos_iff]

/-! ### Well-formedness -/

theorem isFiniteMetric (φ : CNF ℕ) : (mainInst φ).IsFiniteMetric := by
  refine ⟨?_, ?_, ?_⟩
  · simp [mainInst, points_eq]
  · intro row hrow
    simp only [mainInst, List.mem_map] at hrow
    obtain ⟨p, -, rfl⟩ := hrow
    simp [points_eq, numPoints_eq]
  · intro x hx y hy
    rw [numPoints_eq] at hx hy
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [delta_eq φ hx hy]; exact entry_nonneg _ _ _
    · rw [delta_eq φ hx hy, entry_eq_zero_iff]
      exact ⟨pt_inj, fun h => h ▸ rfl⟩
    · rw [delta_eq φ hx hy, delta_eq φ hy hx, entry_comm]
    · intro z hz
      rw [numPoints_eq] at hz
      rw [delta_eq φ hx hz, delta_eq φ hx hy, delta_eq φ hy hz]
      exact entry_triangle _ _ _ _

theorem isOver (φ : CNF ℕ) : IsOver (mainInst φ).numPoints (mainInst φ).cells := by
  intro c hc
  rw [numPoints_eq]
  rcases (mem_cells φ c).1 hc with ⟨j, hj, rfl⟩ | ⟨k, hk, rfl⟩
  · simp; omega
  · simp; omega

theorem not_satisfies (φ : CNF ℕ) (hφ : 0 < φ.length) :
    ¬ Satisfies (mainInst φ).numPoints (mainInst φ).cells := by
  intro h
  have h0 := h 0 (by rw [numPoints_eq]; omega)
  rcases h0 with h0 | h0
  · have : 0 < countAt (mainInst φ).cells .A1 0 :=
      (countAt_pos_iff _ _ _).2 ⟨(Attr.A1, 0), (mem_cells φ _).2 (Or.inl ⟨0, hφ, rfl⟩), rfl, rfl⟩
    omega
  · obtain ⟨c, hc, h1, h2⟩ := (countAt_pos_iff _ _ _).1 h0
    rcases (mem_cells φ c).1 hc with ⟨j, hj, rfl⟩ | ⟨k, hk, rfl⟩
    · cases h1
    · dsimp only at h2; omega

end Proof
