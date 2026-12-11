import Proof.Instance

namespace NormalBoundHardness

open Problem Cslib.Logic.PL

variable (φ : CNF ℕ)

theorem mem_setOf_replicate {n : ℕ} (b : Bool) (i : Fin n) :
    i ∈ setOf n (List.replicate n b) ↔ b = true := by
  simp [List.getD_eq_getElem?_getD, i.isLt]

theorem mem_setOf_unitVec {m j : ℕ} {p : Bool} (i : Fin (m + m)) :
    i ∈ setOf (m + m) (unitVec m j p) ↔ i.val / 2 = j ∧ (i.val % 2 = 0 ↔ p = true) := by
  have hi : i.val / 2 < m := by omega
  rw [mem_setOf, unitVec, getD_flatMap_two]
  simp only [List.length_range, hi, dite_true, List.getElem_range]
  split_ifs with h <;> cases p <;> simp [h]

theorem mem_setOf_pairVec {m j : ℕ} (i : Fin (m + m)) :
    i ∈ setOf (m + m) (pairVec m j) ↔ i.val / 2 = j := by
  have hi : i.val / 2 < m := by omega
  rw [mem_setOf, pairVec, getD_flatMap_two]
  simp only [List.length_range, hi, dite_true, List.getElem_range]
  split_ifs <;> simp

theorem mem_setOf_clauseVec {C : Clause ℕ} {p : Bool} (i : Fin (slots φ + slots φ)) :
    i ∈ setOf (slots φ + slots φ) (clauseVec φ C p) ↔
      ∃ h : i.val / 2 < (vlist φ).length,
        ((vlist φ)[i.val / 2], if i.val % 2 = 0 then p else !p) ∈ C := by
  rw [mem_setOf, clauseVec, getD_append_false, getD_flatMap_two]
  by_cases h1 : i.val / 2 < (vlist φ).length
  · by_cases h2 : i.val % 2 = 0 <;> simp [h1, h2, List.any_eq_true]
  · simp [h1]

theorem mem_red_DC {d : DegreeConstraint (slots φ + slots φ)} :
    d ∈ (rawConstraints φ).map (ofRawDC (slots φ + slots φ)) ↔
      (∃ j < slots φ, ∃ p : Bool, d = ofRawDC (slots φ + slots φ)
        (List.replicate (slots φ + slots φ) false, unitVec (slots φ) j p, 1, 1)) ∨
      (∃ j < slots φ, d = ofRawDC (slots φ + slots φ)
        (pairVec (slots φ) j, List.replicate (slots φ + slots φ) true, 0, 1)) ∨
      (∃ C ∈ φ, ∃ p : Bool, d = ofRawDC (slots φ + slots φ)
        (clauseVec φ C p, List.replicate (slots φ + slots φ) true, 0, 1)) := by
  simp only [rawConstraints, capDCs, pairDCs, clauseDCs, List.map_append, List.mem_append,
    List.mem_map, List.mem_range]
  constructor
  · rintro (((⟨_, ⟨j, hj, rfl⟩, rfl⟩ | ⟨_, ⟨j, hj, rfl⟩, rfl⟩) | ⟨_, ⟨j, hj, rfl⟩, rfl⟩) |
      (⟨_, ⟨C, hC, rfl⟩, rfl⟩ | ⟨_, ⟨C, hC, rfl⟩, rfl⟩))
    · exact Or.inl ⟨j, hj, true, rfl⟩
    · exact Or.inl ⟨j, hj, false, rfl⟩
    · exact Or.inr (Or.inl ⟨j, hj, rfl⟩)
    · exact Or.inr (Or.inr ⟨C, hC, true, rfl⟩)
    · exact Or.inr (Or.inr ⟨C, hC, false, rfl⟩)
  · rintro (⟨j, hj, p, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨C, hC, p, rfl⟩)
    · cases p
      · exact Or.inl (Or.inl (Or.inr ⟨_, ⟨j, hj, rfl⟩, rfl⟩))
      · exact Or.inl (Or.inl (Or.inl ⟨_, ⟨j, hj, rfl⟩, rfl⟩))
    · exact Or.inl (Or.inr ⟨_, ⟨j, hj, rfl⟩, rfl⟩)
    · cases p
      · exact Or.inr (Or.inr ⟨_, ⟨C, hC, rfl⟩, rfl⟩)
      · exact Or.inr (Or.inl ⟨_, ⟨C, hC, rfl⟩, rfl⟩)

theorem mem_red_DC' {d : DegreeConstraint (red φ).n} :
    d ∈ (red φ).DC ↔
      (∃ j < slots φ, ∃ p : Bool, d = ofRawDC (slots φ + slots φ)
        (List.replicate (slots φ + slots φ) false, unitVec (slots φ) j p, 1, 1)) ∨
      (∃ j < slots φ, d = ofRawDC (slots φ + slots φ)
        (pairVec (slots φ) j, List.replicate (slots φ + slots φ) true, 0, 1)) ∨
      (∃ C ∈ φ, ∃ p : Bool, d = ofRawDC (slots φ + slots φ)
        (clauseVec φ C p, List.replicate (slots φ + slots φ) true, 0, 1)) :=
  mem_red_DC φ (d := d)

theorem nodup_vlist : (vlist φ).Nodup := List.nodup_eraseDupsBy_eq _

theorem mem_vlist {v : ℕ} : v ∈ vlist φ ↔ v ∈ φ.vars := List.mem_eraseDupsBy_eq

theorem mem_vlist_of_mem {C : Clause ℕ} (hC : C ∈ φ) {l : Literal ℕ} (hl : l ∈ C) :
    l.1 ∈ vlist φ :=
  (mem_vlist φ).mpr (CNF.mem_vars.mpr ⟨C, hC, l.2, hl⟩)

end NormalBoundHardness
