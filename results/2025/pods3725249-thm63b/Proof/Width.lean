import Proof.Inst

set_option linter.unusedSectionVars false

namespace ProofHam
open Problem Spec

theorem numSize_two_pow (m : ℕ) : numSize (2 ^ m) = m + 1 := by
  simp [numSize, Nat.size_pow]

theorem atomWidth_atm (i : ℕ) : atomWidth (atm i) = i + 2 := by
  simp [atomWidth, atm, termName, numSize, Nat.size_pow]

theorem factWidth_fct {A : Type} (c : A → ℕ) (a b : A) :
    factWidth (fct c a b) = max 1 (max 2 (max (numSize (c a)) (numSize (c b)))) := by
  simp [factWidth, fct, numSize]

section
open FirstOrder Language DescriptiveComplexity
variable (A : Type) [Language.digraph.Structure A] [LinearOrder A] [Fintype A]

theorem width_inst [Nonempty A] : width (inst A) = Fintype.card A + 1 := by
  have hn : 0 < Fintype.card A := Fintype.card_pos
  have h1 : (inst A).query.toFinset.sup atomWidth = Fintype.card A + 1 := by
    apply le_antisymm
    · apply Finset.sup_le
      intro a ha
      obtain ⟨i, hi, rfl⟩ := mem_atoms_qry.1 ha
      rw [atomWidth_atm]; omega
    · have hmem : atm (Fintype.card A - 1) ∈ (inst A).query.toFinset :=
        mem_atoms_qry.2 ⟨_, by omega, rfl⟩
      have := Finset.le_sup (f := atomWidth) hmem
      rw [atomWidth_atm] at this
      omega
  have h2 : (inst A).db.sup factWidth ≤ Fintype.card A + 1 := by
    apply Finset.sup_le
    intro f hf
    simp only [inst, dbOf, Finset.mem_image] at hf
    obtain ⟨p, -, rfl⟩ := hf
    rw [factWidth_fct]
    simp only [cst, numSize_two_pow]
    have := rk_lt p.1
    have := rk_lt p.2
    omega
  unfold width
  omega

theorem length_inst : (inst A).query.length = Fintype.card A := by
  simp [inst, qry]

theorem kCap_inst : kCap (inst A) = Fintype.card A := by
  unfold kCap
  apply min_eq_left
  have : (inst A).k = Fintype.card A := rfl
  rw [this]
  unfold Problem.size
  have h := List.length_le_sum_of_one_le ((inst A).query.map Atom.size) (by
    intro x hx
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    unfold Atom.size numSize
    omega)
  rw [List.length_map, length_inst] at h
  omega

end

end ProofHam
