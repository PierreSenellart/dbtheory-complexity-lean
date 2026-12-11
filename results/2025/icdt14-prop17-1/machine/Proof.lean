import Spec
import Proof.Reduction
import Proof.Correctness

/-!
# Proposition 17, case 1: NP-hardness

Reduction from Exact Cover by 3-sets (`Cslib.Complexity.ThreeExactCover`, NP-hard in the library),
following the paper's proof (full version, Appendix D, Case 1). See `Proof/Reduction.lean` for the
construction and its polynomial-time certificate, and `Proof/Correctness.lean` for its correctness.
-/

open Turing.MultiTapeTM Cslib.Complexity

namespace X3CRed

theorem trip_iff (S : List ℕ) : trip S = true ↔ S.length = 3 ∧ S.Nodup := by
  simp [trip]

theorem all_trip_iff (C : List (List ℕ)) :
    C.all trip = true ↔ ∀ S ∈ C, S.length = 3 ∧ S.Nodup := by
  simp [List.all_eq_true, trip_iff]

/-- The library's fixed no-instance of 3XC is not a yes-instance (reproved here, since the
library's proof is private). -/
theorem noInstance_notMem : ThreeExactCover.noInstance ∉ ThreeExactCover := by
  rintro ⟨-, D, hDC, hD⟩
  have hmem : ∀ S ∈ D, S = [0, 1, 2] ∨ S = [0, 1, 3] := fun S hS => by
    simpa [ThreeExactCover.noInstance] using hDC S hS
  have h0 := hD 0 (by simp [ThreeExactCover.noInstance])
  rw [Finset.filter_true_of_mem fun S hS => by rcases hmem S hS with rfl | rfl <;> simp] at h0
  obtain ⟨S, rfl⟩ := Finset.card_eq_one.mp h0
  rcases hmem S (Finset.mem_singleton_self S) with rfl | rfl
  · have h := hD 3 (by simp [ThreeExactCover.noInstance])
    simp [Finset.filter_singleton] at h
  · have h := hD 2 (by simp [ThreeExactCover.noInstance])
    simp [Finset.filter_singleton] at h

theorem single_mem : ∃ D : Finset (List ℕ), IsExactCover [[0, 1, 2]] D := by
  refine ⟨{[0, 1, 2]}, by simp, fun u hu => ?_⟩
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl <;> simp [Finset.filter_singleton]

theorem reduce_mem_iff (C : List (List ℕ)) :
    C ∈ ThreeExactCover ↔ reduce C ∈ {i | Problem.IsYes i} := by
  simp only [Set.mem_ofPred_eq, reduce, prep]
  by_cases hall : C.all trip = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
    have ht := (all_trip_iff C).1 hall
    by_cases hC : C = []
    · subst hC
      simp only [List.isEmpty_nil, ↓reduceIte]
      rw [build_mem_iff _ (by simp) (by simp)]
      exact ⟨fun _ => single_mem, fun _ => ⟨by simp, ∅, by simp [IsExactCover]⟩⟩
    · have : C.isEmpty = false := by simpa using hC
      rw [this, ite_eq_right_of_eq_false _ _ (eq_false (by simp)), build_mem_iff C hC ht]
      exact ⟨fun h => h.2, fun h => ⟨ht, h⟩⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hall), build_mem_iff _ (by simp [ThreeExactCover.noInstance])
      (by simp [ThreeExactCover.noInstance])]
    constructor
    · intro h; exact absurd ((all_trip_iff C).2 h.1) hall
    · intro h; exact absurd ⟨by simp [ThreeExactCover.noInstance], h⟩ noInstance_notMem

end X3CRed

theorem main : MainStatement :=
  ThreeExactCover_npHard.trans ⟨X3CRed.reduce, X3CRed.cReduce, X3CRed.reduce_mem_iff⟩
