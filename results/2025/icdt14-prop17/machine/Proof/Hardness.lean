import Proof.Forward
import Proof.Backward

/-! # NP-hardness

Correctness of the reduction from X3C (Case 1 of the proof of Proposition 16 of the full
version), and NP-hardness by transitivity from `Cslib.Complexity.ThreeExactCover_npHard`.
-/

open Turing.MultiTapeTM Cslib.Complexity

namespace Proof.Red

theorem yesInst_isYes : Problem.IsYes yesInst := by
  refine ⟨?_, ?_, by norm_num [yesInst], ?_, [(0, 1)], ?_, ?_⟩
  · unfold Problem.WellFormed yesInst; decide
  · intro x hx y hy
    simp only [yesInst] at hx hy
    interval_cases x <;> interval_cases y <;>
      refine ⟨?_, ?_, ?_, fun z hz => ?_⟩ <;> (try simp only [yesInst] at hz) <;>
      (try interval_cases z) <;> norm_num [Problem.δ, yesInst]
  · unfold Problem.Satisfies Problem.profile Problem.Γ yesInst; decide
  · refine List.Forall₂.cons ⟨rfl, by decide, ?_⟩ List.Forall₂.nil
    norm_num [Problem.δ, yesInst]
  · unfold Problem.Satisfies Problem.profile Problem.Γ yesInst; decide

theorem noInst_not_isYes : ¬ Problem.IsYes noInst := by
  rintro ⟨-, -, h, -⟩
  simp [noInst] at h

theorem not_satisfies_cells {C : List (List ℕ)} (hC : C ≠ [])
    (htr : ∀ S ∈ C, S.length = 3 ∧ S.Nodup) : ¬ Problem.Satisfies (main C) (main C).cells := by
  obtain ⟨S, rest, rfl⟩ := List.exists_cons_of_ne_nil hC
  have hL : 0 < (S :: rest).flatten.length := by
    rw [List.flatten_cons, List.length_append, (htr S (by simp)).1]; omega
  have h0 : 0 ∈ firsts (S :: rest) := (mem_firsts _).mpr ⟨hL, by simp⟩
  rw [satisfies_main_iff, cells_main]
  intro h
  have hc := count_map_firsts (S :: rest) (fun t => t) 0
  have h1 : (firsts (S :: rest)).countP (fun t => decide (t = 0)) = 1 := by
    have := List.count_eq_one_of_mem (nodup_firsts _) h0
    rw [List.count_eq_countP] at this
    rw [← this]
    exact List.countP_congr fun t _ => by simp
  rcases h 0 (by omega) with h' | h' <;> omega

theorem reduce_mem_iff (C : List (List ℕ)) :
    C ∈ ThreeExactCover ↔ reduce C ∈ {i | Problem.IsYes i} := by
  simp only [Set.mem_ofPred_eq, reduce]
  by_cases hall : C.all triple = true
  · have htr : ∀ S ∈ C, S.length = 3 ∧ S.Nodup := fun S hS =>
      (triple_iff S).mp (List.all_eq_true.mp hall S hS)
    rw [ite_eq_left hall]
    by_cases hemp : C.isEmpty = true
    · rw [ite_eq_left hemp]
      have : C = [] := List.isEmpty_iff.mp hemp
      subst this
      exact ⟨fun _ => yesInst_isYes, fun _ => ⟨by simp, ∅, by simp [IsExactCover]⟩⟩
    · rw [ite_eq_right hemp]
      have hC : C ≠ [] := fun h => hemp (List.isEmpty_iff.mpr h)
      constructor
      · rintro ⟨-, Dc, hD⟩
        exact ⟨wellFormed_main C, isMetric_main C, by norm_num [main],
          not_satisfies_cells hC htr, Erep C Dc, repair_of_cover htr hD⟩
      · rintro ⟨-, -, -, -, E, hE⟩
        exact ⟨htr, cover_of_repair htr hE⟩
  · rw [ite_eq_right hall]
    refine ⟨fun h => absurd ?_ hall, fun h => absurd h noInst_not_isYes⟩
    exact List.all_eq_true.mpr fun S hS => (triple_iff S).mpr (h.1 S hS)

/-- **NP-hardness**, by the reduction from exact cover by 3-sets. -/
theorem npHard : NPHard Spec.enc {i | Problem.IsYes i} :=
  ThreeExactCover_npHard.trans ⟨reduce, reduce_polyTime, reduce_mem_iff⟩

end Proof.Red
