import Proof.Matching

/-!
# The Shapley value of the distinguished fact as a sum over edge sets
-/

namespace Proof

open Problem

/-- The Shapley weight of a coalition of `k` edges, with `m` edges in total. -/
def wt (m k : ℕ) : ℚ := ((k.factorial * (m - k).factorial : ℕ) : ℚ) / ((m + 1).factorial : ℚ)

theorem Sy_injective : Function.Injective (fun e : ℕ × ℕ => Fact.S (yv e)) := by
  intro e e' h; simp only [Fact.S.injEq] at h; exact yv_injective h

theorem endo_eq (A : List (List Bool)) :
    (endoL A).toFinset = insert (Fact.S 1) ((edgesF A).image fun e => Fact.S (yv e)) := by
  ext g
  simp only [List.mem_toFinset, endoL, List.mem_append, List.mem_map, List.mem_singleton,
    Finset.mem_insert, Finset.mem_image, edgesF]
  exact or_comm

theorem S1_not_mem (A : List (List Bool)) :
    Fact.S 1 ∉ (edgesF A).image fun e => Fact.S (yv e) := by
  simp only [Finset.mem_image, Fact.S.injEq, not_exists, not_and]
  intro e _ h; exact yv_ne_one e h

theorem inst_valid (c : Cfg) (A : List (List Bool)) :
    (inst c A).fact ∈ (inst c A).endo ∧ Disjoint (inst c A).endo (inst c A).exo := by
  refine ⟨by simp [inst, endoL], ?_⟩
  rw [Finset.disjoint_left]
  intro g hg hg'
  simp only [inst, List.mem_toFinset] at hg hg'
  simp only [endoL, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false] at hg
  rcases hg with ⟨e, _, rfl⟩ | rfl
  · rw [S_mem_exoL] at hg'; exact yv_ne_zero e hg'
  · rw [S_mem_exoL] at hg'; norm_num at hg'

theorem coal_true (C : Finset (ℕ × ℕ)) :
    insert (Fact.S 1) (C.image fun e => Fact.S (yv e)) = coal C true := by
  ext g; simp [coal]

theorem coal_false (C : Finset (ℕ × ℕ)) :
    (C.image fun e => Fact.S (yv e)) = coal C false := by
  ext g; simp [coal]

/-- **The Shapley value as a sum over sets of edges.** -/
theorem shapley_eq (p : Param) (c : Cfg) (A : List (List Bool)) :
    shapley p (inst c A).endo (inst c A).exo (inst c A).fact =
      ∑ C ∈ (edgesF A).powerset, wt (edgesF A).card C.card *
        (aggQuery p (coal C true ∪ (exoL c A).toFinset) -
          aggQuery p (coal C false ∪ (exoL c A).toFinset)) := by
  unfold shapley
  simp only [inst]
  rw [endo_eq, Finset.erase_insert (S1_not_mem A), Finset.card_insert_of_notMem (S1_not_mem A),
    Finset.card_image_of_injective _ Sy_injective, Finset.powerset_image,
    Finset.sum_image (fun C _ C' _ h => Finset.image_injective Sy_injective h)]
  refine Finset.sum_congr rfl fun C hC => ?_
  rw [Finset.card_image_of_injective _ Sy_injective, coal_true, coal_false]
  unfold utility wt
  have : (edgesF A).card + 1 - C.card - 1 = (edgesF A).card - C.card := by omega
  rw [this]; ring

end Proof
