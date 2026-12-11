import Spec
import Proof.Correct

/-!
# Proof of Theorem 4.1(1)

We reduce `VertexCover` (NP-hard in the library, `Cslib.Complexity.VertexCover_npHard`) to
`k`-Minimum Sufficient Reason(ℝ, D_p), following the paper's construction (Theorem 1, item 2 of
the full version): `x̄ = 0`, one coordinate per vertex, for each edge `{u,v}` and each
`ε ∈ {1/4, 1/5, …}` ((k+1)/2 values) a negative example with value `1 + ε` on `u` and `v`,
and two positive "guards" obtained by lowering one of these coordinates to `ε`.
Degenerate source instances (target larger than the number of vertices, or no edges) are sent
to fixed no/yes instances.
-/

namespace Proof.Red

open Problem Cslib.Complexity

theorem yes_isYes (q : Param) : IsYes q (ofTuple (yesTuple q.k)) := by
  classical
  unfold ofTuple yesTuple
  dsimp only
  have hcard : ((List.range q.k).map (fun i : ℕ => [(i:ℚ)])).toFinset.card = q.k := by
    rw [List.toFinset_card_of_nodup, List.length_map, List.length_range]
    refine List.nodup_range.map ?_
    intro a b h
    simpa using h
  refine ⟨⟨by simp, ?_, by simp, ?_, by norm_num⟩, Finset.univ, by simp, ?_⟩
  · intro v hv
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hv
    rfl
  · simp only [List.toFinset_nil, Finset.union_empty]
    exact hcard.ge
  · intro y hy
    have : y = toVec [(0:ℚ)].length [0] := funext fun i => hy i (Finset.mem_univ _)
    rw [this]

theorem no_not_isYes (q : Param) : ¬ IsYes q (ofTuple noTuple) := by
  rintro ⟨⟨h, -⟩, -⟩
  simp [ofTuple, noTuple] at h

end Proof.Red

open Proof.Red Problem Cslib.Complexity Turing.MultiTapeTM

theorem main : MainStatement := by
  intro q
  refine VertexCover_npHard.trans ⟨fun x => ofTuple (redTuple q.k x),
    ofTuple_polyTime.comp (redTuple_polyTime q.k), ?_⟩
  rintro ⟨G, kv⟩
  show _ ↔ IsYes q (ofTuple (redTuple q.k ⟨G, kv⟩))
  unfold redTuple
  dsimp only
  by_cases h1 : kv ≤ G.distinctVertices.length
  · rw [if_pos (decide_eq_true h1)]
    by_cases h2 : goodEdges G = []
    · rw [if_pos (by simp [h2])]
      refine iff_of_true ?_ (yes_isYes q)
      rw [mem_VertexCover_iff_exists_card_le_mk, ← Cslib.Complexity.Graph.length_distinctVertices]
      refine ⟨h1, ∅, by simp, ?_, by simp⟩
      rw [cover_iff, h2]
      simp
    · rw [if_neg (by simpa using h2)]
      exact main_iff q G kv h1 h2
  · rw [if_neg (by simpa using h1)]
    refine iff_of_false ?_ (no_not_isYes q)
    rw [mem_VertexCover_iff_exists_card_le_mk, ← Cslib.Complexity.Graph.length_distinctVertices]
    exact fun h => h1 h.1
