import Proof.Classify

namespace Proof.Red

open Problem Cslib.Complexity

theorem mem_goodEdges {G : Graph} {e : ℕ × ℕ} :
    e ∈ goodEdges G ↔ e ∈ G.edges ∧ e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices ∧ e.1 ≠ e.2 := by
  simp [goodEdges, and_assoc]

theorem cover_iff (G : Graph) (S : Finset ℕ) :
    (∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S) ↔
      (∀ e ∈ goodEdges G, e.1 ∈ S ∨ e.2 ∈ S) := by
  constructor
  · intro h e he
    rw [mem_goodEdges] at he
    exact h e.1 he.2.1 e.2 he.2.2.1 (Cslib.Complexity.Graph.toSimpleGraph_adj.2 ⟨he.2.2.2, Or.inl he.1⟩)
  · intro h u hu v hv huv
    obtain ⟨hne, h1 | h1⟩ := Cslib.Complexity.Graph.toSimpleGraph_adj.1 huv
    · exact h (u, v) (mem_goodEdges.2 ⟨h1, hu, hv, hne⟩)
    · exact (h (v, u) (mem_goodEdges.2 ⟨h1, hv, hu, hne.symm⟩)).symm

theorem main_iff (q : Param) (G : Graph) (kv : ℕ) (hkv : kv ≤ G.distinctVertices.length)
    (hE : goodEdges G ≠ []) :
    (⟨G, kv⟩ : VertexCoverInstance) ∈ VertexCover ↔ IsYes q (ofTuple (mainTuple q.k ⟨G, kv⟩)) := by
  classical
  set L := G.distinctVertices with hLdef
  set E := goodEdges G with hEdef
  have hL : L.Nodup := G.nodup_distinctVertices
  have hEL : ∀ e ∈ E, e.1 ∈ L ∧ e.2 ∈ L ∧ e.1 ≠ e.2 := by
    intro e he
    rw [hEdef, mem_goodEdges] at he
    exact ⟨Cslib.Complexity.Graph.mem_distinctVertices.2 he.2.1, Cslib.Complexity.Graph.mem_distinctVertices.2 he.2.2.1, he.2.2.2⟩
  obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil _ hE
  set n := (L.map fun _ => (0:ℚ)).length with hndef
  have hn : n = L.length := List.length_map _
  have hk := q.k_odd
  have hp := q.p_pos
  have hU := k_le_card hk hp hL hn hEL he₀
  have hzero : toVec n (L.map fun _ => (0:ℚ)) = fun _ => 0 := by
    funext i
    rw [toVec_map hn]
    simp
  have hpos : ∀ S : Finset ℕ, (∀ e ∈ E, e.1 ∈ S ∨ e.2 ∈ S) → ∀ z : Fin n → ℝ,
      (∀ i : Fin n, L.getD i 0 ∈ S → z i = 0) →
      classifiesPositive q.k q.p n (Spos q.k L E) (Sneg q.k L E) z :=
    fun S hcov z hz => classifies_pos hk hp hn hEL S hcov hU z hz
  have hxpos : classifiesPositive q.k q.p n (Spos q.k L E) (Sneg q.k L E)
      (toVec n (L.map fun _ => (0:ℚ))) :=
    hpos L.toFinset (fun e he => Or.inl (List.mem_toFinset.2 (hEL e he).1)) _
      (fun i _ => by rw [hzero])
  have hlen : ∀ v, v ∈ Spos q.k L E ∪ Sneg q.k L E → v.length = L.length := by
    intro v hv
    rcases Finset.mem_union.1 hv with hv | hv
    · obtain ⟨e, -, ε, -, rfl | rfl⟩ := mem_Spos.1 hv <;> simp [posVec]
    · obtain ⟨e, -, ε, -, rfl⟩ := mem_Sneg.1 hv
      simp [negVec]
  rw [mem_VertexCover_iff_exists_card_le_mk, ← Cslib.Complexity.Graph.length_distinctVertices]
  unfold IsYes ofTuple mainTuple
  dsimp only
  change _ ↔ WellFormed q ⟨_, _, L.map fun _ => (0:ℚ), kv⟩ ∧ ∃ X : Finset (Fin n), X.card ≤ kv ∧
    IsSufficientReason q.k q.p n (Spos q.k L E) (Sneg q.k L E) (toVec n (L.map fun _ => (0:ℚ))) X
  constructor
  · rintro ⟨-, S, -, hcov, hcard⟩
    rw [cover_iff] at hcov
    have hSpos : 0 < S.card := by
      rcases hcov e₀ he₀ with h | h
      · exact Finset.card_pos.2 ⟨_, h⟩
      · exact Finset.card_pos.2 ⟨_, h⟩
    refine ⟨⟨?_, ?_, ?_, hU, show 0 < kv by omega⟩, ?_⟩
    · show 0 < n
      rw [hn]
      exact List.length_pos_of_mem (hEL e₀ he₀).1
    · intro v hv
      rw [List.length_map]
      exact hlen v (Finset.mem_union_left _ (List.mem_toFinset.2 hv))
    · intro v hv
      rw [List.length_map]
      exact hlen v (Finset.mem_union_right _ (List.mem_toFinset.2 hv))
    · refine ⟨Finset.univ.filter (fun i : Fin n => L.getD i 0 ∈ S), ?_, ?_⟩
      · refine le_trans (Finset.card_le_card_of_injOn (fun i => L.getD i 0) ?_ ?_) hcard
        · intro i hi
          simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hi
          exact hi
        · intro i _ j _ h
          exact index_inj hL hn h
      · intro y hy
        refine iff_of_true (hpos S hcov y fun i hi => ?_) hxpos
        rw [hy i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩), hzero]
  · rintro ⟨-, X, hXcard, hsuff⟩
    refine ⟨hkv, X.image (fun i : Fin n => L.getD i.val 0), ?_, ?_, (Finset.card_image_le).trans hXcard⟩
    · intro v hv
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
      exact Cslib.Complexity.Graph.mem_distinctVertices.1 (getD_mem hn i)
    · rw [cover_iff]
      intro e he
      by_contra hcon
      push Not at hcon
      have hz : ∀ i ∈ X, toVec n (negVec L e (1 / 4)) i = toVec n (L.map fun _ => (0:ℚ)) i := by
        intro i hi
        have hmem : L.getD i 0 ∈ X.image (fun i : Fin n => L.getD i.val 0) := Finset.mem_image_of_mem (fun i : Fin n => L.getD i.val 0) hi
        have h1 : L.getD i 0 ≠ e.1 := fun h => hcon.1 (h ▸ hmem)
        have h2 : L.getD i 0 ≠ e.2 := fun h => hcon.2 (h ▸ hmem)
        rw [hzero]
        unfold negVec
        rw [toVec_map hn, if_neg (by tauto)]
        simp
      have := (hsuff _ hz).2 hxpos
      exact not_classifies_neg hk hp hL hn hEL he this

end Proof.Red
