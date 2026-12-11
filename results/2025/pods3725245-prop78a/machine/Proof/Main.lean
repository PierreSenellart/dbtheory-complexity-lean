import Proof.Count

/-! # Correctness of the reduction from vertex cover -/

namespace Red
open Problem Cslib.Complexity

/-- The index-level equivalence: resilience at most `k + 3m` iff a cover of size `k`. -/
theorem key {N : ℕ} {P : List (ℕ × ℕ)} (hv : Valid N P) (k : ℕ) :
    IsYes ⟨db N P, k + 3 * P.length⟩ ↔
      ∃ C : Finset ℕ, C.card ≤ k ∧ ∀ j < P.length, src P j ∈ C ∨ dst P j ∈ C := by
  constructor
  · rintro ⟨D', -, hcard, hns⟩
    exact cover_of_cont hns hv hcard
  · rintro ⟨C, hk, hC⟩
    exact yes_of_cover hv hk hC

section
variable (G : Graph)

theorem posEdges_getD {j : ℕ} (hj : j < (posEdges G).length) :
    ∃ e ∈ VertexCover.uncoveredEdges G [],
      src (posEdges G) j = G.vertices.idxOf e.1 ∧ dst (posEdges G) j = G.vertices.idxOf e.2 := by
  have hj' : j < (VertexCover.uncoveredEdges G []).length := by simpa [posEdges] using hj
  refine ⟨_, List.getElem_mem hj', ?_, ?_⟩ <;>
    simp [src, dst, posEdges, List.getElem?_eq_getElem hj']

theorem valid_posEdges : Valid G.vertices.length (posEdges G) := by
  intro j hj
  obtain ⟨e, he, hs, hd⟩ := posEdges_getD G hj
  have he' := VertexCover.mem_uncoveredEdges_iff.1 he
  rw [hs, hd, List.idxOf_lt_length_iff, List.idxOf_lt_length_iff]
  exact ⟨he'.2.1, he'.2.2.1⟩

theorem mem_posEdges {e : ℕ × ℕ} (he : e ∈ VertexCover.uncoveredEdges G []) :
    ∃ j < (posEdges G).length,
      src (posEdges G) j = G.vertices.idxOf e.1 ∧ dst (posEdges G) j = G.vertices.idxOf e.2 := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 he
  have hj' : j < (posEdges G).length := by simpa [posEdges] using hj
  refine ⟨j, hj', ?_, ?_⟩ <;> simp [src, dst, posEdges, List.getElem?_eq_getElem hj]

/-- Covers of `G` and covers of its index graph. -/
theorem cover_iff (k : ℕ) :
    (∃ S : Finset ℕ, (∀ v ∈ S, v ∈ G.vertices) ∧
      (∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S) ∧
        S.card ≤ k) ↔
    ∃ C : Finset ℕ, C.card ≤ k ∧
      ∀ j < (posEdges G).length, src (posEdges G) j ∈ C ∨ dst (posEdges G) j ∈ C := by
  constructor
  · rintro ⟨S, -, hS, hk⟩
    refine ⟨S.image (G.vertices.idxOf ·), Finset.card_image_le.trans hk, fun j hj => ?_⟩
    obtain ⟨e, he, hs, hd⟩ := posEdges_getD G hj
    obtain ⟨-, h1, h2, hne, -, -⟩ := VertexCover.mem_uncoveredEdges_iff.1 he
    have hadj : G.toSimpleGraph.Adj e.1 e.2 :=
      Cslib.Complexity.Graph.toSimpleGraph_adj.2 ⟨hne, Or.inl (VertexCover.mem_uncoveredEdges_iff.1 he).1⟩
    rw [hs, hd]
    rcases hS _ h1 _ h2 hadj with h | h
    · exact Or.inl (Finset.mem_image_of_mem _ h)
    · exact Or.inr (Finset.mem_image_of_mem _ h)
  · rintro ⟨C, hk, hC⟩
    refine ⟨(C.filter (· < G.vertices.length)).image (fun p => G.vertices.getD p 0),
      fun v hv => ?_, fun u hu v hv huv => ?_,
      Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans hk)⟩
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hv
      rw [List.getD_eq_getElem _ _ (Finset.mem_filter.1 hp).2]
      exact List.getElem_mem _
    · have key : ∀ a b, a ∈ G.vertices → b ∈ G.vertices → a ≠ b → (a, b) ∈ G.edges →
          G.vertices.idxOf a ∈ C ∨ G.vertices.idxOf b ∈ C := by
        intro a b ha hb hab he
        have he' : (a, b) ∈ VertexCover.uncoveredEdges G [] :=
          VertexCover.mem_uncoveredEdges_iff.2 ⟨he, ha, hb, hab, by simp, by simp⟩
        obtain ⟨j, hj, hs, hd⟩ := mem_posEdges G he'
        have := hC j hj
        rwa [hs, hd] at this
      have img : ∀ a, a ∈ G.vertices → G.vertices.idxOf a ∈ C →
          a ∈ (C.filter (· < G.vertices.length)).image (fun p => G.vertices.getD p 0) := by
        intro a ha hC'
        have hlt := List.idxOf_lt_length_iff.2 ha
        exact Finset.mem_image.2 ⟨_, Finset.mem_filter.2 ⟨hC', hlt⟩,
          by rw [List.getD_eq_getElem _ _ hlt, List.getElem_idxOf]⟩
      obtain ⟨hne, he | he⟩ := Cslib.Complexity.Graph.toSimpleGraph_adj.1 huv
      · rcases key u v hu hv hne he with h | h
        · exact Or.inl (img u hu h)
        · exact Or.inr (img v hv h)
      · rcases key v u hv hu (Ne.symm hne) he with h | h
        · exact Or.inr (img v hv h)
        · exact Or.inl (img u hu h)

end

/-- The reduction, as a map of instances. -/
def red (x : VertexCoverInstance) : Problem.Instance :=
  ⟨((out x).1.map ofTriple).toFinset, (out x).2⟩

theorem red_mem_iff (x : VertexCoverInstance) : x ∈ VertexCover ↔ IsYes (red x) := by
  obtain ⟨G, k⟩ := x
  rw [mem_VertexCover_iff_exists_card_le_mk]
  unfold red out
  dsimp only
  split_ifs with hk
  · change _ ↔ IsYes ⟨db G.vertices.length (posEdges G), _⟩
    rw [key (valid_posEdges G), ← cover_iff]
    exact and_iff_right hk
  · refine iff_of_false (fun h => hk h.1) ?_
    rintro ⟨D', -, hcard, hns⟩
    have h0 : D' = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hcard)
    subst h0
    apply hns
    refine sat_be (u := 0) (v₁ := 1) (v₂ := 2) ?_ ?_ <;> simp [ofTriple, letterOf]

theorem pt_red : Turing.MultiTapeTM.ComputableInPolyTime red encVertexCoverInstance Spec.enc :=
  pt_out.of_enc_eq fun x => by
    change Turing.MultiTapeTM.encPair _ _ (Spec.factList (red x).db, (red x).k) = _
    unfold red
    dsimp only
    rw [factList_eq _ (sorted_out x).1 (sorted_out x).2]

end Red
