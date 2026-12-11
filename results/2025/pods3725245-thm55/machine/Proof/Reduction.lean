import Proof.Encode
import CslibFrontier.Computability.Complexity.Problems.VertexCover

/-!
# The reduction from vertex cover

Given a graph `G` (declared vertices and edges) and `k`, the reduction outputs the encoded gadget
database of `G` (restricted to edges between distinct declared vertices) with threshold
`k + 4 |E|`, or a fixed no-instance when `k` exceeds the number of distinct declared vertices
(the library's `VertexCover` asks for a cover of exactly `k` distinct vertices).
-/

namespace Proof

open Problem Cslib.Complexity

set_option linter.unusedSectionVars false

/-- The edges kept by the reduction: listed edges between distinct declared vertices. -/
def keptEdges (G : Graph) : List (ℕ × ℕ) :=
  G.edges.filter (fun e => decide (e.1 ∈ G.vertices) && decide (e.2 ∈ G.vertices) &&
    decide (e.1 ≠ e.2))

theorem mem_keptEdges {G : Graph} {e : ℕ × ℕ} :
    e ∈ keptEdges G ↔ e ∈ G.edges ∧ e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices ∧ e.1 ≠ e.2 := by
  simp [keptEdges, and_assoc]

section Gen

variable {σ : Type} (x : σ) (α β γ δ : List σ)

/-- The list of the facts of the gadget database. -/
def genA (V : List ℕ) (E : List (ℕ × ℕ)) : List (GNode × σ × GNode) :=
  V.flatMap (fun a => (List.range α.length).map ((gad x α β γ δ V E).inFact (.inl a))) ++
  (List.range E.length).flatMap (fun j =>
    (List.finRange 4).flatMap (fun ℓ => (List.range (inW α γ (.inr (j, ℓ))).length).map
      ((gad x α β γ δ V E).inFact (.inr (j, ℓ)))) ++
    (List.finRange 7).map (fun e => (gad x α β γ δ V E).xFact (j, e)) ++
    (List.finRange 6).flatMap (fun o => (List.range (outW β δ o).length).map
      ((gad x α β γ δ V E).outFact (j, o))))

variable {x α β γ δ}

theorem mem_genA {V : List ℕ} {E : List (ℕ × ℕ)} {f : GNode × σ × GNode} :
    f ∈ genA x α β γ δ V E ↔ f ∈ (gad x α β γ δ V E).Facts := by
  simp only [genA, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
    List.mem_finRange, true_and]
  constructor
  · rintro (⟨a, ha, k, hk, rfl⟩ | ⟨j, hj, (⟨ℓ, k, hk, rfl⟩ | ⟨e, rfl⟩) | ⟨o, k, hk, rfl⟩⟩)
    · exact Or.inl ⟨.inl a, ha, k, hk, rfl⟩
    · exact Or.inl ⟨.inr (j, ℓ), hj, k, hk, rfl⟩
    · exact Or.inr (Or.inl ⟨(j, e), hj, rfl⟩)
    · exact Or.inr (Or.inr ⟨(j, o), hj, k, hk, rfl⟩)
  · rintro (⟨a | ⟨j, ℓ⟩, hi, k, hk, rfl⟩ | ⟨⟨j, e⟩, hX, rfl⟩ | ⟨⟨j, o⟩, ho, k, hk, rfl⟩)
    · exact Or.inl ⟨a, hi, k, hk, rfl⟩
    · exact Or.inr ⟨j, hi, Or.inl (Or.inl ⟨ℓ, k, hk, rfl⟩)⟩
    · exact Or.inr ⟨j, hX, Or.inl (Or.inr ⟨e, rfl⟩)⟩
    · exact Or.inr ⟨j, ho, Or.inr ⟨o, k, hk, rfl⟩⟩

end Gen

section Red

variable {n : ℕ} (x : Fin n) (α β γ δ : List (Fin n))

/-- The concrete database of a graph. -/
def database (G : Graph) : Finset Fact :=
  ((genA x α β γ δ G.vertices (keptEdges G)).map codeF).toFinset

/-- **The reduction** from `VertexCover` to `RES_set(L)`. -/
def red (I : VertexCoverInstance) : Problem.Instance :=
  if I.k ≤ I.graph.vertices.toFinset.card then
    ⟨database x α β γ δ I.graph, I.k + 4 * (keptEdges I.graph).length⟩
  else ⟨{(0, n, 0)}, 0⟩

variable {x α β γ δ}

theorem onAlphabet_database (G : Graph) : OnAlphabet n (database x α β γ δ G) := by
  intro f hf
  simp only [database, List.mem_toFinset, List.mem_map] at hf
  obtain ⟨g, _, rfl⟩ := hf
  exact g.2.1.isLt

theorem cover_iff {G : Graph} {C : Finset ℕ} :
    (∀ j < (keptEdges G).length, (endp (keptEdges G) j).1 ∈ C ∨ (endp (keptEdges G) j).2 ∈ C) ↔
      ∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → u ∈ C ∨ v ∈ C := by
  have hmem : ∀ e, e ∈ keptEdges G → ∃ j < (keptEdges G).length, endp (keptEdges G) j = e := by
    intro e he
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
    exact ⟨j, hj, by simp [endp, List.getElem?_eq_getElem hj]⟩
  constructor
  · intro h u hu v hv hadj
    rw [Cslib.Complexity.Graph.toSimpleGraph_adj] at hadj
    obtain ⟨huv, he | he⟩ := hadj
    · obtain ⟨j, hj, hje⟩ := hmem (u, v) (mem_keptEdges.mpr ⟨he, hu, hv, huv⟩)
      simpa [hje] using h j hj
    · obtain ⟨j, hj, hje⟩ := hmem (v, u) (mem_keptEdges.mpr ⟨he, hv, hu, Ne.symm huv⟩)
      simpa [hje, or_comm] using h j hj
  · intro h j hj
    have he := mem_keptEdges.mp (endp_mem hj)
    exact h _ he.2.1 _ he.2.2.1 (Cslib.Complexity.Graph.toSimpleGraph_adj.mpr ⟨he.2.2.2, Or.inl he.1⟩)

/-- Correctness of the reduction. -/
theorem red_correct {L : Set (List (Fin n))} (hL : Reduced L) (hS : StableLegs L x α β γ δ)
    (I : VertexCoverInstance) :
    I ∈ VertexCover ↔ OnAlphabet n (red x α β γ δ I).facts ∧
      ResilienceAtMost L (red x α β γ δ I).facts (red x α β γ δ I).k := by
  classical
  obtain ⟨G, k⟩ := I
  rw [mem_VertexCover_iff_exists_card_le_mk]
  unfold red
  split_ifs with hk
  · simp only [hk, true_and]
    have hnil : [] ∉ L := fun h =>
      not_mem_of_infix_of_length_lt hL hS.hA List.nil_infix (by simp) h
    have hE : ∀ e ∈ keptEdges G, e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices ∧ e.1 ≠ e.2 :=
      fun e he => (mem_keptEdges.mp he).2
    have hdb : database x α β γ δ G =
        (genA x α β γ δ G.vertices (keptEdges G)).toFinset.image codeF := by
      ext c; simp [database]
    have hcoe : ((genA x α β γ δ G.vertices (keptEdges G)).toFinset : Set _) =
        (gad x α β γ δ G.vertices (keptEdges G)).Facts := by
      ext f; simp [mem_genA]
    refine ⟨fun ⟨C, hCV, hcov, hC⟩ => ⟨onAlphabet_database G, ?_⟩, fun ⟨_, hres⟩ => ?_⟩
    · rw [hdb, resilienceAtMost_image_iff hnil]
      obtain ⟨D, hDF, hD, hno⟩ :=
        (gad_resilience_iff hL hS hE k).mpr ⟨C, hCV, cover_iff.mpr hcov, hC⟩
      refine ⟨D, ?_, hD, ?_⟩
      · rw [← Finset.coe_subset, hcoe]; exact hDF
      · rw [Finset.coe_sdiff, hcoe]; exact hno
    · rw [hdb, resilienceAtMost_image_iff hnil] at hres
      obtain ⟨D, hDF, hD, hno⟩ := hres
      obtain ⟨C, hCV, hcov, hC⟩ := (gad_resilience_iff hL hS hE k).mp
        ⟨D, by rw [← hcoe]; exact Finset.coe_subset.mpr hDF, hD,
          by rw [← hcoe, ← Finset.coe_sdiff]; exact hno⟩
      exact ⟨C, hCV, cover_iff.mp hcov, hC⟩
  · simp only [hk, false_and, false_iff, not_and]
    intro h
    exact absurd (h _ (Finset.mem_singleton_self _)) (lt_irrefl n)

end Red

end Proof
