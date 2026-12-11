import Proof.CoreThm
import CslibFrontier.Computability.Complexity.Problems.VertexCover

open Finset Cslib.Complexity

namespace ProofCore

/-- Vector of an edge `{u, v}` of the original graph, padded with `r` zeros. -/
def yo (V : List ℕ) (r u v : ℕ) : List Bool :=
  V.map (fun x => decide (x = u) || decide (x = v)) ++ List.replicate r false

/-- Vector of the edge between the original vertex `u` and the fresh vertex `f`. -/
def yf (V : List ℕ) (r u f : ℕ) : List Bool :=
  V.map (fun x => decide (x = u)) ++ (List.range r).map (fun j => decide (j = f))

/-- Edge vectors of the original edges. -/
def yOrig (G : Graph) (r : ℕ) : List (List Bool) :=
  G.distinctVertices.flatMap fun u =>
    (G.distinctVertices.filter fun v => G.adjBool u v).map fun v => yo G.distinctVertices r u v

/-- Edge vectors of the edges between original vertices and the `r` fresh vertices. -/
def yFresh (G : Graph) (r : ℕ) : List (List Bool) :=
  G.distinctVertices.flatMap fun u => (List.range r).map fun f => yf G.distinctVertices r u f

/-- All edge vectors of the padded graph. -/
def yAll (G : Graph) (r : ℕ) : List (List Bool) := yOrig G r ++ yFresh G r

theorem getD_map_append {V : List ℕ} {g : ℕ → Bool} {l : List Bool} {i : ℕ} (hi : i < V.length) :
    (V.map g ++ l).getD i false = g V[i] := by
  rw [List.getD_append _ _ _ _ (by simpa using hi)]
  simp [List.getD_eq_getElem?_getD, hi]

theorem getD_map_append_right {V : List ℕ} {g : ℕ → Bool} {l : List Bool} {i : ℕ}
    (hi : V.length ≤ i) : (V.map g ++ l).getD i false = l.getD (i - V.length) false := by
  rw [List.getD_append_right _ _ _ _ (by simpa using hi)]; simp

theorem yo_eq {V : List ℕ} (hV : V.Nodup) {r u v : ℕ} (hu : u ∈ V) (hv : v ∈ V) :
    yo V r u v = edgeVec (V.length + r) (V.idxOf u) (V.idxOf v) := by
  apply eq_of_getD (by simp [yo, edgeVec])
  intro i hi
  simp only [yo, List.length_append, List.length_map, List.length_replicate] at hi
  rw [edgeVec, getD_vecOf hi, yo]
  by_cases hiV : i < V.length
  · rw [getD_map_append hiV]
    have e1 : V[i] = u ↔ i = V.idxOf u := by
      constructor
      · rintro rfl; exact (hV.idxOf_getElem i hiV).symm
      · rintro rfl; exact List.getElem_idxOf _
    have e2 : V[i] = v ↔ i = V.idxOf v := by
      constructor
      · rintro rfl; exact (hV.idxOf_getElem i hiV).symm
      · rintro rfl; exact List.getElem_idxOf _
    simp only [Bool.decide_or, e1, e2]
  · rw [getD_map_append_right (not_lt.1 hiV), getD_replicate' (by omega)]
    have h1 := List.idxOf_lt_length_of_mem hu
    have h2 := List.idxOf_lt_length_of_mem hv
    symm; simp only [decide_eq_false_iff_not]; omega

theorem yf_eq {V : List ℕ} (hV : V.Nodup) {r u f : ℕ} (hu : u ∈ V) (_hf : f < r) :
    yf V r u f = edgeVec (V.length + r) (V.idxOf u) (V.length + f) := by
  apply eq_of_getD (by simp [yf, edgeVec])
  intro i hi
  simp only [yf, List.length_append, List.length_map, List.length_range] at hi
  rw [edgeVec, getD_vecOf hi, yf]
  have h1 := List.idxOf_lt_length_of_mem hu
  by_cases hiV : i < V.length
  · rw [getD_map_append hiV]
    have e1 : V[i] = u ↔ i = V.idxOf u := by
      constructor
      · rintro rfl; exact (hV.idxOf_getElem i hiV).symm
      · rintro rfl; exact List.getElem_idxOf _
    simp only [e1]
    congr 1
    apply propext; omega
  · rw [getD_map_append_right (not_lt.1 hiV)]
    have hi' : i - V.length < r := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi',
      Option.map_some, Option.getD_some]
    congr 1
    apply propext; omega

theorem mem_yOrig {G : Graph} {r : ℕ} {y : List Bool} :
    y ∈ yOrig G r ↔ ∃ u ∈ G.distinctVertices, ∃ v ∈ G.distinctVertices, G.adjBool u v = true ∧
      y = yo G.distinctVertices r u v := by
  simp only [yOrig, List.mem_flatMap, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨u, hu, v, ⟨hv, ha⟩, rfl⟩; exact ⟨u, hu, v, hv, ha, rfl⟩
  · rintro ⟨u, hu, v, hv, ha, rfl⟩; exact ⟨u, hu, v, ⟨hv, ha⟩, rfl⟩

theorem mem_yFresh {G : Graph} {r : ℕ} {y : List Bool} :
    y ∈ yFresh G r ↔ ∃ u ∈ G.distinctVertices, ∃ f < r, y = yf G.distinctVertices r u f := by
  simp only [yFresh, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨u, hu, f, hf, rfl⟩; exact ⟨u, hu, f, hf, rfl⟩
  · rintro ⟨u, hu, f, hf, rfl⟩; exact ⟨u, hu, f, hf, rfl⟩

theorem adjBool_ne {G : Graph} {u v : ℕ} (h : G.adjBool u v = true) : u ≠ v := by
  rw [Graph.adjBool_eq_true_iff] at h; exact (Cslib.Complexity.Graph.toSimpleGraph_adj.1 h).1

theorem edgeVecs_yAll (G : Graph) (r : ℕ) :
    EdgeVecs (G.distinctVertices.length + r) (yAll G r) := by
  have hV := G.nodup_distinctVertices
  intro y hy
  rcases List.mem_append.1 hy with hy | hy
  · obtain ⟨u, hu, v, hv, ha, rfl⟩ := mem_yOrig.1 hy
    refine ⟨_, _, ?_, ?_, ?_, yo_eq hV hu hv⟩
    · have := List.idxOf_lt_length_of_mem hu; omega
    · have := List.idxOf_lt_length_of_mem hv; omega
    · rw [Ne, List.idxOf_inj hu]; exact adjBool_ne ha
  · obtain ⟨u, hu, f, hf, rfl⟩ := mem_yFresh.1 hy
    have := List.idxOf_lt_length_of_mem hu
    exact ⟨_, _, by omega, by omega, by omega, yf_eq hV hu hf⟩

/-- The padded graph has a cover of size `K + r` iff the original graph has a cover of size `K`
(here `r = n - 2K`, `1 ≤ K`, `K + 2 ≤ n`). -/
theorem graph_equiv (G : Graph) (K : ℕ) (hK1 : 1 ≤ K)
    (hK2 : K + 2 ≤ G.distinctVertices.length) :
    (⟨G, K⟩ : VertexCoverInstance) ∈ VertexCover ↔
      ∃ C ⊆ range (G.distinctVertices.length + (G.distinctVertices.length - 2 * K)),
        C.card ≤ K + (G.distinctVertices.length - 2 * K) ∧
        ∀ y ∈ yAll G (G.distinctVertices.length - 2 * K), ∃ i ∈ C, y.getD i false = true := by
  rw [mem_VertexCover_iff_exists_card_le_mk, ← Graph.length_distinctVertices]
  have hV : G.distinctVertices.Nodup := G.nodup_distinctVertices
  have hmemV : ∀ v, v ∈ G.distinctVertices ↔ v ∈ G.vertices := fun v => Graph.mem_distinctVertices
  constructor
  · rintro ⟨-, S, hSV, hS, hSc⟩
    refine ⟨S.image G.distinctVertices.idxOf ∪ (range (G.distinctVertices.length - 2 * K)).image (G.distinctVertices.length + ·), ?_, ?_, ?_⟩
    · intro i hi
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hi
      rw [Finset.mem_range]
      rcases hi with ⟨v, hv, rfl⟩ | ⟨f, hf, rfl⟩
      · have := List.idxOf_lt_length_of_mem ((hmemV v).2 (hSV v hv)); omega
      · have := Finset.mem_range.1 hf; omega
    · refine (Finset.card_union_le _ _).trans ?_
      have := Finset.card_image_le (s := S) (f := G.distinctVertices.idxOf)
      have := Finset.card_image_le (s := range (G.distinctVertices.length - 2 * K)) (f := (G.distinctVertices.length + ·))
      rw [Finset.card_range] at this
      omega
    · intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · obtain ⟨u, hu, v, hv, ha, rfl⟩ := mem_yOrig.1 hy
        rw [yo_eq hV hu hv]
        have hadj := (Graph.adjBool_eq_true_iff G u v).1 ha
        rcases hS u ((hmemV u).1 hu) v ((hmemV v).1 hv) hadj with h | h
        · refine ⟨G.distinctVertices.idxOf u, Finset.mem_union_left _ (Finset.mem_image_of_mem _ h), ?_⟩
          have := List.idxOf_lt_length_of_mem hu
          exact getD_edgeVec_left (by omega)
        · refine ⟨G.distinctVertices.idxOf v, Finset.mem_union_left _ (Finset.mem_image_of_mem _ h), ?_⟩
          have := List.idxOf_lt_length_of_mem hv
          exact getD_edgeVec_right (by omega)
      · obtain ⟨u, hu, f, hf, rfl⟩ := mem_yFresh.1 hy
        rw [yf_eq hV hu hf]
        exact ⟨G.distinctVertices.length + f, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hf)),
          getD_edgeVec_right (by omega)⟩
  · rintro ⟨C, hC, hCc, hcov⟩
    refine ⟨by omega, ?_⟩
    by_cases hfresh : ∀ f < (G.distinctVertices.length - 2 * K), G.distinctVertices.length + f ∈ C
    · set S := (C.filter (· < G.distinctVertices.length)).image fun i => G.distinctVertices.getD i 0
      refine ⟨S, ?_, ?_, ?_⟩
      · intro v hv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
        have hi' := (Finset.mem_filter.1 hi).2
        rw [← hmemV, List.getD_eq_getElem _ _ hi']
        exact List.getElem_mem _
      · intro u hu v hv hadj
        have hu' := (hmemV u).2 hu
        have hv' := (hmemV v).2 hv
        have hy : yo G.distinctVertices (G.distinctVertices.length - 2 * K) u v ∈ yAll G (G.distinctVertices.length - 2 * K) :=
          List.mem_append_left _ (mem_yOrig.2 ⟨u, hu', v, hv',
            (Graph.adjBool_eq_true_iff G u v).2 hadj, rfl⟩)
        obtain ⟨i, hiC, hi⟩ := hcov _ hy
        have hiN := Finset.mem_range.1 (hC hiC)
        rw [yo_eq hV hu' hv'] at hi
        have h1 := List.idxOf_lt_length_of_mem hu'
        have h2 := List.idxOf_lt_length_of_mem hv'
        rcases getD_edgeVec_eq_true hiN hi with rfl | rfl
        · left
          refine Finset.mem_image.2 ⟨_, Finset.mem_filter.2 ⟨hiC, h1⟩, ?_⟩
          rw [List.getD_eq_getElem _ _ h1, List.getElem_idxOf]
        · right
          refine Finset.mem_image.2 ⟨_, Finset.mem_filter.2 ⟨hiC, h2⟩, ?_⟩
          rw [List.getD_eq_getElem _ _ h2, List.getElem_idxOf]
      · have h1 : S.card ≤ (C.filter (· < G.distinctVertices.length)).card := Finset.card_image_le
        have h2 := Finset.card_filter_add_card_filter_not (s := C) (· < G.distinctVertices.length)
        have h3 : (range (G.distinctVertices.length - 2 * K)).image (G.distinctVertices.length + ·) ⊆ C.filter fun i => ¬ i < G.distinctVertices.length := by
          intro i hi
          obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hi
          exact Finset.mem_filter.2 ⟨hfresh f (Finset.mem_range.1 hf), by omega⟩
        have h4 := Finset.card_le_card h3
        rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h),
          Finset.card_range] at h4
        omega
    · exfalso
      push Not at hfresh
      obtain ⟨f, hf, hfC⟩ := hfresh
      have hsub : range G.distinctVertices.length ⊆ C := by
        intro i hi
        have hi' := Finset.mem_range.1 hi
        have hu : G.distinctVertices[i] ∈ G.distinctVertices := List.getElem_mem _
        have hy : yf G.distinctVertices (G.distinctVertices.length - 2 * K) G.distinctVertices[i] f ∈ yAll G (G.distinctVertices.length - 2 * K) :=
          List.mem_append_right _ (mem_yFresh.2 ⟨G.distinctVertices[i], hu, f, hf, rfl⟩)
        obtain ⟨j, hjC, hj⟩ := hcov _ hy
        rw [yf_eq hV hu hf] at hj
        rcases getD_edgeVec_eq_true (Finset.mem_range.1 (hC hjC)) hj with rfl | rfl
        · rwa [hV.idxOf_getElem] at hjC
        · exact absurd hjC hfC
      have := Finset.card_le_card hsub
      rw [Finset.card_range] at this
      omega

end ProofCore
