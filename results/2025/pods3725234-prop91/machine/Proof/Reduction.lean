import Spec
import Proof.Count
import CslibFrontier.Computability.Complexity.Problems.VertexCover
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Tactic.PolyTime

/-!
# Reduction from Vertex Cover to `p`-BMCF

Following the proof of Proposition 9.1 of the paper: the matrix is the edge–vertex incidence
matrix of the graph (one row per edge, one column per distinct declared vertex), extended with a
column of `1`s, and the bound is `k + 1`. Instead of the paper's intermediate problem ("at least
`|E| - p` edges are covered"), obtained from Vertex Cover by adding `p` isolated edges, we add `p`
all-zero rows, which are never light: their weight after flipping `T` is `|T|`. These rows use up
the `p` rows that may fail, so the instance is a yes-instance exactly when all edge rows are light.

An edge row is light for `T` exactly when `T` contains at least two of the three columns holding
its `1`s (`light_edgeRow_iff`). If `T` contains the extra column, the other columns of `T` form a
vertex cover of size at most `k`; otherwise both endpoints of every edge are in `T`, and dropping
any one column of `T` still leaves a vertex cover, of size at most `k`.
-/

open Turing.MultiTapeTM Cslib.Complexity ComputableInPolyTime

namespace BMCF

/-- Whether `e` is an edge between two distinct declared vertices of `G`. -/
def isEdge (G : Graph) (e : ℕ × ℕ) : Bool :=
  decide (e.1 ∈ G.vertices) && decide (e.2 ∈ G.vertices) && decide (e.1 ≠ e.2)

/-- The listed edges between distinct declared vertices. -/
def edgeList (G : Graph) : List (ℕ × ℕ) := G.edges.filter (isEdge G)

/-- The row of an edge: its incidence vector over the vertices `D`, followed by a `1`. -/
def edgeRow (D : List ℕ) (e : ℕ × ℕ) : List Bool :=
  D.map (fun w => decide (w = e.1) || decide (w = e.2)) ++ [true]

/-- An all-zero row of length `D.length + 1`. -/
def zeroRow (D : List ℕ) : List Bool := D.map (fun _ => false) ++ [false]

/-- The reduction from Vertex Cover to `p`-BMCF. -/
def red (p : ℕ) (x : VertexCoverInstance) : Problem.Instance where
  numCols := x.graph.distinctVertices.length + 1
  rows := (edgeList x.graph).map (edgeRow x.graph.distinctVertices) ++
    List.replicate p (zeroRow x.graph.distinctVertices)
  ell := ((x.k + 1 : ℕ) : ℤ)

/-! ### Polynomial time -/

section PolyTime

attribute [local fun_prop] Spec.encInstance_rows_polyTime Spec.encInstance_numCols_polyTime
  Spec.encInstance_ell_polyTime Spec.encInstance_mk_polyTime

private theorem isEdge_pt : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => isEdge p.1 p.2)
    (encPair encGraph (encPair encNat encNat)) encBool := by
  unfold isEdge; fun_prop

private theorem edgeList_pt :
    ComputableInPolyTime edgeList encGraph (encList (encPair encNat encNat)) := by
  unfold edgeList; exact filterWithInput (by fun_prop) isEdge_pt

private theorem edgeRow_pt : ComputableInPolyTime (fun p : List ℕ × (ℕ × ℕ) => edgeRow p.1 p.2)
    (encPair (encList encNat) (encPair encNat encNat)) encBits := by
  unfold edgeRow; fun_prop

private theorem D_pt : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph.distinctVertices)
    encVertexCoverInstance (encList encNat) := by fun_prop

private theorem rows_pt (p : ℕ) : ComputableInPolyTime (fun x : VertexCoverInstance =>
    (edgeList x.graph).map (edgeRow x.graph.distinctVertices) ++
    List.replicate p (zeroRow x.graph.distinctVertices))
    encVertexCoverInstance (encList encBits) := by
  have h1 := mapWith edgeRow_pt D_pt (edgeList_pt.comp (by fun_prop : ComputableInPolyTime
    (fun x : VertexCoverInstance => x.graph) encVertexCoverInstance encGraph))
  have h2 : ComputableInPolyTime (fun x : VertexCoverInstance =>
      List.replicate p (zeroRow x.graph.distinctVertices))
      encVertexCoverInstance (encList encBits) := by
    have : ComputableInPolyTime zeroRow (encList encNat) encBits := by unfold zeroRow; fun_prop
    exact replicate (const p) (this.comp D_pt)
  exact (listAppend encBits).comp (h1.prod h2)

/-- The reduction is polynomial-time. -/
theorem red_polyTime (p : ℕ) : ComputableInPolyTime (red p) encVertexCoverInstance Spec.enc := by
  unfold red
  refine Spec.encInstance_mk_polyTime ?_ (rows_pt p) ?_
  · exact unary_to_binary.comp (by fun_prop)
  · exact intBin_natCast.comp (by fun_prop)

end PolyTime

/-! ### Rows -/

@[simp] theorem length_edgeRow (D : List ℕ) (e : ℕ × ℕ) : (edgeRow D e).length = D.length + 1 := by
  simp [edgeRow]

@[simp] theorem length_zeroRow (D : List ℕ) : (zeroRow D).length = D.length + 1 := by
  simp [zeroRow]

theorem getD_edgeRow_castSucc (D : List ℕ) (e : ℕ × ℕ) (i : Fin D.length) :
    (edgeRow D e).getD (Fin.castSucc i : Fin (D.length + 1)) false =
      (decide (D[i] = e.1) || decide (D[i] = e.2)) := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp [edgeRow, List.getElem_append_left]

theorem getD_edgeRow_last (D : List ℕ) (e : ℕ × ℕ) :
    (edgeRow D e).getD (Fin.last D.length : Fin (D.length + 1)) false = true := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp [edgeRow]

theorem support_zeroRow (D : List ℕ) : support (n := D.length + 1) (zeroRow D) = ∅ := by
  ext j
  simp only [mem_support, Finset.notMem_empty, iff_false]
  rw [List.getD_eq_getElem _ _ (by have := j.isLt; simp; omega)]
  simp only [zeroRow, List.getElem_append]
  split_ifs <;> simp

theorem not_light_zeroRow (D : List ℕ) (T : Finset (Fin (D.length + 1))) :
    ¬ Problem.flippedWeight T (zeroRow D) + 1 ≤ T.card := by
  rw [light_iff, support_zeroRow]
  simp

theorem support_edgeRow {D : List ℕ} (hD : D.Nodup) {e : ℕ × ℕ} {i1 i2 : Fin D.length}
    (h1 : D[i1] = e.1) (h2 : D[i2] = e.2) :
    support (n := D.length + 1) (edgeRow D e) =
      {Fin.castSucc i1, Fin.castSucc i2, Fin.last D.length} := by
  ext j
  rw [mem_support]
  induction j using Fin.lastCases with
  | last => rw [getD_edgeRow_last]; simp
  | cast i =>
    rw [getD_edgeRow_castSucc]
    simp only [Bool.or_eq_true, decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton,
      Fin.castSucc_inj, Fin.castSucc_ne_last, or_false, ← h1, ← h2]
    simp only [Fin.getElem_fin, hD.getElem_inj_iff, Fin.val_inj]

/-- The number of elements of `T` among three distinct elements. -/
theorem card_triple_inter {α : Type*} [DecidableEq α] {a b l : α} (hab : a ≠ b) (hal : a ≠ l)
    (hbl : b ≠ l) (T : Finset α) :
    ({a, b, l} ∩ T).card =
      (if a ∈ T then 1 else 0) + (if b ∈ T then 1 else 0) + (if l ∈ T then 1 else 0) := by
  by_cases ha : a ∈ T <;> by_cases hb : b ∈ T <;> by_cases hl : l ∈ T <;>
    simp [Finset.insert_inter_of_mem, Finset.insert_inter_of_notMem, ha, hb, hl, hab, hal, hbl]

/-- An edge row is light exactly when `T` contains at least two of its three `1` columns. -/
theorem light_edgeRow_iff {D : List ℕ} (hD : D.Nodup) {e : ℕ × ℕ} (hne : e.1 ≠ e.2)
    {i1 i2 : Fin D.length} (h1 : D[i1] = e.1) (h2 : D[i2] = e.2)
    (T : Finset (Fin (D.length + 1))) :
    Problem.flippedWeight T (edgeRow D e) + 1 ≤ T.card ↔
      2 ≤ (if Fin.castSucc i1 ∈ T then 1 else 0) + (if Fin.castSucc i2 ∈ T then 1 else 0) +
        (if Fin.last D.length ∈ T then 1 else 0) := by
  have h12 : Fin.castSucc i1 ≠ Fin.castSucc i2 := by
    intro h
    rw [Fin.castSucc_inj] at h
    exact hne (h1 ▸ h2 ▸ (by rw [h]))
  rw [light_iff, support_edgeRow hD h1 h2, card_triple_inter h12 (Fin.castSucc_ne_last _)
    (Fin.castSucc_ne_last _), Finset.card_insert_of_notMem, Finset.card_pair
    (Fin.castSucc_ne_last _)]
  · split_ifs <;> omega
  · simp [h12, Fin.castSucc_ne_last]

/-! ### Correctness -/

theorem mem_edgeList {G : Graph} {e : ℕ × ℕ} :
    e ∈ edgeList G ↔ e ∈ G.edges ∧ e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices ∧ e.1 ≠ e.2 := by
  simp [edgeList, isEdge, and_assoc]

theorem exists_index {G : Graph} {v : ℕ} (hv : v ∈ G.vertices) :
    ∃ i : Fin G.distinctVertices.length, G.distinctVertices[i] = v := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp (Graph.mem_distinctVertices.mpr hv)
  exact ⟨i, by simpa using hi⟩

/-- An adjacency between declared vertices comes from an edge of `edgeList`, in one direction. -/
theorem exists_edge_of_adj {G : Graph} {u v : ℕ} (hu : u ∈ G.vertices) (hv : v ∈ G.vertices)
    (huv : G.toSimpleGraph.Adj u v) :
    ∃ e ∈ edgeList G, (e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u) := by
  rw [Cslib.Complexity.Graph.toSimpleGraph_adj] at huv
  obtain ⟨hne, h | h⟩ := huv
  · exact ⟨(u, v), mem_edgeList.mpr ⟨h, hu, hv, hne⟩, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨(v, u), mem_edgeList.mpr ⟨h, hv, hu, Ne.symm hne⟩, Or.inr ⟨rfl, rfl⟩⟩

/-- All rows of the reduced instance must be light, except for the `p` zero rows. -/
theorem count_iff (p : ℕ) (G : Graph) (T : Finset (Fin (G.distinctVertices.length + 1))) :
    ((edgeList G).map (edgeRow G.distinctVertices) ++
        List.replicate p (zeroRow G.distinctVertices)).length ≤
      Problem.numLightRows T ((edgeList G).map (edgeRow G.distinctVertices) ++
        List.replicate p (zeroRow G.distinctVertices)) + p ↔
    ∀ e ∈ edgeList G,
      Problem.flippedWeight T (edgeRow G.distinctVertices e) + 1 ≤ T.card := by
  have hz : (List.replicate p (zeroRow G.distinctVertices)).filter
      (fun r => decide (Problem.flippedWeight T r + 1 ≤ T.card)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro r hr
    rw [List.eq_of_mem_replicate hr]
    simpa using not_light_zeroRow G.distinctVertices T
  unfold Problem.numLightRows
  rw [List.filter_append, hz, List.append_nil, List.length_append, List.length_replicate]
  have hle := List.length_filter_le
    (fun r => decide (Problem.flippedWeight T r + 1 ≤ T.card))
    ((edgeList G).map (edgeRow G.distinctVertices))
  constructor
  · intro h e he
    have hlen : (((edgeList G).map (edgeRow G.distinctVertices)).filter
        (fun r => decide (Problem.flippedWeight T r + 1 ≤ T.card))).length =
        ((edgeList G).map (edgeRow G.distinctVertices)).length := by omega
    have heq := List.length_filter_eq_length_iff.mp hlen (edgeRow G.distinctVertices e)
      (List.mem_map_of_mem he)
    simpa using heq
  · intro h
    have : ((edgeList G).map (edgeRow G.distinctVertices)).filter
        (fun r => decide (Problem.flippedWeight T r + 1 ≤ T.card)) =
        (edgeList G).map (edgeRow G.distinctVertices) := by
      rw [List.filter_eq_self]
      intro r hr
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
      simpa using h e he
    rw [this]

/-- **Correctness of the reduction.** -/
theorem red_mem_iff (p : ℕ) (x : VertexCoverInstance) :
    Problem.IsYes p (red p x) ↔ x ∈ VertexCover := by
  obtain ⟨G, k⟩ := x
  rw [mem_VertexCover_iff_exists_card_le_mk, ← Graph.length_distinctVertices]
  set D := G.distinctVertices with hDdef
  have hD : D.Nodup := G.nodup_distinctVertices
  unfold Problem.IsYes
  simp only [red]
  rw [← hDdef]
  have hwf : Problem.Instance.WellFormed (red p ⟨G, k⟩) := by
    intro r hr
    simp only [red, List.mem_append, List.mem_map, List.mem_replicate] at hr
    rcases hr with ⟨e, -, rfl⟩ | ⟨-, rfl⟩ <;> simp [red]
  have hell : (((k + 1 : ℕ) : ℤ) ≤ ((D.length + 1 : ℕ) : ℤ)) ↔ k ≤ D.length := by
    push_cast; omega
  constructor
  · rintro ⟨-, hk, T, hT, hcount⟩
    refine ⟨by exact_mod_cast (hell.mp (by exact_mod_cast hk)), ?_⟩
    have hT' : T.card ≤ k + 1 := by exact_mod_cast hT
    have hlight := (count_iff p G T).mp hcount
    -- For an edge, `T` contains two of its three columns.
    have hedge : ∀ e ∈ edgeList G, ∀ i1 i2 : Fin D.length, D[i1] = e.1 → D[i2] = e.2 →
        2 ≤ (if Fin.castSucc i1 ∈ T then 1 else 0) + (if Fin.castSucc i2 ∈ T then 1 else 0) +
          (if Fin.last D.length ∈ T then 1 else 0) := by
      intro e he i1 i2 h1 h2
      exact (light_edgeRow_iff hD (mem_edgeList.mp he).2.2.2 h1 h2 T).mp (hlight e he)
    let U : Finset (Fin D.length) := Finset.univ.filter (fun i => Fin.castSucc i ∈ T)
    have hmemU : ∀ i, i ∈ U ↔ Fin.castSucc i ∈ T := by simp [U]
    have hUT : U.map Fin.castSuccEmb ⊆ T := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      exact (hmemU i).mp hi
    have hUlast : Fin.last D.length ∉ U.map Fin.castSuccEmb := by
      simp [Fin.castSucc_ne_last]
    -- Vertices selected by a set of columns.
    have himg : ∀ V : Finset (Fin D.length), ∀ v ∈ V.image (fun i => D[i]), v ∈ G.vertices := by
      intro V v hv
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
      exact Graph.mem_distinctVertices.mp (List.getElem_mem _)
    have hcover : ∀ V : Finset (Fin D.length),
        (∀ e ∈ edgeList G, ∀ i1 i2 : Fin D.length, D[i1] = e.1 → D[i2] = e.2 → i1 ∈ V ∨ i2 ∈ V) →
        ∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v →
          u ∈ V.image (fun i => D[i]) ∨ v ∈ V.image (fun i => D[i]) := by
      intro V hV u hu v hv huv
      obtain ⟨e, he, hev⟩ := exists_edge_of_adj hu hv huv
      have he' := mem_edgeList.mp he
      obtain ⟨i1, h1⟩ := exists_index he'.2.1
      obtain ⟨i2, h2⟩ := exists_index he'.2.2.1
      have hi := hV e he i1 i2 h1 h2
      rcases hev with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hi.imp (fun h => Finset.mem_image.mpr ⟨_, h, h1⟩)
          (fun h => Finset.mem_image.mpr ⟨_, h, h2⟩)
      · exact hi.symm.imp (fun h => Finset.mem_image.mpr ⟨_, h, h2⟩)
          (fun h => Finset.mem_image.mpr ⟨_, h, h1⟩)
    by_cases hlast : Fin.last D.length ∈ T
    · -- The extra column is flipped: the other flipped columns cover every edge.
      refine ⟨U.image (fun i => D[i]), himg U, hcover U ?_, ?_⟩
      · intro e he i1 i2 h1 h2
        have := hedge e he i1 i2 h1 h2
        rw [hmemU, hmemU]
        by_contra hc
        push Not at hc
        simp [hc.1, hc.2, hlast] at this
      · have h1 : (insert (Fin.last D.length) (U.map Fin.castSuccEmb)).card ≤ T.card :=
          Finset.card_le_card (Finset.insert_subset hlast hUT)
        rw [Finset.card_insert_of_notMem hUlast, Finset.card_map] at h1
        have := Finset.card_image_le (s := U) (f := fun i => D[i])
        omega
    · -- The extra column is not flipped: both endpoints of every edge are flipped.
      have hboth : ∀ e ∈ edgeList G, ∀ i1 i2 : Fin D.length, D[i1] = e.1 → D[i2] = e.2 →
          i1 ∈ U ∧ i2 ∈ U := by
        intro e he i1 i2 h1 h2
        have := hedge e he i1 i2 h1 h2
        rw [hmemU, hmemU]
        by_contra hc
        rw [not_and_or] at hc
        rcases hc with hc | hc <;> simp [hc, hlast] at this <;> split_ifs at this <;> omega
      have hUc : U.card ≤ T.card := by
        have := Finset.card_le_card hUT
        rwa [Finset.card_map] at this
      rcases U.eq_empty_or_nonempty with hU | ⟨u0, hu0⟩
      · refine ⟨∅, by simp, fun u hu v hv huv => ?_, by simp⟩
        obtain ⟨e, he, -⟩ := exists_edge_of_adj hu hv huv
        have he' := mem_edgeList.mp he
        obtain ⟨i1, h1⟩ := exists_index he'.2.1
        obtain ⟨i2, h2⟩ := exists_index he'.2.2.1
        have := (hboth e he i1 i2 h1 h2).1
        simp [hU] at this
      · refine ⟨(U.erase u0).image (fun i => D[i]), himg _, hcover _ ?_, ?_⟩
        · intro e he i1 i2 h1 h2
          obtain ⟨hi1, hi2⟩ := hboth e he i1 i2 h1 h2
          have hne : i1 ≠ i2 := by
            rintro rfl
            exact (mem_edgeList.mp he).2.2.2 (h1.symm.trans h2)
          by_cases h : i1 = u0
          · exact Or.inr (Finset.mem_erase.mpr ⟨fun h' => hne (h.trans h'.symm), hi2⟩)
          · exact Or.inl (Finset.mem_erase.mpr ⟨h, hi1⟩)
        · have := Finset.card_image_le (s := U.erase u0) (f := fun i => D[i])
          rw [Finset.card_erase_of_mem hu0] at this
          omega
  · rintro ⟨hk, S, hSV, hS, hcard⟩
    refine ⟨hwf, by exact_mod_cast (hell.mpr hk), ?_⟩
    let U : Finset (Fin D.length) := Finset.univ.filter (fun i => D[i] ∈ S)
    let T : Finset (Fin (D.length + 1)) := insert (Fin.last D.length) (U.map Fin.castSuccEmb)
    have hUlast : Fin.last D.length ∉ U.map Fin.castSuccEmb := by
      simp [Fin.castSucc_ne_last]
    have hUS : U.card ≤ S.card := by
      refine Finset.card_le_card_of_injOn (fun i => D[i]) (fun i hi => ?_) (fun i _ j _ h => ?_)
      · simpa [U] using hi
      · simpa [Fin.getElem_fin, hD.getElem_inj_iff, Fin.val_inj] using h
    refine ⟨T, ?_, (count_iff p G T).mpr fun e he => ?_⟩
    · rw [Finset.card_insert_of_notMem hUlast, Finset.card_map]
      push_cast
      omega
    · have he' := mem_edgeList.mp he
      obtain ⟨i1, h1⟩ := exists_index he'.2.1
      obtain ⟨i2, h2⟩ := exists_index he'.2.2.1
      rw [light_edgeRow_iff hD he'.2.2.2 h1 h2]
      have hadj : G.toSimpleGraph.Adj e.1 e.2 :=
        Cslib.Complexity.Graph.toSimpleGraph_adj.mpr ⟨he'.2.2.2, Or.inl he'.1⟩
      have hmemT : ∀ i : Fin D.length, Fin.castSucc i ∈ T ↔ D[i] ∈ S := by
        intro i
        simp [T, U, Fin.castSucc_ne_last]
      have hl : Fin.last D.length ∈ T := Finset.mem_insert_self _ _
      rcases hS e.1 he'.2.1 e.2 he'.2.2.1 hadj with h | h
      · have : Fin.castSucc i1 ∈ T := (hmemT i1).mpr (h1 ▸ h)
        simp only [this, hl, ite_true]
        split_ifs <;> omega
      · have : Fin.castSucc i2 ∈ T := (hmemT i2).mpr (h2 ▸ h)
        simp only [this, hl, ite_true]
        split_ifs <;> omega

/-- `p`-BMCF is NP-hard, by reduction from Vertex Cover. -/
theorem npHard (p : ℕ) : NPHard Spec.enc {I | Problem.IsYes p I} :=
  VertexCover_npHard.trans ⟨red p, red_polyTime p, fun x => (red_mem_iff p x).symm⟩

end BMCF
