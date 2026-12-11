import Proof.Defs
import Proof.Ind

/-!
# The constructed vectors as indicator vectors
-/

open Cslib.Complexity

namespace Proof

variable (x : VertexCoverInstance)

/-- The distinct declared vertices. -/
abbrev V : List ℕ := x.graph.distinctVertices

/-- The coordinate of a vertex. -/
def idx (v : ℕ) : ℕ := (V x).idxOf v

/-- The listed edges between two distinct declared vertices. -/
def gEdges : List (ℕ × ℕ) := x.graph.edges.filter (goodEdge (V x))

/-- The edges of the constructed graph, as sets of two coordinates. -/
def edgeSets : List (Finset ℕ) :=
  (gEdges x).map (fun e => {idx x e.1, idx x e.2}) ++ (triPairs x).map fun e => {e.1, e.2}

/-- The gate coordinate. -/
def gate (c : ℕ) : ℕ := nP x + c + 1

/-- The dimension. -/
def dim (c : ℕ) : ℕ := nP x + c + 2

/-- The coordinate set of a positive example. -/
def posSet (c : ℕ) (E : Finset ℕ) (j : ℕ) : Finset ℕ := insert (nP x + j) (insert (gate x c) E)

theorem mem_goodEdge {e : ℕ × ℕ} :
    goodEdge (V x) e = true ↔ e.1 ∈ V x ∧ e.2 ∈ V x ∧ e.1 ≠ e.2 := by
  simp [goodEdge, and_assoc]

theorem idx_lt {v : ℕ} (hv : v ∈ V x) : idx x v < nV x := List.idxOf_lt_length_of_mem hv

theorem gVec_eq {e : ℕ × ℕ} (h1 : e.1 ∈ V x) (h2 : e.2 ∈ V x) :
    (V x).map (fun w => decide (w = e.1) || decide (w = e.2)) =
      ind (nV x) {idx x e.1, idx x e.2} := by
  rw [ind_eq_iff]
  refine ⟨by simp [nV], fun i h => ?_⟩
  have hnd : (V x).Nodup := x.graph.nodup_distinctVertices
  simp only [List.length_map] at h
  simp only [List.getElem_map]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton]
  have key : ∀ v ∈ V x, (V x)[i] = v ↔ i = idx x v := by
    intro v hv
    constructor
    · rintro rfl; exact (List.Nodup.idxOf_getElem hnd i h).symm
    · rintro rfl; exact List.getElem_idxOf (idx_lt x hv)
  rw [key _ h1, key _ h2]

theorem nP_eq : nP x = nV x + (nT x + nI x) := by unfold nP; omega

theorem gVecs_eq : gVecs x = (gEdges x).map fun e => ind (nP x) {idx x e.1, idx x e.2} := by
  unfold gVecs
  rw [← gEdges]
  apply List.map_congr_left
  intro e he
  have hg := (mem_goodEdge x).1 (List.mem_filter.1 he).2
  rw [gVec_eq x hg.1 hg.2.1, replicate_false, ind_append, ← nP_eq]
  congr 1
  ext i
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_map, Finset.notMem_empty, false_and, exists_false, or_false]
  have := idx_lt x hg.1
  have := idx_lt x hg.2.1
  constructor
  · exact fun h => h.1
  · intro h; exact ⟨h, by omega⟩

theorem triVecs_eq : triVecs x = (triPairs x).map fun e => ind (nP x) {e.1, e.2} := by
  unfold triVecs pairVec ind
  apply List.map_congr_left
  intro e _
  apply List.map_congr_left
  intro q _
  simp

theorem coreVecs_eq : coreVecs x = (edgeSets x).map (ind (nP x)) := by
  unfold coreVecs edgeSets
  rw [gVecs_eq, triVecs_eq, List.map_append, List.map_map, List.map_map]
  rfl

theorem kVec_eq (c j : ℕ) : kVec c j = ind (c + 1) {j} := by
  unfold kVec ind
  apply List.map_congr_left
  intro q _
  simp

theorem mem_edgeSets_sub {E : Finset ℕ} (hE : E ∈ edgeSets x) : E ⊆ Finset.range (nP x) := by
  unfold edgeSets at hE
  rcases List.mem_append.1 hE with hE | hE
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hE
    have hg := (mem_goodEdge x).1 (List.mem_filter.1 he).2
    have := idx_lt x hg.1
    have := idx_lt x hg.2.1
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    simp only [Finset.mem_range]
    rcases hi with rfl | rfl <;> (unfold nP; omega)
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hE
    unfold triPairs at he
    simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at he
    obtain ⟨k, hk, he⟩ := he
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    simp only [Finset.mem_range]
    unfold nP nT
    rcases he with rfl | rfl | rfl <;> rcases hi with rfl | rfl <;> simp <;> omega

theorem pos_eq (c : ℕ) {E : Finset ℕ} (hE : E ⊆ Finset.range (nP x)) {j : ℕ} (hj : j < c + 1) :
    ind (nP x) E ++ kVec c j ++ [true] = ind (dim x c) (posSet x c E j) := by
  rw [kVec_eq, singleton_true, ind_append, ind_append]
  unfold dim posSet gate
  congr 1
  ext i
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_map, addRightEmbedding_apply]
  constructor
  · rintro ((⟨(h | ⟨a, ⟨rfl, _⟩, rfl⟩), _⟩) | ⟨a, ⟨rfl, _⟩, rfl⟩)
    · have := Finset.mem_range.1 (hE h.1); right; right; exact h.1
    · left; omega
    · right; left; omega
  · rintro (rfl | rfl | h)
    · left; refine ⟨Or.inr ⟨j, ⟨rfl, hj⟩, by omega⟩, by omega⟩
    · right; exact ⟨0, ⟨rfl, by omega⟩, by omega⟩
    · have := Finset.mem_range.1 (hE h); left; exact ⟨Or.inl ⟨h, this⟩, by omega⟩

theorem posList_eq (c : ℕ) : posList c x = (edgeSets x).flatMap fun E =>
    (List.range (c + 1)).map fun j => ind (dim x c) (posSet x c E j) := by
  unfold posList
  rw [coreVecs_eq, List.flatMap_map]
  apply List.flatMap_congr
  intro E hE
  apply List.map_congr_left
  intro j hj
  exact pos_eq x c (mem_edgeSets_sub x hE) (List.mem_range.1 hj)

theorem negList_eq (c : ℕ) : negList c x = ind (dim x c) ∅ :: ind (dim x c) (Finset.range (nP x)) ::
    (List.range (c - 1)).map fun h => ind (dim x c) (insert (nP x + (h + 1)) (Finset.range (nP x))) := by
  unfold negList dim
  congr 1
  · rw [replicate_false]
  congr 1
  · rw [replicate_true, replicate_false, ind_append]
    congr 1
    ext i; simp
  apply List.map_congr_left
  intro h hh
  have hh := List.mem_range.1 hh
  rw [replicate_true, kVec_eq, singleton_false, ind_append, ind_append]
  congr 1
  ext i
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_map, addRightEmbedding_apply, Finset.mem_range, Finset.notMem_empty, false_and,
    exists_false, or_false]
  constructor
  · rintro (⟨(h | ⟨a, ⟨rfl, _⟩, rfl⟩), _⟩)
    · right; exact h.1
    · left; omega
  · rintro (rfl | h)
    · exact ⟨Or.inr ⟨h + 1, ⟨rfl, by omega⟩, by omega⟩, by omega⟩
    · exact ⟨Or.inl ⟨h, h⟩, by omega⟩

theorem xVec_eq (c : ℕ) : xVec c x = ind (dim x c) {gate x c} := by
  unfold xVec dim gate
  rw [replicate_false, singleton_true, ind_append]
  congr 1
  ext i
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, Finset.mem_map,
    addRightEmbedding_apply, Finset.notMem_empty, false_and, false_or]
  constructor
  · rintro ⟨a, ⟨rfl, _⟩, rfl⟩; omega
  · rintro rfl; exact ⟨0, ⟨rfl, by omega⟩, by omega⟩

end Proof
